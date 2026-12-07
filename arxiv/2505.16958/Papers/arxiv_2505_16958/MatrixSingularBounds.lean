module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Matrix Norms, Smallest Singular Values, and Block Diagonal Dominance Bounds

This module develops in Lean with standard axioms the complex rectangular and block matrix norm
identities and smallest-singular-value lower bounds for systems of Fourier multipliers, reusing
Mathlib's Frobenius norm (`Matrix.Norms.Frobenius`) and `Matrix.minSingularValue`:

1. **Frobenius / entrywise matrix norms and smallest singular value**: `frobenius_norm_sq_eq_sum`,
   `matrixMaxNorm`, and `Matrix.minSingularValue` API extensions
   (`minSingularValue_submatrix_equiv`, `exists_unit_norm_eq_minSingularValue`,
   `minSingularValue_eq_sInf`, `minSingularValue_fin_one`, and inverse operator-norm identity).
2. **Hilbert–Schmidt (Frobenius) multiplication lower bound**:
   `Matrix.minSingularValue A * ‖B‖ ≤ ‖A * B‖`.
3. **Determinant / Frobenius lower bounds**: Güngör / Piazza–Politi bound (`2 ≤ card L`) and
   unified `Real.exp (-1 / (2 * Real.exp 1))` lower bound for all `[Nonempty L]`.
4. **Block matrices, block diagonal dominance, Hadamard counterexample, and repaired bounds**:
   `blockMatrix`, `IsMaxBlockDiagDominant`, `IsOpBlockDiagDominant`, `hadamardBlockCounterexample`,
   repaired Feingold–Varga / Varah / Johnson bounds, and block-column bounds.

## Main declarations

- `Papers.«arxiv-2505.16958».frobenius_norm_sq_eq_sum`,
  `Papers.«arxiv-2505.16958».matrixMaxNorm`,
  `Papers.«arxiv-2505.16958».minSingularValue_mul_frobenius_norm_le`.
- `Papers.«arxiv-2505.16958».norm_det_mul_rpow_le_minSingularValue`,
  `Papers.«arxiv-2505.16958».exp_mul_norm_det_mul_rpow_le_minSingularValue`.
- `Papers.«arxiv-2505.16958».blockMatrix`, `Papers.«arxiv-2505.16958».IsMaxBlockDiagDominant`,
  `Papers.«arxiv-2505.16958».IsOpBlockDiagDominant`,
  `Papers.«arxiv-2505.16958».hadamardBlockCounterexample`,
  `Papers.«arxiv-2505.16958».add_div_two_le_minSingularValue_blockMatrix`,
  `Papers.«arxiv-2505.16958».sqrt_mul_le_minSingularValue_blockMatrix`,
  `Papers.«arxiv-2505.16958».minSingularValue_le_blockMatrix_col`,
  `Papers.«arxiv-2505.16958».minSingularValue_scalar_blockMatrix_col`.

## Source correspondence

- `main.tex`, lines 274, 498, 600–602 (`\label{m_xi-for-systems}`),
  and 645: `frobenius_norm_sq_eq_sum`, `minSingularValue_blockMatrix_eq_sInf`,
  `frobenius_norm_sq_le_card_mul_l2OpNorm_sq`.
- `main.tex`, `\label{lemmasingvalue}` (lines 524–540):
  `minSingularValue_mul_frobenius_norm_le`, `sq_minSingularValue_mul_frobenius_norm_sq_le`.
- `main.tex`, lines 632–640:
  `norm_det_mul_rpow_le_minSingularValue`, `exp_mul_norm_det_mul_rpow_le_minSingularValue`.
- `main.tex`, `\label{block_dominant}` (lines 759–762),
  `\label{block_dominant2}` (lines 763–766), and lines 775–785: `IsMaxBlockDiagDominant`,
  `IsOpBlockDiagDominant`, `IsOpBlockDiagDominant.isMaxBlockDiagDominant`,
  `add_div_two_le_minSingularValue_blockMatrix`, `sqrt_mul_le_minSingularValue_blockMatrix`.
- `main.tex`, lines 988–1007: `minSingularValue_le_blockMatrix_col`,
  `sup_minSingularValue_le_blockMatrix_col`, `minSingularValue_scalar_blockMatrix_col`,
  `sup_norm_le_minSingularValue_scalar_blockMatrix_col_and_le_sqrt_mul_sup_norm`.

## Formalization notes

- In `main.tex` (arXiv:2505.16958v3, lines 760–774), block diagonal
  dominance `\label{block_dominant}` and the Varah margins `\alpha, \beta` use the entrywise max
  norm `‖·‖_{\max}`, which is not submultiplicative: for `m = d = 2` with all four blocks equal to
  `hadamardTwoBlock`, `IsMaxBlockDiagDominant hadamardBlockCounterexample` holds with positive
  margin `1 / √2`, while `blockMatrix hadamardBlockCounterexample` is singular with smallest
  singular value `0` (`hadamardBlockCounterexample_minSingularValue_lt_sqrt_margins`). The
  Euclidean operator-norm bound `\lambda_{\min}[A] ≥ \sqrt{\alpha^* \beta^*}` in `main.tex` (lines
  777–785) holds unconditionally (`sqrt_mul_le_minSingularValue_blockMatrix`).
-/

public section

open scoped BigOperators Matrix NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_16958

/-! ### Section 1: Frobenius / Entrywise Matrix Norms and Smallest Singular Value -/

/-- Squared Frobenius (Hilbert–Schmidt) norm `‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2` of a complex
matrix `A` in `Matrix.Norms.Frobenius` scope. -/
theorem frobenius_norm_sq_eq_sum {R S : Type*} [Fintype R] [Fintype S] (A : Matrix R S ℂ) :
    ‖A‖ ^ 2 = ∑ i : R, ∑ j : S, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma frobenius_norm_sq_coe_eq_trace_conjTranspose_mul {R S : Type*} [Fintype R]
    [Fintype S] (A : Matrix R S ℂ) : ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast; exact Finset.sum_comm

private lemma frobenius_norm_sq_unitary_mul {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S]
    (U : Matrix.unitaryGroup R ℂ) (A : Matrix R S ℂ) :
    ‖(U : Matrix R R ℂ) * A‖ ^ 2 = ‖A‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_coe_eq_trace_conjTranspose_mul,
    frobenius_norm_sq_coe_eq_trace_conjTranspose_mul]
  have hU : (U : Matrix R R ℂ)ᴴ * (U : Matrix R R ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hmul : ((U : Matrix R R ℂ) * A)ᴴ * ((U : Matrix R R ℂ) * A) = Aᴴ * A := by
    calc ((U : Matrix R R ℂ) * A)ᴴ * ((U : Matrix R R ℂ) * A)
        = Aᴴ * ((U : Matrix R R ℂ)ᴴ * (U : Matrix R R ℂ)) * A := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
  rw [hmul]

private lemma frobenius_norm_sq_mul_unitary {R S : Type*} [Fintype R] [Fintype S] [DecidableEq S]
    (A : Matrix R S ℂ) (V : Matrix.unitaryGroup S ℂ) :
    ‖A * (V : Matrix S S ℂ)‖ ^ 2 = ‖A‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_coe_eq_trace_conjTranspose_mul,
    frobenius_norm_sq_coe_eq_trace_conjTranspose_mul]
  have hV : (V : Matrix S S ℂ) * (V : Matrix S S ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.2
  calc ((A * (V : Matrix S S ℂ))ᴴ * (A * (V : Matrix S S ℂ))).trace
      = ((V : Matrix S S ℂ)ᴴ * ((Aᴴ * A) * (V : Matrix S S ℂ))).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (((Aᴴ * A) * (V : Matrix S S ℂ)) * (V : Matrix S S ℂ)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = ((Aᴴ * A) * ((V : Matrix S S ℂ) * (V : Matrix S S ℂ)ᴴ)).trace := by rw [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hV, Matrix.mul_one]

private lemma frobenius_norm_sq_submatrix_equiv {R S R' S' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] [Fintype S'] (eR : R' ≃ R) (eS : S' ≃ S)
    (A : Matrix R S ℂ) : ‖A.submatrix eR eS‖ ^ 2 = ‖A‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum, Matrix.submatrix_apply]
  rw [eR.sum_comp (fun r ↦ ∑ j : S', ‖A r (eS j)‖ ^ 2)]
  exact Finset.sum_congr rfl fun r _ ↦ eS.sum_comp (fun s ↦ ‖A r s‖ ^ 2)

private lemma frobenius_norm_sq_eq_sum_col_norm_sq {R P : Type*} [Fintype R] [Fintype P]
    (M : Matrix R P ℂ) : ‖M‖ ^ 2 = ∑ p : P, ‖WithLp.toLp 2 (fun r : R ↦ M r p)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦
    (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun r : R ↦ M r p)).symm

/-- For any square complex matrix `A`, `‖A‖ ^ 2 ≤ card S * ‖Matrix.toEuclideanCLM A‖ ^ 2`
in `Matrix.Norms.Frobenius` scope. -/
theorem frobenius_norm_sq_le_card_mul_l2OpNorm_sq {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℂ) :
    ‖A‖ ^ 2 ≤ (Fintype.card S : ℝ) * ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A‖ ^ 2 := by
  set T := Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A
  rw [frobenius_norm_sq_eq_sum_col_norm_sq]
  calc ∑ j : S, ‖WithLp.toLp 2 (fun i : S ↦ A i j)‖ ^ 2
      ≤ ∑ _ : S, ‖T‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        let ej : EuclideanSpace ℂ S := PiLp.single 2 j (1 : ℂ)
        have hcol : T ej = WithLp.toLp 2 (fun i : S ↦ A i j) := by
          ext i; simp [T, ej, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_single]
        have hle : ‖WithLp.toLp 2 (fun i : S ↦ A i j)‖ ≤ ‖T‖ := by
          rw [← hcol]; simpa [ej, PiLp.norm_single] using T.le_opNorm ej
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (Fintype.card S : ℝ) * ‖T‖ ^ 2 := by simp

/-- Entrywise maximum norm `max_{i, j} ‖A i j‖` of a rectangular complex matrix `A`. -/
noncomputable def matrixMaxNorm {R S : Type*} [Fintype R] [Fintype S] (A : Matrix R S ℂ) : ℝ :=
  NNReal.toReal ((Finset.univ : Finset (R × S)).sup fun p ↦ ‖A p.1 p.2‖₊)

/-- Definitional expansion of `matrixMaxNorm`. -/
lemma matrixMaxNorm_def {R S : Type*} [Fintype R] [Fintype S] (A : Matrix R S ℂ) :
    matrixMaxNorm A = NNReal.toReal ((Finset.univ : Finset (R × S)).sup fun p ↦ ‖A p.1 p.2‖₊) := by
  rfl

/-- `matrixMaxNorm A` is always nonnegative. -/
theorem matrixMaxNorm_nonneg {R S : Type*} [Fintype R] [Fintype S] (A : Matrix R S ℂ) :
    0 ≤ matrixMaxNorm A := by rw [matrixMaxNorm_def]; exact NNReal.coe_nonneg _

/-- Every entry of `A` has modulus bounded above by `matrixMaxNorm A`. -/
theorem norm_entry_le_matrixMaxNorm {R S : Type*} [Fintype R] [Fintype S]
    (A : Matrix R S ℂ) (i : R) (j : S) : ‖A i j‖ ≤ matrixMaxNorm A := by
  rw [matrixMaxNorm_def]
  exact_mod_cast Finset.le_sup (f := fun p : R × S ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))

/-- Universal upper-bound characterization of `matrixMaxNorm A`. -/
@[simp, grind =]
theorem matrixMaxNorm_le_iff {R S : Type*} [Fintype R] [Fintype S] {A : Matrix R S ℂ} {c : ℝ} :
    matrixMaxNorm A ≤ c ↔ 0 ≤ c ∧ ∀ (i : R) (j : S), ‖A i j‖ ≤ c := by
  refine ⟨fun h ↦ ⟨(matrixMaxNorm_nonneg A).trans h,
    fun i j ↦ (norm_entry_le_matrixMaxNorm A i j).trans h⟩, fun ⟨hc, hall⟩ ↦ ?_⟩
  rw [matrixMaxNorm_def]
  have hsup : ((Finset.univ : Finset (R × S)).sup fun p ↦ ‖A p.1 p.2‖₊) ≤ ⟨c, hc⟩ :=
    Finset.sup_le fun p _ ↦ by exact_mod_cast hall p.1 p.2
  exact_mod_cast hsup

/-- For a square complex matrix `A`, `matrixMaxNorm A ≤ ‖Matrix.toEuclideanCLM A‖`. -/
theorem matrixMaxNorm_le_l2OpNorm {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℂ) :
    matrixMaxNorm A ≤ ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A‖ := by
  rw [matrixMaxNorm_le_iff]; refine ⟨norm_nonneg _, fun i j ↦ ?_⟩
  let ej : EuclideanSpace ℂ S := PiLp.single 2 j (1 : ℂ)
  have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  calc ‖A i j‖
      = ‖(Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A ej).ofLp i‖ := by
        simp [ej, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_single]
    _ ≤ ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A ej‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A‖ := by
        simpa [hej] using (Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A).le_opNorm ej

/-- Reindexing rows and columns by equivalences preserves the singular-value sequence. -/
theorem singularValues_toEuclideanLin_submatrix_equiv {R S R' S' : Type*}
    [Fintype R] [Fintype S] [DecidableEq S] [Fintype R'] [Fintype S'] [DecidableEq S']
    (eR : R' ≃ R) (eS : S' ≃ S) (A : Matrix R S ℂ) :
    (Matrix.toEuclideanLin (A.submatrix eR eS)).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
  let uS : EuclideanSpace ℂ S' ≃ₗᵢ[ℂ] EuclideanSpace ℂ S :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun s ↦ x.ofLp (eS.symm s))
      invFun := fun y ↦ WithLp.toLp 2 (fun s' ↦ y.ofLp (eS s'))
      left_inv := fun x ↦ by ext s'; simp
      right_inv := fun y ↦ by ext s; simp
      map_add' := fun x y ↦ by ext s; simp
      map_smul' := fun c x ↦ by ext s; simp
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact eS.symm.sum_comp fun s' ↦ ‖x.ofLp s'‖ ^ 2 }
  have hnorm : ∀ x : EuclideanSpace ℂ S',
      ‖Matrix.toEuclideanLin (A.submatrix eR eS) x‖ =
        ‖(Matrix.toEuclideanLin A ∘ₗ (uS : EuclideanSpace ℂ S' →ₗ[ℂ] EuclideanSpace ℂ S)) x‖ :=
    fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord (r' : R') : (Matrix.toEuclideanLin (A.submatrix eR eS) x).ofLp r' =
          (Matrix.toEuclideanLin A (uS x)).ofLp (eR r') := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, uS,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
        exact (eS.symm.sum_comp fun s' ↦ A (eR r') (eS s') * x.ofLp s').symm.trans
          (Finset.sum_congr rfl fun s _ ↦ by simp)
      simp_rw [hcoord]; exact eR.sum_comp fun r ↦ ‖(Matrix.toEuclideanLin A (uS x)).ofLp r‖ ^ 2
  rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- Reindexing rows and columns by equivalences preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_submatrix_equiv {R S R' S' : Type*}
    [Fintype R] [Fintype S] [DecidableEq S] [Fintype R'] [Fintype S'] [DecidableEq S']
    (eR : R' ≃ R) (eS : S' ≃ S) (A : Matrix R S ℂ) :
    Matrix.minSingularValue (A.submatrix eR eS) = Matrix.minSingularValue A := by
  simp only [Matrix.minSingularValue_def, singularValues_toEuclideanLin_submatrix_equiv eR eS A,
    Fintype.card_congr eS]

/-- When `S` is nonempty, `Matrix.minSingularValue A` is attained at a unit vector. -/
theorem exists_unit_norm_eq_minSingularValue {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq S] [Nonempty S] (A : Matrix R S ℂ) :
    ∃ v : EuclideanSpace ℂ S,
      ‖v‖ = 1 ∧ ‖Matrix.toEuclideanLin A v‖ = Matrix.minSingularValue A := by
  set T := Matrix.toEuclideanLin A
  have hlt : Fintype.card S - 1 < Module.finrank ℂ (EuclideanSpace ℂ S) := by
    rw [finrank_euclideanSpace]; have := Fintype.card_pos (α := S); omega
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ S)) := ⟨Fintype.card S - 1, hlt⟩
  exact ⟨T.rightSingularBasis idx, T.rightSingularBasis.norm_eq_one idx, by
    rw [T.norm_apply_rightSingularBasis idx, Matrix.minSingularValue_def]⟩

/-- Variational `sInf` formula for `Matrix.minSingularValue A` over unit vectors (`[Nonempty S]`).
-/
theorem minSingularValue_eq_sInf {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq S] [Nonempty S] (A : Matrix R S ℂ) :
    Matrix.minSingularValue A =
      sInf ((fun v : EuclideanSpace ℂ S ↦ ‖Matrix.toEuclideanLin A v‖) '' {v | ‖v‖ = 1}) := by
  obtain ⟨v₀, hv₀_norm, hv₀_eq⟩ := exists_unit_norm_eq_minSingularValue A
  have hleast : IsLeast
      ((fun v : EuclideanSpace ℂ S ↦ ‖Matrix.toEuclideanLin A v‖) '' {v | ‖v‖ = 1})
      (Matrix.minSingularValue A) := ⟨⟨v₀, hv₀_norm, hv₀_eq⟩, by
    rintro _ ⟨v, hv, rfl⟩; rw [Set.mem_ofPred_eq] at hv
    simpa [hv] using Matrix.minSingularValue_mul_norm_le A v⟩
  exact hleast.csInf_eq.symm

/-- For a `1 × 1` complex matrix `A`, `Matrix.minSingularValue A = ‖A 0 0‖`. -/
theorem minSingularValue_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.minSingularValue A = ‖A 0 0‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := PiLp.single 2 0 (1 : ℂ)
  have hsv := (Matrix.toEuclideanLin A).singularValues_eq_single_of_finrank_eq_one
    (by simp [finrank_euclideanSpace]) (x := e₀) (by simp [e₀, PiLp.norm_single])
  rw [Matrix.minSingularValue_def, hsv]
  simp only [Fintype.card_fin, Nat.sub_self, Finsupp.single_eq_same]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [e₀, Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- A square complex matrix with `0 < Matrix.minSingularValue A` is invertible (`IsUnit`). -/
theorem isUnit_of_minSingularValue_pos {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℂ} (hA : 0 < Matrix.minSingularValue A) : IsUnit A := by
  have hinj : Function.Injective (Matrix.toEuclideanLin A) :=
    ((Matrix.minSingularValue_pos_iff A).mp hA).2
  have hker : LinearMap.ker (Matrix.toEuclideanLin A) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hnd : (Matrix.toEuclideanLin A).normDet ≠ 0 := fun h0 ↦
    ((Matrix.toEuclideanLin A).normDet_eq_zero_iff_ker_ne_bot.mp h0) hker
  rw [LinearMap.normDet_eq_norm_det, LinearMap.det_toLpLin, norm_ne_zero_iff] at hnd
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hnd)

/-- For `[Nonempty S]` and `IsUnit A`, `(‖Matrix.toEuclideanCLM A⁻¹‖)⁻¹ = A.minSingularValue`. -/
theorem inv_l2OpNorm_inv_eq_minSingularValue {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] (A : Matrix S S ℂ) (hA : IsUnit A) :
    (‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A⁻¹‖)⁻¹ = Matrix.minSingularValue A := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  set T := Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A
  set Tinv := Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) A⁻¹
  have hleft : ∀ x, Tinv (T x) = x := fun x ↦ by
    change (Tinv * T) x = x
    rw [← map_mul, Matrix.nonsing_inv_mul A hdet, map_one, one_apply_eq_self]
  have hright : ∀ y, T (Tinv y) = y := fun y ↦ by
    change (T * Tinv) y = y
    rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one, one_apply_eq_self]
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_norm_eq_minSingularValue A
  have hprod : 1 ≤ ‖Tinv‖ * Matrix.minSingularValue A := by
    calc (1 : ℝ) = ‖v‖ := hv_norm.symm
      _ = ‖Tinv (T v)‖ := by rw [hleft v]
      _ ≤ ‖Tinv‖ * ‖T v‖ := Tinv.le_opNorm (T v)
      _ = ‖Tinv‖ * Matrix.minSingularValue A := by
        rw [← hv_eq, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
  have hTinv_pos : 0 < ‖Tinv‖ := by
    by_contra hle; push Not at hle; nlinarith [norm_nonneg Tinv, Matrix.minSingularValue_nonneg A]
  have hmin_pos : 0 < Matrix.minSingularValue A := by
    by_contra hle; push Not at hle; nlinarith [norm_nonneg Tinv, Matrix.minSingularValue_nonneg A]
  refine le_antisymm ((inv_le_iff_one_le_mul₀' hTinv_pos).mpr hprod)
    ((le_inv_comm₀ hmin_pos hTinv_pos).mpr ?_)
  refine Tinv.opNorm_le_bound (inv_nonneg.mpr hmin_pos.le) fun w ↦ ?_
  have hw : Matrix.minSingularValue A * ‖Tinv w‖ ≤ ‖w‖ := by
    calc Matrix.minSingularValue A * ‖Tinv w‖
        ≤ ‖Matrix.toEuclideanLin A (Tinv w)‖ := Matrix.minSingularValue_mul_norm_le A (Tinv w)
      _ = ‖T (Tinv w)‖ := by rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
      _ = ‖w‖ := by rw [hright w]
  calc ‖Tinv w‖ = (Matrix.minSingularValue A)⁻¹ * (Matrix.minSingularValue A * ‖Tinv w‖) := by
        field_simp [hmin_pos.ne']
    _ ≤ (Matrix.minSingularValue A)⁻¹ * ‖w‖ :=
        mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hmin_pos.le)

/-! ### Section 2: Frobenius Multiplication Lower Bound -/

/-- Squared Frobenius multiplication lower bound:
`Matrix.minSingularValue A ^ 2 * ‖B‖ ^ 2 ≤ ‖A * B‖ ^ 2` (`Matrix.Norms.Frobenius` scope). -/
theorem sq_minSingularValue_mul_frobenius_norm_sq_le {R S P : Type*}
    [Fintype R] [Fintype S] [DecidableEq S] [Fintype P] (A : Matrix R S ℂ) (B : Matrix S P ℂ) :
    Matrix.minSingularValue A ^ 2 * ‖B‖ ^ 2 ≤ ‖A * B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col_norm_sq B, frobenius_norm_sq_eq_sum_col_norm_sq (A * B),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hcol : WithLp.toLp 2 (fun r : R ↦ (A * B) r p) =
      Matrix.toEuclideanLin A (WithLp.toLp 2 (fun s : S ↦ B s p)) := by
    ext r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Matrix.minSingularValue_nonneg A) (norm_nonneg _))
    (Matrix.minSingularValue_mul_norm_le A (WithLp.toLp 2 (fun s : S ↦ B s p))) 2

/-- Frobenius multiplication lower bound (`\label{lemmasingvalue}`):
`Matrix.minSingularValue A * ‖B‖ ≤ ‖A * B‖` (`Matrix.Norms.Frobenius` scope). -/
theorem minSingularValue_mul_frobenius_norm_le {R S P : Type*}
    [Fintype R] [Fintype S] [DecidableEq S] [Fintype P] (A : Matrix R S ℂ) (B : Matrix S P ℂ) :
    Matrix.minSingularValue A * ‖B‖ ≤ ‖A * B‖ := by
  have hsqrt := Real.sqrt_le_sqrt (sq_minSingularValue_mul_frobenius_norm_sq_le A B)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Matrix.minSingularValue_nonneg A),
    Real.sqrt_sq (norm_nonneg B), Real.sqrt_sq (norm_nonneg (A * B))] at hsqrt

/-! ### Section 3: Determinant / Frobenius Lower Bounds -/

private lemma sum_sq_singularValues_eq_frobenius_norm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin n, (Matrix.toEuclideanLin M).singularValues i ^ 2 = ‖M‖ ^ 2 := by
  obtain ⟨U, V, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  conv_rhs => rw [hM, frobenius_norm_sq_mul_unitary, frobenius_norm_sq_unitary_mul]
  rw [frobenius_norm_sq_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Global minimum of `x ↦ x ^ (x / 2)` on `(0, ∞)`: `e^{-1 / (2 e)} ≤ x ^ (x / 2)`. -/
theorem exp_neg_inv_two_exp_le_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.exp (-1 / (2 * Real.exp 1)) ≤ x ^ (x / 2) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos hx (Real.exp_pos 1))
  rw [Real.log_mul hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have hmul : -(x * Real.exp 1)⁻¹ * (x / 2) ≤ Real.log x * (x / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsimp : -(x * Real.exp 1)⁻¹ * (x / 2) = -1 / (2 * Real.exp 1) := by
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp [hx.ne', he]
  linarith

/-- Güngör's refinement of the Piazza–Politi determinant lower bound (`2 ≤ card L`). -/
theorem norm_det_mul_rpow_le_minSingularValue {L : Type*} [Fintype L] [DecidableEq L]
    (hL : 2 ≤ Fintype.card L) (A : Matrix L L ℂ) :
    ‖A.det‖ * (((Fintype.card L : ℝ) - 1) / (‖A‖ ^ 2)) ^
        (((Fintype.card L : ℝ) - 1) / 2) ≤ Matrix.minSingularValue A := by
  rcases eq_or_ne A.det 0 with hdet | hdet
  · simp [hdet, Matrix.minSingularValue_nonneg]
  · set m : ℕ := Fintype.card L - 1
    have hcard : Fintype.card L = m + 1 := by omega
    have hcard_real : (Fintype.card L : ℝ) - 1 = (m : ℝ) := by rw [hcard]; push_cast; ring
    let e : Fin (m + 1) ≃ L := (Fintype.equivOfCardEq (by simp [hcard])).symm
    set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := A.submatrix e e
    have hM_det : M.det = A.det := Matrix.det_submatrix_equiv_self e A
    rw [← hM_det, ← frobenius_norm_sq_submatrix_equiv e e A,
      ← minSingularValue_submatrix_equiv e e A, hcard_real]
    set σ : Fin (m + 1) → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
    have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ (Matrix.toEuclideanLin M).singularValues_nonneg i
    have hprod_det : (∏ i : Fin m, σ i.castSucc) * σ (Fin.last m) = ‖M.det‖ := by
      rw [← Fin.prod_univ_castSucc]; exact Matrix.prod_singularValues_eq_norm_det M
    have hsum_hs : (∑ i : Fin m, σ i.castSucc ^ 2) + σ (Fin.last m) ^ 2 = ‖M‖ ^ 2 := by
      rw [← Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ σ i ^ 2)]
      exact sum_sq_singularValues_eq_frobenius_norm_sq M
    have hM_ne : M ≠ 0 := fun h0 ↦ hdet (by rw [← hM_det, h0, Matrix.det_zero])
    have hhs_pos : 0 < ‖M‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hM_ne)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hsum_le : ∑ i : Fin m, σ i.castSucc ^ 2 ≤ ‖M‖ ^ 2 := by
      linarith [sq_nonneg (σ (Fin.last m))]
    have hamgm : (∏ i : Fin m, σ i.castSucc ^ 2) ^ ((m : ℝ)⁻¹) ≤ ‖M‖ ^ 2 / (m : ℝ) := by
      have hgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ σ i.castSucc ^ 2) (fun _ _ ↦ zero_le_one)
        (by simpa using hm_pos) (fun i _ ↦ sq_nonneg (σ i.castSucc))
      have hgm' : (∏ i : Fin m, σ i.castSucc ^ 2) ^ ((m : ℝ)⁻¹) ≤
          (∑ i : Fin m, σ i.castSucc ^ 2) / (m : ℝ) := by simpa [Real.rpow_one] using hgm
      exact hgm'.trans (div_le_div_of_nonneg_right hsum_le hm_pos.le)
    have hprod_nonneg : 0 ≤ ∏ i : Fin m, σ i.castSucc :=
      Finset.prod_nonneg fun i _ ↦ hσ_nonneg i.castSucc
    have hprod_bound : ∏ i : Fin m, σ i.castSucc ≤
        (‖M‖ ^ 2 / (m : ℝ)) ^ ((m : ℝ) / 2) := by
      have hrpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ sq_nonneg _) _)
        hamgm (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
      have hlhs : ((∏ i : Fin m, σ i.castSucc ^ 2) ^ ((m : ℝ)⁻¹)) ^ ((m : ℝ) / 2) =
          ∏ i : Fin m, σ i.castSucc := by
        rw [Finset.prod_pow, ← Real.rpow_two (∏ i : Fin m, σ i.castSucc),
          ← Real.rpow_mul hprod_nonneg, ← Real.rpow_mul hprod_nonneg]
        have hexp : (2 : ℝ) * (m : ℝ)⁻¹ * ((m : ℝ) / 2) = 1 := by field_simp [hm_pos.ne']
        rw [hexp, Real.rpow_one]
      rwa [hlhs] at hrpow
    have hratio : (∏ i : Fin m, σ i.castSucc) *
        ((m : ℝ) / (‖M‖ ^ 2)) ^ ((m : ℝ) / 2) ≤ 1 := by
      calc (∏ i : Fin m, σ i.castSucc) * ((m : ℝ) / (‖M‖ ^ 2)) ^ ((m : ℝ) / 2)
          ≤ (‖M‖ ^ 2 / (m : ℝ)) ^ ((m : ℝ) / 2) *
              ((m : ℝ) / (‖M‖ ^ 2)) ^ ((m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hprod_bound (Real.rpow_nonneg (by positivity) _)
        _ = ((‖M‖ ^ 2 / (m : ℝ)) * ((m : ℝ) / (‖M‖ ^ 2))) ^ ((m : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
        _ = 1 := by
            have h1 : (‖M‖ ^ 2 / (m : ℝ)) * ((m : ℝ) / (‖M‖ ^ 2)) = 1 := by
              field_simp [hm_pos.ne', hhs_pos.ne']
            rw [h1, Real.one_rpow]
    rw [← hprod_det,
      show Matrix.minSingularValue M = σ (Fin.last m) by simp [Matrix.minSingularValue_def, σ]]
    calc (∏ i : Fin m, σ i.castSucc) * σ (Fin.last m) *
          ((m : ℝ) / (‖M‖ ^ 2)) ^ ((m : ℝ) / 2)
        = ((∏ i : Fin m, σ i.castSucc) * ((m : ℝ) / (‖M‖ ^ 2)) ^ ((m : ℝ) / 2)) *
            σ (Fin.last m) := by ring
      _ ≤ 1 * σ (Fin.last m) := mul_le_mul_of_nonneg_right hratio (hσ_nonneg (Fin.last m))
      _ = σ (Fin.last m) := one_mul _

/-- Unified determinant / Frobenius lower bound for `Matrix.minSingularValue A`, valid for every
nonempty finite index type `L` (`1 ≤ card L`, covering both `card L = 1` and `2 ≤ card L`). -/
theorem exp_mul_norm_det_mul_rpow_le_minSingularValue
    {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (A : Matrix L L ℂ) :
    Real.exp (-1 / (2 * Real.exp 1)) * ‖A.det‖ *
        (‖A‖ ^ 2) ^ (-(((Fintype.card L : ℝ) - 1) / 2)) ≤ Matrix.minSingularValue A := by
  have hpos_card : 1 ≤ Fintype.card L := Fintype.card_pos
  rcases eq_or_lt_of_le hpos_card with hcard1 | hcard2
  · have hexp_zero : -(((Fintype.card L : ℝ) - 1) / 2) = 0 := by rw [← hcard1]; norm_num
    rw [hexp_zero, Real.rpow_zero, mul_one]
    let e : Fin 1 ≃ L := (Fintype.equivOfCardEq (by simp [← hcard1])).symm
    rw [← Matrix.det_submatrix_equiv_self e A, ← minSingularValue_submatrix_equiv e e A,
      Matrix.det_fin_one, minSingularValue_fin_one]
    have hexp_le_one : Real.exp (-1 / (2 * Real.exp 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le_one (norm_nonneg _)
  · rcases eq_or_ne A.det 0 with hdet | hdet
    · simp [hdet, Matrix.minSingularValue_nonneg]
    · have hA_ne : A ≠ 0 := fun h0 ↦ hdet (by rw [h0, Matrix.det_zero])
      have hhs_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA_ne)
      set x : ℝ := (Fintype.card L : ℝ) - 1
      have hx_pos : 0 < x := by
        have h2 : (2 : ℝ) ≤ (Fintype.card L : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hcard2)
        linarith
      have hsplit : (x / (‖A‖ ^ 2)) ^ (x / 2) =
          x ^ (x / 2) * (‖A‖ ^ 2) ^ (-(x / 2)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.mpr hhs_pos.le),
          Real.inv_rpow hhs_pos.le, Real.rpow_neg hhs_pos.le]
      have hexp_le := exp_neg_inv_two_exp_le_rpow_half hx_pos
      calc Real.exp (-1 / (2 * Real.exp 1)) * ‖A.det‖ * (‖A‖ ^ 2) ^ (-(x / 2))
          = ‖A.det‖ * (Real.exp (-1 / (2 * Real.exp 1)) * (‖A‖ ^ 2) ^ (-(x / 2))) := by
            ring
        _ ≤ ‖A.det‖ * (x ^ (x / 2) * (‖A‖ ^ 2) ^ (-(x / 2))) := by gcongr
        _ = ‖A.det‖ * (x / (‖A‖ ^ 2)) ^ (x / 2) := by rw [← hsplit]
        _ ≤ Matrix.minSingularValue A :=
            norm_det_mul_rpow_le_minSingularValue (Nat.succ_le_of_lt hcard2) A

/-! ### Section 4: Block Matrices, Block Diagonal Dominance, Counterexample, and Repaired Bounds -/

/-- Assemble an `m × n` grid of `d × d` complex blocks into a block matrix. -/
def blockMatrix {m n d : ℕ} (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin m × Fin d) (Fin n × Fin d) ℂ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Definitional expansion of `blockMatrix`. -/
lemma blockMatrix_def {m n d : ℕ} (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    blockMatrix B = Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `blockMatrix B`. -/
@[simp, grind =]
theorem blockMatrix_apply {m n d : ℕ} (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ)
    (p : Fin m × Fin d) (q : Fin n × Fin d) : blockMatrix B p q = B p.1 q.1 p.2 q.2 := by rfl

/-- `‖blockMatrix B‖ ^ 2` equals the sum of `‖B i j‖ ^ 2` over all blocks
(`Matrix.Norms.Frobenius` scope). -/
theorem frobenius_norm_sq_blockMatrix {m n d : ℕ} (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ‖blockMatrix B‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖B i j‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum, blockMatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Multiplication of conformable block matrices corresponds to blockwise matrix multiplication. -/
theorem blockMatrix_mul {m n p d : ℕ}
    (A : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ) (B : Fin n → Fin p → Matrix (Fin d) (Fin d) ℂ) :
    blockMatrix A * blockMatrix B = blockMatrix (fun i k ↦ ∑ j : Fin n, A i j * B j k) := by
  ext ⟨i, r⟩ ⟨k, c⟩
  simp only [Matrix.mul_apply, blockMatrix_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private noncomputable def blockSlice {n d : ℕ} (x : EuclideanSpace ℂ (Fin n × Fin d))
    (j : Fin n) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun s : Fin d ↦ x (j, s))

private noncomputable def ofBlockSlices {n d : ℕ}
    (v : Fin n → EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin n × Fin d) :=
  WithLp.toLp 2 (fun p : Fin n × Fin d ↦ v p.1 p.2)

private lemma sum_norm_sq_blockSlice {n d : ℕ} (x : EuclideanSpace ℂ (Fin n × Fin d)) :
    ∑ j : Fin n, ‖blockSlice x j‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ EuclideanSpace.norm_sq_eq _

private lemma blockSlice_toEuclideanLin_blockMatrix {m n d : ℕ}
    (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin n × Fin d)) (i : Fin m) :
    blockSlice (Matrix.toEuclideanLin (blockMatrix B) x) i =
      ∑ j : Fin n, Matrix.toEuclideanLin (B i j) (blockSlice x j) := by
  ext r; simp only [blockSlice, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockMatrix_apply,
    Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply]

/-- Block-vector norm expansion of `‖Matrix.toEuclideanLin (blockMatrix B) x‖ ^ 2`. -/
theorem norm_sq_toEuclideanLin_blockMatrix {m n d : ℕ}
    (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin n × Fin d)) :
    ‖Matrix.toEuclideanLin (blockMatrix B) x‖ ^ 2 =
      ∑ i : Fin m,
        ‖∑ j : Fin n, Matrix.toEuclideanLin (B i j)
          (WithLp.toLp 2 (fun s : Fin d ↦ x (j, s)))‖ ^ 2 := by
  rw [← sum_norm_sq_blockSlice]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [blockSlice_toEuclideanLin_blockMatrix]; rfl

/-- Block-vector variational formula for `Matrix.minSingularValue (blockMatrix B)`
(`1 ≤ n`, `1 ≤ d`). -/
theorem minSingularValue_blockMatrix_eq_sInf {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (B : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix.minSingularValue (blockMatrix B) =
      sInf ((fun v : Fin n → EuclideanSpace ℂ (Fin d) ↦
        Real.sqrt (∑ i : Fin m, ‖∑ j : Fin n, Matrix.toEuclideanLin (B i j) (v j)‖ ^ 2)) ''
        {v | ∑ j : Fin n, ‖v j‖ ^ 2 = 1}) := by
  let _ : Nonempty (Fin n × Fin d) := ⟨(⟨0, hn⟩, ⟨0, hd⟩)⟩
  rw [minSingularValue_eq_sInf (blockMatrix B)]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨blockSlice x, by rw [sum_norm_sq_blockSlice, hx, one_pow], ?_⟩,
    fun ⟨v, hv, hy⟩ ↦ ⟨ofBlockSlices v, ?_, ?_⟩⟩
  · subst hy; dsimp only [blockSlice]
    rw [← norm_sq_toEuclideanLin_blockMatrix B x, Real.sqrt_sq (norm_nonneg _)]
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← sum_norm_sq_blockSlice, one_pow, ← hv]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun u ↦ ‖u‖ ^ 2) (by ext s; rfl)
  · subst hy
    have heq : ∑ i : Fin m, ‖∑ j : Fin n, Matrix.toEuclideanLin (B i j) (v j)‖ ^ 2 =
        ‖Matrix.toEuclideanLin (blockMatrix B) (ofBlockSlices v)‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_blockMatrix]; rfl
    rw [heq, Real.sqrt_sq (norm_nonneg _)]

/-- Strict block diagonal dominance by rows and columns with respect to `matrixMaxNorm`. -/
def IsMaxBlockDiagDominant {m d : ℕ} (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ ℓ : Fin m, IsUnit (B ℓ ℓ)) ∧
    ∀ ℓ : Fin m,
      ∑ i ∈ Finset.univ.erase ℓ, matrixMaxNorm (B ℓ i) < (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ ∧
      ∑ j ∈ Finset.univ.erase ℓ, matrixMaxNorm (B j ℓ) < (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹

/-- Definitional expansion of `IsMaxBlockDiagDominant`. -/
lemma isMaxBlockDiagDominant_def {m d : ℕ} (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    IsMaxBlockDiagDominant B ↔
      (∀ ℓ : Fin m, IsUnit (B ℓ ℓ)) ∧
        ∀ ℓ : Fin m,
          ∑ i ∈ Finset.univ.erase ℓ, matrixMaxNorm (B ℓ i) < (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ ∧
          ∑ j ∈ Finset.univ.erase ℓ, matrixMaxNorm (B j ℓ) < (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ := by
  rfl

/-- Entrywise-maximum-norm block row margin (`1 ≤ m`). -/
noncomputable def maxBlockRowMargin {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
    (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ - ∑ i ∈ Finset.univ.erase ℓ, matrixMaxNorm (B ℓ i)

/-- Definitional expansion of `maxBlockRowMargin`. -/
lemma maxBlockRowMargin_def {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    maxBlockRowMargin hm B =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
        (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ - ∑ i ∈ Finset.univ.erase ℓ, matrixMaxNorm (B ℓ i) := by rfl

/-- Entrywise-maximum-norm block column margin (`1 ≤ m`). -/
noncomputable def maxBlockColMargin {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
    (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ - ∑ j ∈ Finset.univ.erase ℓ, matrixMaxNorm (B j ℓ)

/-- Definitional expansion of `maxBlockColMargin`. -/
lemma maxBlockColMargin_def {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    maxBlockColMargin hm B =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
        (matrixMaxNorm (B ℓ ℓ)⁻¹)⁻¹ - ∑ j ∈ Finset.univ.erase ℓ, matrixMaxNorm (B j ℓ) := by rfl

/-- Under `IsMaxBlockDiagDominant B` and `1 ≤ m`, `maxBlockRowMargin hm B` is strictly positive. -/
theorem IsMaxBlockDiagDominant.maxBlockRowMargin_pos {m d : ℕ} (hm : 1 ≤ m)
    {B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ} (hB : IsMaxBlockDiagDominant B) :
    0 < maxBlockRowMargin hm B := by
  rw [maxBlockRowMargin_def, Finset.lt_inf'_iff]; exact fun ℓ _ ↦ sub_pos.mpr (hB.2 ℓ).1

/-- Under `IsMaxBlockDiagDominant B` and `1 ≤ m`, `maxBlockColMargin hm B` is strictly positive. -/
theorem IsMaxBlockDiagDominant.maxBlockColMargin_pos {m d : ℕ} (hm : 1 ≤ m)
    {B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ} (hB : IsMaxBlockDiagDominant B) :
    0 < maxBlockColMargin hm B := by
  rw [maxBlockColMargin_def, Finset.lt_inf'_iff]; exact fun ℓ _ ↦ sub_pos.mpr (hB.2 ℓ).2

/-- Strict block diagonal dominance by rows and columns in the Euclidean `ℓ²` operator norm. -/
def IsOpBlockDiagDominant {m d : ℕ} (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ ℓ : Fin m, IsUnit (B ℓ ℓ)) ∧
    ∀ ℓ : Fin m,
      ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖ <
        (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ ℓ)⁻¹‖)⁻¹ ∧
      ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖ <
        (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ ℓ)⁻¹‖)⁻¹

/-- Definitional expansion of `IsOpBlockDiagDominant`. -/
lemma isOpBlockDiagDominant_def {m d : ℕ} (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    IsOpBlockDiagDominant B ↔
      (∀ ℓ : Fin m, IsUnit (B ℓ ℓ)) ∧
        ∀ ℓ : Fin m,
          ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖ <
            (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ ℓ)⁻¹‖)⁻¹ ∧
          ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖ <
            (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ ℓ)⁻¹‖)⁻¹ := by rfl

/-- Euclidean `ℓ²` operator-norm row margin (`1 ≤ m`). -/
noncomputable def opBlockRowMargin {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
    Matrix.minSingularValue (B ℓ ℓ) -
      ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖

/-- Definitional expansion of `opBlockRowMargin`. -/
lemma opBlockRowMargin_def {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    opBlockRowMargin hm B =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
        Matrix.minSingularValue (B ℓ ℓ) -
          ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖ := by
  rfl

/-- Euclidean `ℓ²` operator-norm column margin (`1 ≤ m`). -/
noncomputable def opBlockColMargin {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
    Matrix.minSingularValue (B ℓ ℓ) -
      ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖

/-- Definitional expansion of `opBlockColMargin`. -/
lemma opBlockColMargin_def {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    opBlockColMargin hm B =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
        Matrix.minSingularValue (B ℓ ℓ) -
          ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖ := by
  rfl

private lemma inv_l2OpNorm_le_inv_matrixMaxNorm_of_isUnit {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsUnit M) :
    (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M⁻¹‖)⁻¹ ≤ (matrixMaxNorm M⁻¹)⁻¹ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hne : M⁻¹ ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mul_zero] at hmul
    exact zero_ne_one (congrArg (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X ⟨0, hd⟩ ⟨0, hd⟩) hmul)
  have hmax_pos : 0 < matrixMaxNorm M⁻¹ := by
    by_contra hle; push Not at hle
    exact hne (Matrix.ext fun i j ↦ norm_le_zero_iff.mp ((matrixMaxNorm_le_iff.mp hle).2 i j))
  exact inv_anti₀ hmax_pos (matrixMaxNorm_le_l2OpNorm M⁻¹)

/-- For `1 ≤ d`, operator-norm block diagonal dominance implies max-norm dominance. -/
theorem IsOpBlockDiagDominant.isMaxBlockDiagDominant {m d : ℕ} (hd : 1 ≤ d)
    {B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ} (hB : IsOpBlockDiagDominant B) :
    IsMaxBlockDiagDominant B :=
  ⟨hB.1, fun ℓ ↦
    let hdiag := inv_l2OpNorm_le_inv_matrixMaxNorm_of_isUnit hd (hB.1 ℓ)
    ⟨(Finset.sum_le_sum fun i _ ↦ matrixMaxNorm_le_l2OpNorm (B ℓ i)).trans_lt
      ((hB.2 ℓ).1.trans_le hdiag),
     (Finset.sum_le_sum fun j _ ↦ matrixMaxNorm_le_l2OpNorm (B j ℓ)).trans_lt
      ((hB.2 ℓ).2.trans_le hdiag)⟩⟩

/-- For `1 ≤ m`, `1 ≤ d`, and invertible diagonal blocks, `opBlockRowMargin ≤ maxBlockRowMargin`. -/
theorem opBlockRowMargin_le_maxBlockRowMargin {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ} (hdiag : ∀ ℓ : Fin m, IsUnit (B ℓ ℓ)) :
    opBlockRowMargin hm B ≤ maxBlockRowMargin hm B := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [maxBlockRowMargin_def, Finset.le_inf'_iff]; intro ℓ hℓ; rw [opBlockRowMargin_def]
  refine (Finset.inf'_le _ hℓ).trans ?_
  rw [← inv_l2OpNorm_inv_eq_minSingularValue (B ℓ ℓ) (hdiag ℓ)]
  exact sub_le_sub (inv_l2OpNorm_le_inv_matrixMaxNorm_of_isUnit hd (hdiag ℓ))
    (Finset.sum_le_sum fun i _ ↦ matrixMaxNorm_le_l2OpNorm (B ℓ i))

/-- For `1 ≤ m`, `1 ≤ d`, and invertible diagonal blocks, `opBlockColMargin ≤ maxBlockColMargin`. -/
theorem opBlockColMargin_le_maxBlockColMargin {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ} (hdiag : ∀ ℓ : Fin m, IsUnit (B ℓ ℓ)) :
    opBlockColMargin hm B ≤ maxBlockColMargin hm B := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [maxBlockColMargin_def, Finset.le_inf'_iff]; intro ℓ hℓ; rw [opBlockColMargin_def]
  refine (Finset.inf'_le _ hℓ).trans ?_
  rw [← inv_l2OpNorm_inv_eq_minSingularValue (B ℓ ℓ) (hdiag ℓ)]
  exact sub_le_sub (inv_l2OpNorm_le_inv_matrixMaxNorm_of_isUnit hd (hdiag ℓ))
    (Finset.sum_le_sum fun j _ ↦ matrixMaxNorm_le_l2OpNorm (B j ℓ))

/-! #### Hadamard Counterexample to the Max-Norm Block Varah Inequality -/

/-- Unitary `2 × 2` Hadamard block `(1 / √2) * [[1, 1], [1, -1]]`. -/
noncomputable def hadamardTwoBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ (1 / Real.sqrt 2 : ℂ) * if i = 1 ∧ j = 1 then -1 else 1

/-- `2 × 2` block family whose four `2 × 2` blocks all equal `hadamardTwoBlock`. -/
noncomputable def hadamardBlockCounterexample : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ _ ↦ hadamardTwoBlock

private lemma inv_sqrt_two_mul_self_complex :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  field_simp [hne]; linear_combination -hsq

private lemma hadamardTwoBlock_mul_self : hadamardTwoBlock * hadamardTwoBlock = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardTwoBlock, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self_complex]
  norm_num

private lemma matrixMaxNorm_hadamardTwoBlock :
    matrixMaxNorm hadamardTwoBlock = 1 / Real.sqrt 2 := by
  have hentry (i j : Fin 2) : ‖hadamardTwoBlock i j‖ = 1 / Real.sqrt 2 := by
    simp only [hadamardTwoBlock, Matrix.of_apply, norm_mul]
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
    split_ifs <;> simp
  exact le_antisymm (matrixMaxNorm_le_iff.mpr ⟨by positivity, fun i j ↦ (hentry i j).le⟩)
    (by simpa [hentry] using norm_entry_le_matrixMaxNorm hadamardTwoBlock 0 0)

/-- `hadamardBlockCounterexample` satisfies `IsMaxBlockDiagDominant`. -/
theorem isMaxBlockDiagDominant_hadamardBlockCounterexample :
    IsMaxBlockDiagDominant hadamardBlockCounterexample := by
  refine ⟨fun _ ↦ IsUnit.of_mul_eq_one hadamardTwoBlock hadamardTwoBlock_mul_self, fun ℓ ↦ ?_⟩
  have hinv : (matrixMaxNorm (hadamardTwoBlock)⁻¹)⁻¹ = Real.sqrt 2 := by
    rw [Matrix.inv_eq_left_inv hadamardTwoBlock_mul_self, matrixMaxNorm_hadamardTwoBlock, one_div,
      inv_inv]
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase ℓ, matrixMaxNorm hadamardTwoBlock =
      1 / Real.sqrt 2 := by
    fin_cases ℓ
    · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      simp [herase, matrixMaxNorm_hadamardTwoBlock]
    · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp [herase, matrixMaxNorm_hadamardTwoBlock]
  have hlt : 1 / Real.sqrt 2 < Real.sqrt 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [hadamardBlockCounterexample, hinv, hsum]; exact ⟨hlt, hlt⟩

/-- The geometric-mean max-norm margin of `hadamardBlockCounterexample` is strictly positive. -/
theorem hadamardBlockCounterexample_sqrt_margins_pos :
    0 < Real.sqrt (maxBlockRowMargin (by decide) hadamardBlockCounterexample *
      maxBlockColMargin (by decide) hadamardBlockCounterexample) := by
  have hdom := isMaxBlockDiagDominant_hadamardBlockCounterexample
  exact Real.sqrt_pos.mpr (mul_pos (hdom.maxBlockRowMargin_pos (by decide))
    (hdom.maxBlockColMargin_pos (by decide)))

private lemma exists_ker_vec_hadamardBlockCounterexample :
    ∃ v : EuclideanSpace ℂ (Fin 2 × Fin 2), 0 < ‖v‖ ∧
      Matrix.toEuclideanLin (blockMatrix hadamardBlockCounterexample) v = 0 := by
  let v : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
      if p = (0, 0) then 1 else if p = (1, 0) then -1 else 0
  refine ⟨v, norm_pos_iff.mpr fun hv0 ↦ one_ne_zero (show (1 : ℂ) = 0 from by
      change v (0, 0) = 0; rw [hv0]; rfl), ?_⟩
  ext ⟨i, r⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockMatrix_apply,
    hadamardBlockCounterexample, Fintype.sum_prod_type, Fin.sum_univ_two, WithLp.ofLp_zero,
    Pi.zero_apply, v]
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have h01' : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
  have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have h11' : ((1 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
  simp only [↓reduceIte, h01, h01', h10, h11, h11']; ring

/-- `blockMatrix hadamardBlockCounterexample` is singular: its determinant vanishes. -/
theorem det_blockMatrix_hadamardBlockCounterexample :
    (blockMatrix hadamardBlockCounterexample).det = 0 := by
  obtain ⟨v, hv_pos, hBv⟩ := exists_ker_vec_hadamardBlockCounterexample
  have hker : LinearMap.ker
      (Matrix.toEuclideanLin (blockMatrix hadamardBlockCounterexample)) ≠ ⊥ := fun hbot ↦ by
    have hv_mem : v ∈ LinearMap.ker
        (Matrix.toEuclideanLin (blockMatrix hadamardBlockCounterexample)) := hBv
    rw [hbot, Submodule.mem_bot] at hv_mem; simp [hv_mem] at hv_pos
  have hnd := (Matrix.toEuclideanLin
    (blockMatrix hadamardBlockCounterexample)).normDet_eq_zero_iff_ker_ne_bot.mpr hker
  rwa [LinearMap.normDet_eq_norm_det, LinearMap.det_toLpLin, norm_eq_zero] at hnd

/-- `blockMatrix hadamardBlockCounterexample` has smallest singular value `0`. -/
theorem minSingularValue_blockMatrix_hadamardBlockCounterexample :
    Matrix.minSingularValue (blockMatrix hadamardBlockCounterexample) = 0 := by
  obtain ⟨v, hv_pos, hBv⟩ := exists_ker_vec_hadamardBlockCounterexample
  have hle := Matrix.minSingularValue_mul_norm_le (blockMatrix hadamardBlockCounterexample) v
  rw [hBv, norm_zero] at hle
  nlinarith [Matrix.minSingularValue_nonneg (blockMatrix hadamardBlockCounterexample)]

/-- Counterexample to the entrywise-maximum-norm block Varah lower bound. -/
theorem hadamardBlockCounterexample_minSingularValue_lt_sqrt_margins :
    Matrix.minSingularValue (blockMatrix hadamardBlockCounterexample) <
      Real.sqrt (maxBlockRowMargin (by decide) hadamardBlockCounterexample *
        maxBlockColMargin (by decide) hadamardBlockCounterexample) := by
  rw [minSingularValue_blockMatrix_hadamardBlockCounterexample]
  exact hadamardBlockCounterexample_sqrt_margins_pos

/-! #### Repaired Operator-Norm Feingold–Varga / Varah / Johnson Block Bounds -/

private lemma sum_erase_offDiag_swap {m : ℕ} (g : Fin m → Fin m → ℝ) (s : Fin m → ℝ) :
    ∑ ℓ : Fin m, ∑ i ∈ Finset.univ.erase ℓ, g ℓ i * s i =
      ∑ ℓ : Fin m, (∑ j ∈ Finset.univ.erase ℓ, g j ℓ) * s ℓ := by
  have hite (a : Fin m) (f : Fin m → ℝ) :
      ∑ b ∈ Finset.univ.erase a, f b = ∑ b : Fin m, if b = a then 0 else f b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
  calc ∑ ℓ : Fin m, ∑ i ∈ Finset.univ.erase ℓ, g ℓ i * s i
      = ∑ ℓ : Fin m, ∑ i : Fin m, if i = ℓ then 0 else g ℓ i * s i :=
        Finset.sum_congr rfl fun ℓ _ ↦ hite ℓ _
    _ = ∑ i : Fin m, ∑ ℓ : Fin m, if i = ℓ then 0 else g ℓ i * s i := Finset.sum_comm
    _ = ∑ ℓ : Fin m, ∑ j : Fin m, if j = ℓ then 0 else g j ℓ * s ℓ :=
        Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases h : ℓ = j <;> simp [h, eq_comm]
    _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.erase ℓ, g j ℓ * s ℓ :=
        Finset.sum_congr rfl fun ℓ _ ↦ (hite ℓ _).symm
    _ = ∑ ℓ : Fin m, (∑ j ∈ Finset.univ.erase ℓ, g j ℓ) * s ℓ :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Arithmetic-mean operator-norm block diagonal dominance lower bound (Feingold–Varga / Johnson):
`(α + β) / 2 ≤ Matrix.minSingularValue (blockMatrix B)` (`1 ≤ m`, `1 ≤ d`). -/
theorem add_div_two_le_minSingularValue_blockMatrix {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) {α β : ℝ}
    (hα : ∀ ℓ : Fin m, α ≤ Matrix.minSingularValue (B ℓ ℓ) -
      ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖)
    (hβ : ∀ ℓ : Fin m, β ≤ Matrix.minSingularValue (B ℓ ℓ) -
      ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖) :
    (α + β) / 2 ≤ Matrix.minSingularValue (blockMatrix B) := by
  let _ : Nonempty (Fin m × Fin d) := ⟨(⟨0, hm⟩, ⟨0, hd⟩)⟩
  obtain ⟨x, hx_norm, hx_min⟩ := exists_unit_norm_eq_minSingularValue (blockMatrix B)
  set c : ℝ := Matrix.minSingularValue (blockMatrix B)
  set u : Fin m → ℝ := fun ℓ ↦ ‖blockSlice x ℓ‖
  set w : Fin m → ℝ := fun ℓ ↦ ‖blockSlice (Matrix.toEuclideanLin (blockMatrix B) x) ℓ‖
  set N : Fin m → Fin m → ℝ := fun i j ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B i j)‖
  have hu_sq : ∑ ℓ : Fin m, u ℓ ^ 2 = 1 := by simpa [u, hx_norm] using sum_norm_sq_blockSlice x
  have hw_sq : ∑ ℓ : Fin m, w ℓ ^ 2 = c ^ 2 := by
    simpa [w, c, hx_min] using sum_norm_sq_blockSlice (Matrix.toEuclideanLin (blockMatrix B) x)
  have hrow_vec (ℓ : Fin m) :
      Matrix.minSingularValue (B ℓ ℓ) * u ℓ - ∑ i ∈ Finset.univ.erase ℓ, N ℓ i * u i ≤ w ℓ := by
    have hsplit : blockSlice (Matrix.toEuclideanLin (blockMatrix B) x) ℓ =
        Matrix.toEuclideanLin (B ℓ ℓ) (blockSlice x ℓ) +
          ∑ i ∈ Finset.univ.erase ℓ, Matrix.toEuclideanLin (B ℓ i) (blockSlice x i) := by
      rw [blockSlice_toEuclideanLin_blockMatrix, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
    have htri : ‖Matrix.toEuclideanLin (B ℓ ℓ) (blockSlice x ℓ)‖ ≤
        w ℓ + ‖∑ i ∈ Finset.univ.erase ℓ, Matrix.toEuclideanLin (B ℓ i) (blockSlice x i)‖ := by
      rw [eq_sub_of_add_eq hsplit.symm]; exact norm_sub_le _ _
    have hdiag_lb := Matrix.minSingularValue_mul_norm_le (B ℓ ℓ) (blockSlice x ℓ)
    have hoff_ub : ‖∑ i ∈ Finset.univ.erase ℓ, Matrix.toEuclideanLin (B ℓ i) (blockSlice x i)‖ ≤
        ∑ i ∈ Finset.univ.erase ℓ, N ℓ i * u i :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        simpa [N, u, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)).le_opNorm (blockSlice x i)
    linarith
  have hquad (ℓ : Fin m) :
      Matrix.minSingularValue (B ℓ ℓ) * u ℓ ^ 2 -
        (1 / 2 : ℝ) * ((∑ i ∈ Finset.univ.erase ℓ, N ℓ i) * u ℓ ^ 2) -
        (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase ℓ, N ℓ i * u i ^ 2) ≤ u ℓ * w ℓ := by
    have hmul := mul_le_mul_of_nonneg_left (hrow_vec ℓ) (norm_nonneg (blockSlice x ℓ))
    have hprod_sum : u ℓ * ∑ i ∈ Finset.univ.erase ℓ, N ℓ i * u i ≤
        (1 / 2 : ℝ) * ((∑ i ∈ Finset.univ.erase ℓ, N ℓ i) * u ℓ ^ 2) +
          (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase ℓ, N ℓ i * u i ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hN : 0 ≤ N ℓ i := norm_nonneg _
      have ham : u ℓ * u i ≤ (u ℓ ^ 2 + u i ^ 2) / 2 := by nlinarith [sq_nonneg (u ℓ - u i)]
      linarith [mul_le_mul_of_nonneg_left ham hN]
    nlinarith
  have hsum_quad : (α + β) / 2 ≤ ∑ ℓ : Fin m, u ℓ * w ℓ := by
    have h1 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hquad ℓ
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    rw [sum_erase_offDiag_swap N (fun i ↦ u i ^ 2)] at h1
    have h2 : ((α + β) / 2) * ∑ ℓ : Fin m, u ℓ ^ 2 ≤
        (∑ ℓ : Fin m, Matrix.minSingularValue (B ℓ ℓ) * u ℓ ^ 2) -
          (1 / 2 : ℝ) * (∑ ℓ : Fin m, (∑ i ∈ Finset.univ.erase ℓ, N ℓ i) * u ℓ ^ 2) -
          (1 / 2 : ℝ) * (∑ ℓ : Fin m, (∑ j ∈ Finset.univ.erase ℓ, N j ℓ) * u ℓ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hc_le : (α + β) / 2 ≤ Matrix.minSingularValue (B ℓ ℓ) -
          (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase ℓ, N ℓ i) -
          (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase ℓ, N j ℓ) := by linarith [hα ℓ, hβ ℓ]
      linarith [mul_le_mul_of_nonneg_right hc_le (sq_nonneg (u ℓ))]
    rw [hu_sq, mul_one] at h2; exact h2.trans h1
  have hcs : ∑ ℓ : Fin m, u ℓ * w ℓ ≤ c := by
    rcases eq_or_lt_of_le (Matrix.minSingularValue_nonneg (blockMatrix B)) with hc0 | hc_pos
    · have hw0 : ∑ ℓ : Fin m, w ℓ ^ 2 = 0 := by rw [hw_sq, show c = 0 from hc0.symm, sq, mul_zero]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦ sq_nonneg (w ℓ)).mp hw0
      have hsum0 : ∑ ℓ : Fin m, u ℓ * w ℓ = 0 :=
        Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [sq_eq_zero_iff.mp (hall0 ℓ hℓ), mul_zero]
      linarith
    · have h2c : (2 * c) * ∑ ℓ : Fin m, u ℓ * w ℓ ≤ 2 * c ^ 2 := by
        calc (2 * c) * ∑ ℓ : Fin m, u ℓ * w ℓ
            = ∑ ℓ : Fin m, 2 * c * (u ℓ * w ℓ) := Finset.mul_sum _ _ _
          _ ≤ ∑ ℓ : Fin m, (c ^ 2 * u ℓ ^ 2 + w ℓ ^ 2) :=
              Finset.sum_le_sum fun ℓ _ ↦ by nlinarith [sq_nonneg (c * u ℓ - w ℓ)]
          _ = c ^ 2 * (∑ ℓ : Fin m, u ℓ ^ 2) + ∑ ℓ : Fin m, w ℓ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 2 * c ^ 2 := by rw [hu_sq, hw_sq]; ring
      nlinarith
  exact hsum_quad.trans hcs

/-- Repaired Euclidean-operator Varah / Feingold–Varga / Johnson geometric-mean lower bound:
`Real.sqrt (α * β) ≤ Matrix.minSingularValue (blockMatrix B)` for `0 ≤ α, β` (`1 ≤ m`, `1 ≤ d`). -/
theorem sqrt_mul_le_minSingularValue_blockMatrix {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ ℓ : Fin m, α ≤ Matrix.minSingularValue (B ℓ ℓ) -
      ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖)
    (hβ : ∀ ℓ : Fin m, β ≤ Matrix.minSingularValue (B ℓ ℓ) -
      ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖) :
    Real.sqrt (α * β) ≤ Matrix.minSingularValue (blockMatrix B) := by
  have hgm : Real.sqrt (α * β) ≤ (α + β) / 2 := by
    rw [Real.sqrt_mul hα0]
    nlinarith [Real.sq_sqrt hα0, Real.sq_sqrt hβ0, sq_nonneg (Real.sqrt α - Real.sqrt β)]
  exact hgm.trans (add_div_two_le_minSingularValue_blockMatrix hm hd B hα hβ)

/-- Under nonnegative operator-norm margins, `√(opBlockRowMargin * opBlockColMargin)` bounds
`Matrix.minSingularValue (blockMatrix B)` from below (`1 ≤ m`, `1 ≤ d`). -/
theorem sqrt_opBlockMargins_le_minSingularValue_blockMatrix {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hrow : 0 ≤ opBlockRowMargin hm B) (hcol : 0 ≤ opBlockColMargin hm B) :
    Real.sqrt (opBlockRowMargin hm B * opBlockColMargin hm B) ≤
      Matrix.minSingularValue (blockMatrix B) :=
  sqrt_mul_le_minSingularValue_blockMatrix hm hd B hrow hcol
    (fun ℓ ↦ by rw [opBlockRowMargin_def]; exact Finset.inf'_le _ (Finset.mem_univ ℓ))
    (fun ℓ ↦ by rw [opBlockColMargin_def]; exact Finset.inf'_le _ (Finset.mem_univ ℓ))

/-- Positive operator-norm row and column margins (`0 < α, β`) imply `IsUnit (blockMatrix B)`. -/
theorem isUnit_blockMatrix_of_pos_opMargins {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (B : Fin m → Fin m → Matrix (Fin d) (Fin d) ℂ) {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∀ ℓ : Fin m, α ≤ Matrix.minSingularValue (B ℓ ℓ) -
      ∑ i ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B ℓ i)‖)
    (hβ : ∀ ℓ : Fin m, β ≤ Matrix.minSingularValue (B ℓ ℓ) -
      ∑ j ∈ Finset.univ.erase ℓ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B j ℓ)‖) :
    IsUnit (blockMatrix B) :=
  isUnit_of_minSingularValue_pos <|
    lt_of_lt_of_le (by linarith) (add_div_two_le_minSingularValue_blockMatrix hm hd B hα hβ)

/-! #### Block Column Lower Bounds and Scalar Column Identities -/

/-- Block-column lower bound `Matrix.minSingularValue (B j 0) ≤ (blockMatrix B).minSingularValue`.
-/
theorem minSingularValue_le_blockMatrix_col {m d : ℕ}
    (B : Fin m → Fin 1 → Matrix (Fin d) (Fin d) ℂ) (j : Fin m) :
    Matrix.minSingularValue (B j 0) ≤ Matrix.minSingularValue (blockMatrix B) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Matrix.minSingularValue_of_isEmpty, Matrix.minSingularValue_of_isEmpty]
  · let _ : Nonempty (Fin 1 × Fin d) := ⟨(0, ⟨0, hd⟩)⟩
    obtain ⟨x, hx_norm, hx_min⟩ := exists_unit_norm_eq_minSingularValue (blockMatrix B)
    let v : EuclideanSpace ℂ (Fin d) := blockSlice x 0
    have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      have hsum := sum_norm_sq_blockSlice x; rwa [Fin.sum_univ_one, hx_norm] at hsum
    have hle_sq :
        ‖Matrix.toEuclideanLin (B j 0) v‖ ^ 2 ≤ Matrix.minSingularValue (blockMatrix B) ^ 2 := by
      rw [← hx_min, norm_sq_toEuclideanLin_blockMatrix B x]
      have hterm : ‖Matrix.toEuclideanLin (B j 0) v‖ ^ 2 =
          ‖∑ k : Fin 1, Matrix.toEuclideanLin (B j k)
            (WithLp.toLp 2 fun s : Fin d ↦ x (k, s))‖ ^ 2 := by rw [Fin.sum_univ_one]; rfl
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun i : Fin m ↦ ‖∑ k : Fin 1, Matrix.toEuclideanLin (B i k)
          (WithLp.toLp 2 fun s : Fin d ↦ x (k, s))‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hlb : Matrix.minSingularValue (B j 0) ≤ ‖Matrix.toEuclideanLin (B j 0) v‖ := by
      simpa [hv_norm] using Matrix.minSingularValue_mul_norm_le (B j 0) v
    exact hlb.trans (le_of_sq_le_sq hle_sq (Matrix.minSingularValue_nonneg _))

/-- Maximum over blocks lower bound for an `m × 1` block column (`1 ≤ m`). -/
theorem sup_minSingularValue_le_blockMatrix_col {m d : ℕ} (hm : 1 ≤ m)
    (B : Fin m → Fin 1 → Matrix (Fin d) (Fin d) ℂ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun j ↦ Matrix.minSingularValue (B j 0)) ≤ Matrix.minSingularValue (blockMatrix B) :=
  Finset.sup'_le _ _ fun j _ ↦ minSingularValue_le_blockMatrix_col B j

/-- For a scalar block column `p : Fin m → ℂ` (`1 × 1` blocks), `Matrix.minSingularValue` equals
`√(∑ j, ‖p j‖ ^ 2)`. -/
theorem minSingularValue_scalar_blockMatrix_col {m : ℕ} (p : Fin m → ℂ) :
    Matrix.minSingularValue
        (blockMatrix (fun j (_ : Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ p j)) =
      Real.sqrt (∑ j : Fin m, ‖p j‖ ^ 2) := by
  set M := blockMatrix (fun j (_ : Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ p j)
  let e₀ : EuclideanSpace ℂ (Fin 1 × Fin 1) := PiLp.single 2 (0, 0) (1 : ℂ)
  have hsv := (Matrix.toEuclideanLin M).singularValues_eq_single_of_finrank_eq_one
    (by simp [finrank_euclideanSpace]) (x := e₀) (by simp [e₀, PiLp.norm_single])
  have hval : Matrix.minSingularValue M = ‖Matrix.toEuclideanLin M e₀‖ := by
    simp [Matrix.minSingularValue_def, hsv]
  have hsq : ‖Matrix.toEuclideanLin M e₀‖ ^ 2 = ∑ j : Fin m, ‖p j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_one]; simp [M, e₀, Matrix.toLpLin_apply, Matrix.mulVec_single]
  rw [hval, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Two-sided `sup'` comparison for a `1 × 1`-block scalar column (`1 ≤ m`):
`max_j ‖p j‖ ≤ Matrix.minSingularValue (blockMatrix ...) ≤ √m * max_j ‖p j‖`. -/
theorem sup_norm_le_minSingularValue_scalar_blockMatrix_col_and_le_sqrt_mul_sup_norm
    {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℂ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ ‖p j‖) ≤
        Matrix.minSingularValue
          (blockMatrix (fun j (_ : Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ p j)) ∧
      Matrix.minSingularValue
          (blockMatrix (fun j (_ : Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ p j)) ≤
        Real.sqrt m *
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ ‖p j‖) := by
  set S : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ ‖p j‖)
  have hS_nonneg : 0 ≤ S := (norm_nonneg (p ⟨0, hm⟩)).trans
    (Finset.le_sup' (fun j : Fin m ↦ ‖p j‖) (Finset.mem_univ ⟨0, hm⟩))
  rw [minSingularValue_scalar_blockMatrix_col]
  refine ⟨Finset.sup'_le _ _ fun j _ ↦ ?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (p j))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i : Fin m ↦ ‖p i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  · have hsum : ∑ j : Fin m, ‖p j‖ ^ 2 ≤ (m : ℝ) * S ^ 2 := by
      calc ∑ j : Fin m, ‖p j‖ ^ 2
          ≤ ∑ _ : Fin m, S ^ 2 := Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (Finset.le_sup' (fun i : Fin m ↦ ‖p i‖) (Finset.mem_univ j)) 2
        _ = (m : ℝ) * S ^ 2 := by simp
    calc Real.sqrt (∑ j : Fin m, ‖p j‖ ^ 2)
        ≤ Real.sqrt ((m : ℝ) * S ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt m * S := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hS_nonneg]

end Papers.arxiv_2505_16958
