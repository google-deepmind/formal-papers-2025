module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517v3, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.NeumannDropping
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# GMRES Polynomials, Fixed-Sparsity Approximations, Newton Cyclic Richardson, and Truncation

Formalization under standard Lean axioms of the GMRES inverse polynomial methods from
Dargaville, Smedley-Stevenson, Smith, and Pain, "Solving advection equations with reduction
multigrids on GPUs" (`arXiv:2508.17517v3`):

1. **GMRES inverse polynomial and matrix-free Horner evaluation**: `gmresInversePoly`, degree
   bounds, minimal residual optimality over `Polynomial.degreeLT ℝ m`, exact inversion in at most
   `Fintype.card I` steps, exact zero-residual specialization on nonzero scaled identities, and
   dot-product-free Horner evaluation `hornerPolyMulVec` / `hornerPolyEvalCount` using `m - 1`
   matrix-vector products.
2. **Fixed-sparsity polynomial approximation**: `fixedSparsityPolyApprox`, support containment
   inside `A.supportPattern ∪ Matrix.diagSparsity I` (and inside `A.supportPattern` when every
   diagonal entry of `A` is nonzero), and exact coincidence with `Polynomial.aeval A q` on
   diagonal matrices with nonzero diagonal entries.
3. **Lumped matrix drop tolerance**: `lumpedMatrixDropBy` and `lumpedMatrixDrop`, exact row-sum
   conservation `(lumpedMatrixDrop A τ) *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)`, and support
   preservation.
4. **Newton-basis polynomial and harmonic Ritz cyclic Richardson**: `newtonResidualPoly` and
   `cyclicRichardsonApply`, establishing exact algebraic equivalence
   `b - A *ᵥ cyclicRichardsonApply A θ b x₀ = (Polynomial.aeval A (newtonResidualPoly θ)) *ᵥ
   (b - A *ᵥ x₀)`.
5. **Automatic truncation and nAIR Neumann comparison**: `AutoTruncatePasses` and `neumannPoly`,
   proving `1 - X * neumannPoly m = (1 - X) ^ m`, connection to `Matrix.neumannTruncated` and
   `Matrix.jacobiMatrix`, and unpreconditioned plus `D⁻¹`-preconditioned residual optimality of
   `gmresInversePoly` over `neumannPoly`.
6. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` and `Fin 3` witnesses covering exact
   GMRES inversion, strict superiority over Neumann polynomials, drop-and-lump row-sum
   conservation, fixed-sparsity dropping of power fill-in, and Newton cyclic Richardson.

## Main declarations

- `gmresInversePoly`, `gmresInversePoly_mem_degreeLT`, `gmresInversePoly_natDegree_lt`,
  `aeval_toEuclideanLin_gmresInversePoly`, `norm_sub_gmresInversePoly_le`,
  `aeval_mulVec_gmresInversePoly_eq_inv_of_card_le`,
  `sub_toEuclideanLin_gmresInversePoly_eq_zero_of_smul_one`, `hornerPolyMulVec`,
  `hornerPolyEvalCount`, `hornerPolyMulVec_ofFn_coeff_eq_aeval_mulVec`.
- `fixedSparsityPolyApprox`, `supportPattern_fixedSparsityPolyApprox_subset`,
  `supportPattern_fixedSparsityPolyApprox_subset_of_diag_ne_zero`,
  `fixedSparsityPolyApprox_eq_aeval_of_isDiag`.
- `lumpedMatrixDropBy`, `lumpedMatrixDrop`, `lumpedMatrixDrop_mulVec_one`,
  `supportPattern_lumpedMatrixDrop_subset`.
- `newtonResidualPoly`, `cyclicRichardsonApply`, `sub_mulVec_cyclicRichardsonApply`,
  `cyclicRichardsonApply_sub_eq_aeval`.
- `AutoTruncatePasses`, `autoTruncatePasses_gmresInversePoly`, `neumannPoly`,
  `one_sub_X_mul_neumannPoly`, `aeval_neumannPoly_eq_neumannTruncated`,
  `norm_sub_gmresInversePoly_le_neumannPoly`,
  `norm_sub_gmresInversePoly_diagPart_inv_mul_le_neumannPoly`,
  `norm_sub_gmresInversePoly_mul_diagPart_inv_le_neumannPoly`.
- `witness_fin_two_gmres_neumann_drop_sparsity`, `witness_fin_three_fixedSparsity_fillin_drop`,
  `witness_fin_two_newton_cyclicRichardson`.

## Source correspondence

- `paper.tex` (`arXiv:2508.17517v3`):
  - Section 2 (`sec:reduction`, line 278): `lumpedMatrixDropBy`, `lumpedMatrixDrop`,
    `lumpedMatrixDrop_mulVec_one`, `supportPattern_lumpedMatrixDrop_subset`.
  - Section 2.2 (`sec:airg`, equations `eq:gmres_poly` and `eq:fixed_sparsity`):
    `gmresInversePoly`, `norm_sub_gmresInversePoly_le`, `hornerPolyMulVec`,
    `fixedSparsityPolyApprox`, `supportPattern_fixedSparsityPolyApprox_subset`.
  - Section 2.3 (`sec:coarse grid`, line 329):
    `sub_toEuclideanLin_gmresInversePoly_eq_zero_of_smul_one`, `newtonResidualPoly`,
    `cyclicRichardsonApply`, `sub_mulVec_cyclicRichardsonApply`.
  - Section 2.4 (`sec:truncation`): `AutoTruncatePasses`, `autoTruncatePasses_gmresInversePoly`.
  - Section 3.3.1 (`sec:nair`): `neumannPoly`, `norm_sub_gmresInversePoly_le_neumannPoly`,
    `norm_sub_gmresInversePoly_diagPart_inv_mul_le_neumannPoly`,
    `norm_sub_gmresInversePoly_mul_diagPart_inv_le_neumannPoly`.
-/

public section

open Polynomial

open scoped Matrix

namespace Papers.arxiv_2508_17517

/-! ### 1. GMRES Inverse Polynomial and Matrix-Free Horner Evaluation -/

section GmresPoly

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inv_mulVec_cancel_of_isUnit {A : Matrix I I ℝ} (hA : IsUnit A) (v : I → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

private lemma mulVec_inv_cancel_of_isUnit {A : Matrix I I ℝ} (hA : IsUnit A) (v : I → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

private lemma aeval_one_sub_X_mul_toEuclideanLin (A : Matrix I I ℝ) (q : ℝ[X])
    (b : EuclideanSpace ℝ I) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (1 - X * q)) b =
      b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b) := by
  rw [map_sub, map_one, map_mul, aeval_X, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp]

/-- For every invertible matrix `A` and step `m`, there exists a polynomial `q` of degree `< m`
such that `q(A) b = A.gmresIterate b 0 m`. -/
theorem exists_degreeLT_aeval_eq_gmresIterate {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    ∃ q ∈ Polynomial.degreeLT ℝ m,
      (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b =
        A.gmresIterate b 0 m := by
  have hmem := Matrix.gmresIterate_sub_mem_krylovSubspace hA b 0 m
  simp only [map_zero, sub_zero] at hmem
  exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hmem

/-- The `m`-step GMRES inverse polynomial `q` of degree `< m` approximating `A⁻¹` on `b`
(returning `0` when `¬ IsUnit A`). -/
noncomputable def gmresInversePoly (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ[X] :=
  by
    classical
    exact if hA : IsUnit A then Classical.choose (exists_degreeLT_aeval_eq_gmresIterate hA b m)
      else 0

/-- Definitional expansion of `gmresInversePoly`. -/
theorem gmresInversePoly_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    gmresInversePoly A b m = by
      classical
      exact if hA : IsUnit A then Classical.choose (exists_degreeLT_aeval_eq_gmresIterate hA b m)
        else 0 := by rfl

/-- When `A` is not invertible, `gmresInversePoly` evaluates to the fallback polynomial `0`. -/
theorem gmresInversePoly_of_not_isUnit {A : Matrix I I ℝ} (hA : ¬ IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) : gmresInversePoly A b m = 0 := by
  classical
  rw [gmresInversePoly_def, dite_eq_right hA]

/-- For every `A`, `b`, and `m`, `gmresInversePoly A b m` belongs to `Polynomial.degreeLT ℝ m`. -/
theorem gmresInversePoly_mem_degreeLT (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    gmresInversePoly A b m ∈ Polynomial.degreeLT ℝ m := by
  classical
  rw [gmresInversePoly_def]
  by_cases hA : IsUnit A
  · rw [dite_eq_left hA]
    exact (Classical.choose_spec (exists_degreeLT_aeval_eq_gmresIterate hA b m)).1
  · rw [dite_eq_right hA]
    exact Submodule.zero_mem _

/-- For `0 < m`, `gmresInversePoly A b m` has `natDegree < m`. -/
theorem gmresInversePoly_natDegree_lt (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {m : ℕ} (hm : 0 < m) : (gmresInversePoly A b m).natDegree < m := by
  have hdeg := Polynomial.mem_degreeLT.mp (gmresInversePoly_mem_degreeLT A b m)
  rcases eq_or_ne (gmresInversePoly A b m) 0 with h0 | hne
  · simpa [h0] using hm
  · rw [Polynomial.degree_eq_natDegree hne] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

/-- At `m = 0`, `gmresInversePoly A b 0 = 0`. -/
@[simp, grind =] theorem gmresInversePoly_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    gmresInversePoly A b 0 = 0 := by
  have hdeg := Polynomial.mem_degreeLT.mp (gmresInversePoly_mem_degreeLT A b 0)
  rw [Nat.cast_zero] at hdeg
  by_contra hne
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact absurd hdeg (not_lt_of_ge (Nat.cast_nonneg _))

/-- When `IsUnit A`, evaluating `gmresInversePoly A b m` at `A.toEuclideanLin` on `b` reproduces
`A.gmresIterate b 0 m`. -/
theorem aeval_toEuclideanLin_gmresInversePoly {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (gmresInversePoly A b m)) b =
      A.gmresIterate b 0 m := by
  classical
  rw [gmresInversePoly_def, dite_eq_left hA]
  exact (Classical.choose_spec (exists_degreeLT_aeval_eq_gmresIterate hA b m)).2

/-- Matrix-vector form of `aeval_toEuclideanLin_gmresInversePoly`. -/
theorem aeval_mulVec_gmresInversePoly {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    (aeval A (gmresInversePoly A b m)) *ᵥ b.ofLp = (A.gmresIterate b 0 m).ofLp := by
  have h := congr_arg (WithLp.ofLp (p := 2)) (aeval_toEuclideanLin_gmresInversePoly hA b m)
  rwa [Matrix.aeval_toEuclideanLin_eq] at h

/-- The residual polynomial `1 - X * gmresInversePoly A b m` belongs to
`Polynomial.residualPolySet ℝ m`. -/
theorem one_sub_X_mul_gmresInversePoly_mem_residualPolySet (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    1 - X * gmresInversePoly A b m ∈ Polynomial.residualPolySet ℝ m :=
  Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr
    ⟨gmresInversePoly A b m, gmresInversePoly_mem_degreeLT A b m, rfl⟩

/-- **Krylov residual optimality of `gmresInversePoly`**: when `IsUnit A`, `gmresInversePoly A b m`
minimizes the residual `ℓ₂`-norm `‖b - A (q(A) b)‖` over all polynomials `q` of degree `< m`. -/
theorem norm_sub_gmresInversePoly_le {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ m) :
    ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly A b m)) b)‖ ≤
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b)‖ := by
  rw [aeval_toEuclideanLin_gmresInversePoly hA b m]
  have hp_mem : 1 - X * q ∈ Polynomial.residualPolySet ℝ m :=
    Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩
  have hleast := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA b 0 m).2
    ⟨1 - X * q, hp_mem, rfl⟩
  simp only [map_zero, sub_zero] at hleast
  rwa [aeval_one_sub_X_mul_toEuclideanLin] at hleast

/-- `IsLeast` characterization of `gmresInversePoly A b m` over `Polynomial.residualPolySet ℝ m`. -/
theorem isLeast_residualPolySet_gmresInversePoly {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    IsLeast ((fun p : ℝ[X] ↦
        ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) b‖) ''
          Polynomial.residualPolySet ℝ m)
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly A b m)) b)‖ := by
  rw [aeval_toEuclideanLin_gmresInversePoly hA b m]
  simpa only [map_zero, sub_zero] using
    Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA b 0 m

/-- **Finite termination**: when `IsUnit A` and `Fintype.card I ≤ m`,
`(aeval A (gmresInversePoly A b m)) *ᵥ b.ofLp = A⁻¹ *ᵥ b.ofLp`. -/
theorem aeval_mulVec_gmresInversePoly_eq_inv_of_card_le {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) {m : ℕ} (hm : Fintype.card I ≤ m) :
    (aeval A (gmresInversePoly A b m)) *ᵥ b.ofLp = A⁻¹ *ᵥ b.ofLp := by
  have hzero := Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 hm
  have hAx : A *ᵥ (A.gmresIterate b 0 m).ofLp = b.ofLp := by
    have h1 := congr_arg (WithLp.ofLp (p := 2)) (sub_eq_zero.mp hzero).symm
    exact h1
  rw [aeval_mulVec_gmresInversePoly hA b m]
  calc
    (A.gmresIterate b 0 m).ofLp = A⁻¹ *ᵥ (A *ᵥ (A.gmresIterate b 0 m).ofLp) :=
      (inv_mulVec_cancel_of_isUnit hA _).symm
    _ = A⁻¹ *ᵥ b.ofLp := by rw [hAx]

private lemma isUnit_smul_one {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix I I ℝ)) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • (1 : Matrix I I ℝ), by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]⟩

/-- **Scaled identity specialization**: for `A = c • 1` with `c ≠ 0` and `1 ≤ m`,
`gmresInversePoly A b m` annihilates the residual completely (`0`). -/
theorem sub_toEuclideanLin_gmresInversePoly_eq_zero_of_smul_one {c : ℝ} (hc : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (b : EuclideanSpace ℝ I) :
    b - (c • (1 : Matrix I I ℝ)).toEuclideanLin
        ((aeval ((c • (1 : Matrix I I ℝ)).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly (c • 1) b m)) b) = 0 := by
  have hA : IsUnit (c • (1 : Matrix I I ℝ)) := isUnit_smul_one hc
  have hC : C c⁻¹ ∈ Polynomial.degreeLT ℝ m := by
    refine Polynomial.mem_degreeLT.mpr ?_
    exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hm)
  have hres0 :
      b - (c • (1 : Matrix I I ℝ)).toEuclideanLin
        ((aeval ((c • (1 : Matrix I I ℝ)).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (C c⁻¹)) b) = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [← mul_assoc, inv_mul_cancel₀ hc]
  have hle := norm_sub_gmresInversePoly_le hA b m hC
  rw [hres0, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- For `A = c • 1` with `c ≠ 0` and `1 ≤ m`, `gmresInversePoly A b m` recovers `A⁻¹ *ᵥ b.ofLp`. -/
theorem aeval_mulVec_gmresInversePoly_eq_inv_of_smul_one {c : ℝ} (hc : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (b : EuclideanSpace ℝ I) :
    (aeval (c • (1 : Matrix I I ℝ)) (gmresInversePoly (c • 1) b m)) *ᵥ b.ofLp =
      (c • (1 : Matrix I I ℝ))⁻¹ *ᵥ b.ofLp := by
  have hA : IsUnit (c • (1 : Matrix I I ℝ)) := isUnit_smul_one hc
  have hzero := sub_toEuclideanLin_gmresInversePoly_eq_zero_of_smul_one hc hm b
  have hAx : (c • (1 : Matrix I I ℝ)) *ᵥ
      ((aeval (c • (1 : Matrix I I ℝ)) (gmresInversePoly (c • 1) b m)) *ᵥ b.ofLp) = b.ofLp := by
    have h1 := congr_arg (WithLp.ofLp (p := 2)) (sub_eq_zero.mp hzero).symm
    change (c • (1 : Matrix I I ℝ)) *ᵥ
      (((aeval ((c • (1 : Matrix I I ℝ)).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ I))) (gmresInversePoly (c • 1) b m)) b).ofLp = b.ofLp at h1
    rwa [Matrix.aeval_toEuclideanLin_eq] at h1
  calc
    (aeval (c • (1 : Matrix I I ℝ)) (gmresInversePoly (c • 1) b m)) *ᵥ b.ofLp
        = (c • (1 : Matrix I I ℝ))⁻¹ *ᵥ ((c • (1 : Matrix I I ℝ)) *ᵥ
            ((aeval (c • (1 : Matrix I I ℝ)) (gmresInversePoly (c • 1) b m)) *ᵥ b.ofLp)) :=
          (inv_mulVec_cancel_of_isUnit hA _).symm
    _ = (c • (1 : Matrix I I ℝ))⁻¹ *ᵥ b.ofLp := by rw [hAx]

end GmresPoly

section HornerEvaluation

variable {I : Type*} [Fintype I]

/-- Matrix-free Horner evaluation of a polynomial with coefficient list `coeffs = [c₀, …, c_{m-1}]`
acting on `v`, computing `c₀ • v + A *ᵥ (c₁ • v + …)` without forming matrix powers or dot
products. -/
def hornerPolyMulVec {R : Type*} [Semiring R] (A : Matrix I I R) (coeffs : List R)
    (v : I → R) : I → R :=
  coeffs.foldr (fun c acc ↦ c • v + A *ᵥ acc) 0

/-- Definitional expansion of `hornerPolyMulVec`. -/
theorem hornerPolyMulVec_def {R : Type*} [Semiring R] (A : Matrix I I R) (coeffs : List R)
    (v : I → R) :
    hornerPolyMulVec A coeffs v = coeffs.foldr (fun c acc ↦ c • v + A *ᵥ acc) 0 := by rfl

/-- Evaluating the empty coefficient list returns `0`. -/
@[simp, grind =] theorem hornerPolyMulVec_nil {R : Type*} [Semiring R] (A : Matrix I I R)
    (v : I → R) : hornerPolyMulVec A [] v = 0 := by rfl

/-- Horner recursion step on a cons list `c :: cs`. -/
@[simp, grind =] theorem hornerPolyMulVec_cons {R : Type*} [Semiring R] (A : Matrix I I R)
    (c : R) (cs : List R) (v : I → R) :
    hornerPolyMulVec A (c :: cs) v = c • v + A *ᵥ hornerPolyMulVec A cs v := by rfl

/-- A single-coefficient polynomial `[c]` evaluates to `c • v` with zero matrix-vector
products. -/
theorem hornerPolyMulVec_singleton {R : Type*} [Semiring R] (A : Matrix I I R)
    (c : R) (v : I → R) : hornerPolyMulVec A [c] v = c • v := by
  simp [Matrix.mulVec_zero]

/-- Explicit Horner evaluator that short-circuits on a singleton list `[c]` and counts the exact
number of sparse matrix-vector products (`A *ᵥ _`) executed (and zero dot products). -/
def hornerPolyEvalCount {R : Type*} [Semiring R] (A : Matrix I I R) (coeffs : List R)
    (v : I → R) : (I → R) × ℕ :=
  match coeffs with
  | [] => (0, 0)
  | [c] => (c • v, 0)
  | c :: c' :: cs =>
      let res := hornerPolyEvalCount A (c' :: cs) v
      (c • v + A *ᵥ res.1, res.2 + 1)

/-- The vector returned by `hornerPolyEvalCount` coincides identically with `hornerPolyMulVec`. -/
theorem hornerPolyEvalCount_fst_eq_hornerPolyMulVec {R : Type*} [Semiring R] (A : Matrix I I R)
    (coeffs : List R) (v : I → R) :
    (hornerPolyEvalCount A coeffs v).1 = hornerPolyMulVec A coeffs v := by
  match coeffs with
  | [] => rfl
  | [c] => simp [hornerPolyEvalCount]
  | c :: c' :: cs =>
      have ih := hornerPolyEvalCount_fst_eq_hornerPolyMulVec A (c' :: cs) v
      simpa [hornerPolyEvalCount, hornerPolyMulVec_cons] using congr_arg (c • v + A *ᵥ ·) ih

/-- Evaluating `coeffs` via `hornerPolyEvalCount` performs exactly `coeffs.length - 1` SpMVs. -/
theorem hornerPolyEvalCount_snd_eq_length_sub_one {R : Type*} [Semiring R] (A : Matrix I I R)
    (coeffs : List R) (v : I → R) :
    (hornerPolyEvalCount A coeffs v).2 = coeffs.length - 1 := by
  match coeffs with
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs =>
      have ih := hornerPolyEvalCount_snd_eq_length_sub_one A (c' :: cs) v
      simp [hornerPolyEvalCount, ih]

private lemma mem_degreeLT_zero_iff {R : Type*} [Semiring R] {q : R[X]} :
    q ∈ Polynomial.degreeLT R 0 ↔ q = 0 := by
  rw [Polynomial.mem_degreeLT, Nat.cast_zero, WithBot.lt_zero_iff_eq_bot, Polynomial.degree_eq_bot]

private lemma divX_mem_degreeLT_of_mem_degreeLT_succ {R : Type*} [Semiring R] {m : ℕ}
    {q : R[X]} (hq : q ∈ Polynomial.degreeLT R (m + 1)) :
    q.divX ∈ Polynomial.degreeLT R m := by
  rw [Polynomial.mem_degreeLT] at hq ⊢
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rcases eq_or_ne q.divX 0 with h0 | hd0
    · simp [h0]
    · have h1 : q.divX.degree < q.degree := Polynomial.degree_divX_lt hq0
      rw [Polynomial.degree_eq_natDegree hq0] at h1 hq
      rw [Polynomial.degree_eq_natDegree hd0] at h1 ⊢
      norm_cast at h1 hq ⊢
      omega

/-- **Exact equivalence between matrix-polynomial action and matrix-free Horner evaluation**: for
any `q ∈ Polynomial.degreeLT R m`, `(Polynomial.aeval A q) *ᵥ v` equals `hornerPolyMulVec A`
applied to the `m` coefficients `[q.coeff 0, …, q.coeff (m - 1)]`, requiring `m - 1` SpMVs and
zero dot products. -/
theorem hornerPolyMulVec_ofFn_coeff_eq_aeval_mulVec {R : Type*} [DecidableEq I] [CommSemiring R]
    (A : Matrix I I R) {m : ℕ} {q : R[X]} (hq : q ∈ Polynomial.degreeLT R m) (v : I → R) :
    (aeval A q) *ᵥ v = hornerPolyMulVec A (List.ofFn (fun i : Fin m ↦ q.coeff i)) v := by
  induction m generalizing q with
  | zero =>
      obtain rfl := mem_degreeLT_zero_iff.mp hq
      simp
  | succ m ih =>
      rw [List.ofFn_succ, Fin.val_zero, hornerPolyMulVec_cons]
      have hdiv := divX_mem_degreeLT_of_mem_degreeLT_succ hq
      have ih_div := ih hdiv
      have hlist : (List.ofFn fun i : Fin m ↦ q.coeff (Fin.succ i : ℕ)) =
          List.ofFn fun i : Fin m ↦ q.divX.coeff i := by
        congr 1; ext i; simp [Polynomial.coeff_divX]
      rw [hlist, ← ih_div]
      conv_lhs => rw [← Polynomial.X_mul_divX_add q]
      rw [add_comm, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Horner evaluation of `gmresInversePoly A b m` requires at most `m - 1` SpMVs and computes
`(A.gmresIterate b 0 m).ofLp` when `IsUnit A`. -/
theorem hornerPolyMulVec_gmresInversePoly [DecidableEq I] {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    hornerPolyMulVec A (List.ofFn (fun i : Fin m ↦ (gmresInversePoly A b m).coeff i)) b.ofLp =
      (A.gmresIterate b 0 m).ofLp := by
  rw [← hornerPolyMulVec_ofFn_coeff_eq_aeval_mulVec A (gmresInversePoly_mem_degreeLT A b m),
    aeval_mulVec_gmresInversePoly hA b m]

end HornerEvaluation

/-! ### 2. Fixed-Sparsity Polynomial Approximation (`eq:fixed_sparsity`) -/

section FixedSparsity

variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- Fixed-sparsity matrix polynomial approximation of `q(A)` of degree `< m`, retaining `1` and `A`
explicitly and projecting powers `A ^ k` (`2 ≤ k < m`) onto `Matrix.supportPattern A`. -/
noncomputable def fixedSparsityPolyApprox [Semiring R] (A : Matrix I I R) (q : R[X]) (m : ℕ) :
    Matrix I I R := by
  classical
  exact if m = 0 then 0 else
    q.coeff 0 • (1 : Matrix I I R) + (if 1 < m then q.coeff 1 • A else 0) +
      ∑ k ∈ Finset.Ico 2 m,
        q.coeff k • Matrix.sparsityProj (Matrix.supportPattern A) (A ^ k)

/-- Definitional expansion of `fixedSparsityPolyApprox`. -/
theorem fixedSparsityPolyApprox_def [Semiring R] (A : Matrix I I R) (q : R[X]) (m : ℕ) :
    fixedSparsityPolyApprox A q m = by
      classical
      exact if m = 0 then 0 else
        q.coeff 0 • (1 : Matrix I I R) + (if 1 < m then q.coeff 1 • A else 0) +
          ∑ k ∈ Finset.Ico 2 m,
            q.coeff k • Matrix.sparsityProj (Matrix.supportPattern A) (A ^ k) := by rfl

@[simp, grind =] theorem fixedSparsityPolyApprox_zero [Semiring R] (A : Matrix I I R)
    (q : R[X]) : fixedSparsityPolyApprox A q 0 = 0 := by
  rw [fixedSparsityPolyApprox_def]; simp

@[simp, grind =] theorem fixedSparsityPolyApprox_one [Semiring R] (A : Matrix I I R)
    (q : R[X]) : fixedSparsityPolyApprox A q 1 = q.coeff 0 • (1 : Matrix I I R) := by
  rw [fixedSparsityPolyApprox_def]; simp

/-- Two-term expansion `q.coeff 0 • 1 + q.coeff 1 • A` for `m = 2`. -/
theorem fixedSparsityPolyApprox_two [Semiring R] (A : Matrix I I R) (q : R[X]) :
    fixedSparsityPolyApprox A q 2 = q.coeff 0 • (1 : Matrix I I R) + q.coeff 1 • A := by
  rw [fixedSparsityPolyApprox_def]; simp

/-- Every `fixedSparsityPolyApprox A q m` belongs to
`Matrix.sparsitySubmodule R (A.supportPattern ∪ Matrix.diagSparsity I)`. -/
theorem fixedSparsityPolyApprox_mem_sparsitySubmodule [Semiring R] (A : Matrix I I R) (q : R[X])
    (m : ℕ) :
    fixedSparsityPolyApprox A q m ∈
      Matrix.sparsitySubmodule R (Matrix.supportPattern A ∪ Matrix.diagSparsity I) := by
  classical
  rw [fixedSparsityPolyApprox_def]
  by_cases hm : m = 0
  · rw [ite_eq_left hm]
    exact Submodule.zero_mem _
  · rw [ite_eq_right hm]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _
        (Matrix.one_mem_sparsitySubmodule_of_diagSparsity_subset Set.subset_union_right)
    · by_cases hm1 : 1 < m
      · rw [ite_eq_left hm1]
        exact Submodule.smul_mem _ _ (Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mpr
          Set.subset_union_left)
      · rw [ite_eq_right hm1]
        exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      exact Matrix.sparsitySubmodule_mono R Set.subset_union_left
        (Matrix.sparsityProj_mem_sparsitySubmodule (Matrix.supportPattern A) (A ^ k))

/-- **Support containment**: `(fixedSparsityPolyApprox A q m).supportPattern` is contained in
`A.supportPattern ∪ Matrix.diagSparsity I`. -/
theorem supportPattern_fixedSparsityPolyApprox_subset [Semiring R] (A : Matrix I I R) (q : R[X])
    (m : ℕ) :
    Matrix.supportPattern (fixedSparsityPolyApprox A q m) ⊆
      Matrix.supportPattern A ∪ Matrix.diagSparsity I :=
  Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mp
    (fixedSparsityPolyApprox_mem_sparsitySubmodule A q m)

/-- When every diagonal entry of `A` is nonzero, `fixedSparsityPolyApprox A q m` has support
contained in `A.supportPattern`. -/
theorem supportPattern_fixedSparsityPolyApprox_subset_of_diag_ne_zero [Semiring R]
    {A : Matrix I I R} (hdiag : ∀ i : I, A i i ≠ 0) (q : R[X]) (m : ℕ) :
    Matrix.supportPattern (fixedSparsityPolyApprox A q m) ⊆ Matrix.supportPattern A := by
  have hsub : Matrix.supportPattern A ∪ Matrix.diagSparsity I ⊆ Matrix.supportPattern A := by
    refine Set.union_subset Set.Subset.rfl ?_
    rintro ⟨i, j⟩ hij
    change i = j at hij
    subst hij
    exact hdiag i
  exact (supportPattern_fixedSparsityPolyApprox_subset A q m).trans hsub

private lemma eq_sum_range_C_mul_X_pow_of_mem_degreeLT [Semiring R] {m : ℕ} {q : R[X]}
    (hq : q ∈ Polynomial.degreeLT R m) :
    q = ∑ k ∈ Finset.range m, C (q.coeff k) * X ^ k := by
  ext k
  have hcoeff : (∑ b ∈ Finset.range m, C (q.coeff b) * X ^ b).coeff k =
      ∑ b ∈ Finset.range m, (C (q.coeff b) * X ^ b).coeff k := by
    change (Polynomial.lcoeff R k) (∑ b ∈ Finset.range m, C (q.coeff b) * X ^ b) = _
    exact map_sum (Polynomial.lcoeff R k) _ _
  rw [hcoeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [Finset.sum_eq_zero]
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hq).trans_le (WithBot.coe_le_coe.mpr (not_lt.mp hk)))
    · intro b hb
      have hbm : b < m := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]

/-- If `q ∈ Polynomial.degreeLT R m` and every power `A ^ k` (`2 ≤ k < m`) already has support in
`A.supportPattern` (along with the diagonal when `1 ≤ m`), then `fixedSparsityPolyApprox A q m`
coincides with `Polynomial.aeval A q`. -/
theorem fixedSparsityPolyApprox_eq_aeval_of_forall_pow_support_subset [CommSemiring R]
    {A : Matrix I I R} {q : R[X]} {m : ℕ} (hq : q ∈ Polynomial.degreeLT R m)
    (hpow : ∀ k ∈ Finset.Ico 2 m, Matrix.supportPattern (A ^ k) ⊆ Matrix.supportPattern A) :
    fixedSparsityPolyApprox A q m = aeval A q := by
  classical
  have hsum : aeval A q = ∑ k ∈ Finset.range m, q.coeff k • A ^ k := by
    conv_lhs => rw [eq_sum_range_C_mul_X_pow_of_mem_degreeLT hq]
    simp [map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, one_mul]
  rw [hsum, fixedSparsityPolyApprox_def]
  rcases m with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hproj : ∀ k ∈ Finset.Ico 2 (m + 1),
        q.coeff k • Matrix.sparsityProj (Matrix.supportPattern A) (A ^ k) =
          q.coeff k • A ^ k := by
      intro k hk
      rw [Matrix.sparsityProj_eq_self_iff.mpr
        (Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mpr (hpow k hk))]
    rw [Finset.sum_congr rfl hproj]
    rcases m with _ | m
    · simp
    · rw [ite_eq_left (by omega : 1 < m + 1 + 1)]
      have hsplit : Finset.range (m + 2) = {0, 1} ∪ Finset.Ico 2 (m + 2) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (by simp [Finset.disjoint_left]),
        Finset.sum_pair (by omega)]
      simp [pow_zero, pow_one]

/-- **Exact coincidence on diagonal matrices**: if `A.IsDiag` and `∀ i, A i i ≠ 0`, then
`fixedSparsityPolyApprox A q m = Polynomial.aeval A q` for every `q ∈ Polynomial.degreeLT R m`. -/
theorem fixedSparsityPolyApprox_eq_aeval_of_isDiag [CommSemiring R] {A : Matrix I I R}
    (hdiagA : A.IsDiag) (hdiag : ∀ i : I, A i i ≠ 0) {q : R[X]} {m : ℕ}
    (hq : q ∈ Polynomial.degreeLT R m) :
    fixedSparsityPolyApprox A q m = aeval A q := by
  refine fixedSparsityPolyApprox_eq_aeval_of_forall_pow_support_subset hq fun k _ ↦ ?_
  have hAdiag : A = Matrix.diagonal A.diag := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hdiagA hij]
  have hpow_diag : (A ^ k).IsDiag := by
    rw [hAdiag, Matrix.diagonal_pow]
    exact Matrix.isDiag_diagonal _
  rintro ⟨i, j⟩ hij
  by_cases heq : i = j
  · subst heq; exact hdiag i
  · exact absurd (hpow_diag heq) hij

end FixedSparsity

/-! ### 3. Lumped Matrix Drop Tolerance -/

section LumpedMatrixDrop

variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- Drops off-diagonal entries `(i, j)` (`i ≠ j`) with `keepOffDiag i j = false` and adds the sum
of dropped entries in row `i` onto the diagonal entry `(i, i)`. -/
def lumpedMatrixDropBy [AddCommMonoid R] (A : Matrix I I R) (keepOffDiag : I → I → Bool) :
    Matrix I I R :=
  Matrix.of fun i j ↦
    if i = j then
      A i i + ∑ k ∈ Finset.univ.erase i, if keepOffDiag i k then 0 else A i k
    else
      if keepOffDiag i j then A i j else 0

/-- Definitional expansion of `lumpedMatrixDropBy`. -/
theorem lumpedMatrixDropBy_def [AddCommMonoid R] (A : Matrix I I R)
    (keepOffDiag : I → I → Bool) :
    lumpedMatrixDropBy A keepOffDiag = Matrix.of fun i j ↦
      if i = j then
        A i i + ∑ k ∈ Finset.univ.erase i, if keepOffDiag i k then 0 else A i k
      else
        if keepOffDiag i j then A i j else 0 := by rfl

@[simp, grind =] theorem lumpedMatrixDropBy_apply_eq [AddCommMonoid R] (A : Matrix I I R)
    (keepOffDiag : I → I → Bool) (i : I) :
    lumpedMatrixDropBy A keepOffDiag i i =
      A i i + ∑ k ∈ Finset.univ.erase i, if keepOffDiag i k then 0 else A i k := by
  simp [lumpedMatrixDropBy_def]

@[simp, grind =] theorem lumpedMatrixDropBy_apply_ne [AddCommMonoid R] (A : Matrix I I R)
    (keepOffDiag : I → I → Bool) {i j : I} (hij : i ≠ j) :
    lumpedMatrixDropBy A keepOffDiag i j = if keepOffDiag i j then A i j else 0 := by
  simp [lumpedMatrixDropBy_def, hij]

/-- Keeping every entry leaves `A` unchanged. -/
@[simp, grind =] theorem lumpedMatrixDropBy_true [AddCommMonoid R] (A : Matrix I I R) :
    lumpedMatrixDropBy A (fun _ _ ↦ true) = A := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- `lumpedMatrixDropBy` preserves the action on every constant vector `fun _ ↦ c`. -/
theorem lumpedMatrixDropBy_mulVec_const [Semiring R] (A : Matrix I I R)
    (keepOffDiag : I → I → Bool) (c : R) :
    (lumpedMatrixDropBy A keepOffDiag) *ᵥ (fun _ ↦ c) = A *ᵥ (fun _ ↦ c) := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lumpedMatrixDropBy A keepOffDiag i j * c)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * c) (Finset.mem_univ i)]
  rw [lumpedMatrixDropBy_apply_eq, add_mul, Finset.sum_mul, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [lumpedMatrixDropBy_apply_ne A keepOffDiag hij]
  cases keepOffDiag i j <;> simp

/-- `lumpedMatrixDropBy` preserves every row sum `(A *ᵥ (fun _ ↦ 1))`. -/
theorem lumpedMatrixDropBy_mulVec_one [Semiring R] (A : Matrix I I R)
    (keepOffDiag : I → I → Bool) :
    (lumpedMatrixDropBy A keepOffDiag) *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1) :=
  lumpedMatrixDropBy_mulVec_const A keepOffDiag 1

/-- Support of `lumpedMatrixDropBy A keepOffDiag` lies in
`A.supportPattern ∪ Matrix.diagSparsity I`. -/
theorem supportPattern_lumpedMatrixDropBy_subset [AddCommMonoid R] (A : Matrix I I R)
    (keepOffDiag : I → I → Bool) :
    Matrix.supportPattern (lumpedMatrixDropBy A keepOffDiag) ⊆
      Matrix.supportPattern A ∪ Matrix.diagSparsity I := by
  rintro ⟨i, j⟩ hij
  by_cases heq : i = j
  · exact Or.inr heq
  · refine Or.inl ?_
    rw [Matrix.mem_supportPattern_iff, lumpedMatrixDropBy_apply_ne A keepOffDiag heq] at hij
    cases h : keepOffDiag i j
    · rw [h, ite_eq_right Bool.false_ne_true] at hij
      exact absurd rfl hij
    · rw [h, ite_eq_left rfl] at hij
      exact hij

/-- Drops off-diagonal entries `(i, j)` (`i ≠ j`) satisfying `‖A i j‖ < τ * ‖A i i‖` and lumps the
dropped sum onto the diagonal entry `(i, i)`. -/
noncomputable def lumpedMatrixDrop (A : Matrix I I ℝ) (τ : ℝ) : Matrix I I ℝ := by
  classical
  exact lumpedMatrixDropBy A (fun i j ↦ decide (τ * ‖A i i‖ ≤ ‖A i j‖))

/-- Definitional expansion of `lumpedMatrixDrop`. -/
theorem lumpedMatrixDrop_def (A : Matrix I I ℝ) (τ : ℝ) :
    lumpedMatrixDrop A τ = by
      classical
      exact lumpedMatrixDropBy A (fun i j ↦ decide (τ * ‖A i i‖ ≤ ‖A i j‖)) := by rfl

@[simp, grind =] theorem lumpedMatrixDrop_apply_eq (A : Matrix I I ℝ) (τ : ℝ) (i : I) :
    lumpedMatrixDrop A τ i i =
      A i i + ∑ k ∈ Finset.univ.erase i, if ‖A i k‖ < τ * ‖A i i‖ then A i k else 0 := by
  classical
  rw [lumpedMatrixDrop_def, lumpedMatrixDropBy_apply_eq]
  refine congr_arg (A i i + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hk : τ * ‖A i i‖ ≤ ‖A i k‖
  · rw [decide_eq_true hk, ite_eq_left rfl, ite_eq_right (not_lt.mpr hk)]
  · have hlt : ‖A i k‖ < τ * ‖A i i‖ := lt_of_not_ge hk
    rw [decide_eq_false hk, ite_eq_right Bool.false_ne_true, ite_eq_left hlt]

@[simp, grind =] theorem lumpedMatrixDrop_apply_ne (A : Matrix I I ℝ) (τ : ℝ) {i j : I}
    (hij : i ≠ j) :
    lumpedMatrixDrop A τ i j = if ‖A i j‖ < τ * ‖A i i‖ then 0 else A i j := by
  classical
  rw [lumpedMatrixDrop_def, lumpedMatrixDropBy_apply_ne _ _ hij]
  by_cases h : τ * ‖A i i‖ ≤ ‖A i j‖
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_right (not_lt.mpr h)]
  · have hlt : ‖A i j‖ < τ * ‖A i i‖ := lt_of_not_ge h
    rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_left hlt]

/-- Any nonpositive drop tolerance `τ ≤ 0` leaves `A` unchanged. -/
theorem lumpedMatrixDrop_of_nonpos (A : Matrix I I ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    lumpedMatrixDrop A τ = A := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [lumpedMatrixDrop_apply_eq, Finset.sum_eq_zero, add_zero]
    intro k _
    have hge : τ * ‖A i i‖ ≤ ‖A i k‖ :=
      (mul_nonpos_of_nonpos_of_nonneg hτ (norm_nonneg _)).trans (norm_nonneg _)
    rw [ite_eq_right (not_lt.mpr hge)]
  · rw [lumpedMatrixDrop_apply_ne A τ hij]
    have hge : τ * ‖A i i‖ ≤ ‖A i j‖ :=
      (mul_nonpos_of_nonpos_of_nonneg hτ (norm_nonneg _)).trans (norm_nonneg _)
    rw [ite_eq_right (not_lt.mpr hge)]

/-- **Exact row-sum preservation**: `(lumpedMatrixDrop A τ) *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)`. -/
theorem lumpedMatrixDrop_mulVec_one (A : Matrix I I ℝ) (τ : ℝ) :
    (lumpedMatrixDrop A τ) *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1) := by
  classical
  exact lumpedMatrixDropBy_mulVec_one A _

/-- `lumpedMatrixDrop` preserves action on every constant vector `fun _ ↦ c`. -/
theorem lumpedMatrixDrop_mulVec_const (A : Matrix I I ℝ) (τ c : ℝ) :
    (lumpedMatrixDrop A τ) *ᵥ (fun _ ↦ c) = A *ᵥ (fun _ ↦ c) := by
  classical
  exact lumpedMatrixDropBy_mulVec_const A _ c

/-- **Support containment**: `(lumpedMatrixDrop A τ).supportPattern ⊆ A.supportPattern ∪
Matrix.diagSparsity I`. -/
theorem supportPattern_lumpedMatrixDrop_subset (A : Matrix I I ℝ) (τ : ℝ) :
    Matrix.supportPattern (lumpedMatrixDrop A τ) ⊆
      Matrix.supportPattern A ∪ Matrix.diagSparsity I := by
  classical
  exact supportPattern_lumpedMatrixDropBy_subset A _

/-- Off-diagonal entries strictly below the relative drop tolerance `τ * ‖A i i‖` are zeroed. -/
theorem lumpedMatrixDrop_eq_zero_of_lt (A : Matrix I I ℝ) (τ : ℝ) {i j : I} (hij : i ≠ j)
    (hlt : ‖A i j‖ < τ * ‖A i i‖) : lumpedMatrixDrop A τ i j = 0 := by
  rw [lumpedMatrixDrop_apply_ne A τ hij, ite_eq_left hlt]

end LumpedMatrixDrop

/-! ### 4. Newton-Basis Residual Polynomial and Harmonic Ritz Cyclic Richardson -/

section NewtonCyclicRichardson

/-- Newton-basis residual polynomial $\prod_{r \in \theta} (1 - r^{-1} X)$ determined by the
harmonic Ritz roots `θ : List ℝ`. -/
noncomputable def newtonResidualPoly (θ : List ℝ) : ℝ[X] :=
  (θ.map fun r ↦ 1 - C r⁻¹ * X).prod

/-- Definitional expansion of `newtonResidualPoly`. -/
theorem newtonResidualPoly_def (θ : List ℝ) :
    newtonResidualPoly θ = (θ.map fun r ↦ 1 - C r⁻¹ * X).prod := by rfl

@[simp, grind =] theorem newtonResidualPoly_nil : newtonResidualPoly [] = 1 := by rfl

@[simp, grind =] theorem newtonResidualPoly_cons (r : ℝ) (θ : List ℝ) :
    newtonResidualPoly (r :: θ) = (1 - C r⁻¹ * X) * newtonResidualPoly θ := by rfl

/-- Evaluating `newtonResidualPoly θ` at `0` always yields `1`. -/
@[simp, grind =] theorem newtonResidualPoly_eval_zero (θ : List ℝ) :
    (newtonResidualPoly θ).eval 0 = 1 := by
  induction θ with
  | nil => simp
  | cons r θ ih => simp [ih]

/-- `newtonResidualPoly θ` has degree at most `θ.length`. -/
theorem newtonResidualPoly_natDegree_le (θ : List ℝ) :
    (newtonResidualPoly θ).natDegree ≤ θ.length := by
  induction θ with
  | nil => simp
  | cons r θ ih =>
      rw [newtonResidualPoly_cons, List.length_cons, Nat.add_comm]
      refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ ih)
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

/-- `newtonResidualPoly θ` belongs to `Polynomial.residualPolySet ℝ θ.length`. -/
theorem newtonResidualPoly_mem_residualPolySet (θ : List ℝ) :
    newtonResidualPoly θ ∈ Polynomial.residualPolySet ℝ θ.length :=
  Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr
        (Polynomial.degree_le_of_natDegree_le (newtonResidualPoly_natDegree_le θ)),
      newtonResidualPoly_eval_zero θ⟩

/-- Every nonzero harmonic Ritz value `r ∈ θ` is a root of `newtonResidualPoly θ`. -/
theorem isRoot_newtonResidualPoly_of_mem {θ : List ℝ} {r : ℝ} (hr : r ∈ θ) (hr0 : r ≠ 0) :
    (newtonResidualPoly θ).IsRoot r := by
  induction θ with
  | nil => simp at hr
  | cons s θ ih =>
      rw [List.mem_cons] at hr
      rw [newtonResidualPoly_cons, Polynomial.IsRoot.def, Polynomial.eval_mul]
      rcases hr with rfl | hrθ
      · simp [inv_mul_cancel₀ hr0]
      · rw [show (newtonResidualPoly θ).eval r = 0 from ih hrθ, mul_zero]

/-- When every harmonic Ritz value in `θ` is nonzero, the roots of `newtonResidualPoly θ` are
precisely the elements of `θ`. -/
theorem newtonResidualPoly_eval_eq_zero_iff {θ : List ℝ} (hθ : ∀ r ∈ θ, r ≠ 0) (x : ℝ) :
    (newtonResidualPoly θ).eval x = 0 ↔ x ∈ θ := by
  induction θ with
  | nil => simp
  | cons r θ ih =>
      have hr0 : r ≠ 0 := hθ r List.mem_cons_self
      have hθ' : ∀ s ∈ θ, s ≠ 0 := fun s hs ↦ hθ s (List.mem_cons_of_mem r hs)
      rw [newtonResidualPoly_cons, Polynomial.eval_mul, mul_eq_zero, List.mem_cons, ih hθ']
      constructor
      · rintro (h1 | h2)
        · left
          simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at h1
          calc
            x = r * (r⁻¹ * x) := by rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
            _ = r := by rw [← h1, mul_one]
        · exact Or.inr h2
      · rintro (rfl | h2)
        · left; simp [inv_mul_cancel₀ hr0]
        · exact Or.inr h2

variable {I : Type*} [Fintype I]

/-- Matrix-free cyclic Richardson sweep applying `Matrix.richardsonStep A r⁻¹ b` sequentially over
the list of harmonic Ritz values `θ : List ℝ`. -/
noncomputable def cyclicRichardsonApply (A : Matrix I I ℝ) (θ : List ℝ) (b x₀ : I → ℝ) :
    I → ℝ :=
  θ.foldl (fun x r ↦ A.richardsonStep r⁻¹ b x) x₀

/-- Definitional expansion of `cyclicRichardsonApply`. -/
theorem cyclicRichardsonApply_def (A : Matrix I I ℝ) (θ : List ℝ) (b x₀ : I → ℝ) :
    cyclicRichardsonApply A θ b x₀ = θ.foldl (fun x r ↦ A.richardsonStep r⁻¹ b x) x₀ := by rfl

@[simp, grind =] theorem cyclicRichardsonApply_nil (A : Matrix I I ℝ) (b x₀ : I → ℝ) :
    cyclicRichardsonApply A [] b x₀ = x₀ := by rfl

@[simp, grind =] theorem cyclicRichardsonApply_cons (A : Matrix I I ℝ) (r : ℝ) (θ : List ℝ)
    (b x₀ : I → ℝ) :
    cyclicRichardsonApply A (r :: θ) b x₀ =
      cyclicRichardsonApply A θ b (A.richardsonStep r⁻¹ b x₀) := by rfl

private lemma sub_mulVec_richardsonStep [DecidableEq I] (A : Matrix I I ℝ) (r : ℝ) (b x : I → ℝ) :
    b - A *ᵥ A.richardsonStep r⁻¹ b x =
      (aeval A (1 - C r⁻¹ * X)) *ᵥ (b - A *ᵥ x) := by
  rw [Matrix.richardsonStep_def, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  abel

/-- **Exact algebraic equivalence between matrix-free cyclic Richardson and the Newton-basis
residual polynomial**: `b - A *ᵥ cyclicRichardsonApply A θ b x₀ = (aeval A (newtonResidualPoly θ))
*ᵥ (b - A *ᵥ x₀)`. -/
theorem sub_mulVec_cyclicRichardsonApply [DecidableEq I] (A : Matrix I I ℝ) (θ : List ℝ)
    (b x₀ : I → ℝ) :
    b - A *ᵥ cyclicRichardsonApply A θ b x₀ =
      (aeval A (newtonResidualPoly θ)) *ᵥ (b - A *ᵥ x₀) := by
  induction θ generalizing x₀ with
  | nil => simp
  | cons r θ ih =>
      rw [cyclicRichardsonApply_cons, ih (A.richardsonStep r⁻¹ b x₀),
        sub_mulVec_richardsonStep A r b x₀, Matrix.mulVec_mulVec, ← map_mul, mul_comm,
        ← newtonResidualPoly_cons]

/-- For `newtonResidualPoly θ = 1 - X * q`, the cyclic Richardson update equals
`x₀ + (aeval A q) *ᵥ (b - A *ᵥ x₀)`. -/
theorem cyclicRichardsonApply_sub_eq_aeval [DecidableEq I] (A : Matrix I I ℝ) (θ : List ℝ)
    (b x₀ : I → ℝ) {q : ℝ[X]} (hq : 1 - X * q = newtonResidualPoly θ) :
    cyclicRichardsonApply A θ b x₀ - x₀ = (aeval A q) *ᵥ (b - A *ᵥ x₀) := by
  induction θ generalizing x₀ q with
  | nil =>
      rw [newtonResidualPoly_nil, sub_eq_iff_eq_add] at hq
      have hXq : X * q = 0 := by
        have h1 := congr_arg (fun p : ℝ[X] ↦ 1 - p) hq
        simp only [sub_self] at h1
        simpa [sub_eq_iff_eq_add] using h1.symm
      have hq0 : q = 0 := (mul_eq_zero.mp hXq).resolve_left Polynomial.X_ne_zero
      simp [hq0]
  | cons r θ ih =>
      have hq_sub : 1 - X * q = (1 - C r⁻¹ * X) * newtonResidualPoly θ := by
        simpa [newtonResidualPoly_cons] using hq
      obtain ⟨q_θ, -, hq_θ⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp
        (newtonResidualPoly_mem_residualPolySet θ)
      have hprod : 1 - X * q = 1 - X * (C r⁻¹ + q_θ * (1 - C r⁻¹ * X)) := by
        rw [hq_sub, hq_θ]
        ring
      have hXeq : X * q = X * (C r⁻¹ + q_θ * (1 - C r⁻¹ * X)) := by
        have h1 := congr_arg (fun p : ℝ[X] ↦ 1 - p) hprod
        simpa using h1
      have hq_eq : q = C r⁻¹ + q_θ * (1 - C r⁻¹ * X) :=
        mul_left_cancel₀ Polynomial.X_ne_zero hXeq
      rw [cyclicRichardsonApply_cons, hq_eq, map_add, map_mul, aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      have ih_step := ih (A.richardsonStep r⁻¹ b x₀) hq_θ.symm
      rw [sub_mulVec_richardsonStep A r b x₀, Matrix.mulVec_mulVec] at ih_step
      have hx1 : A.richardsonStep r⁻¹ b x₀ - x₀ = r⁻¹ • (b - A *ᵥ x₀) := by
        rw [Matrix.richardsonStep_def, add_sub_cancel_left]
      calc
        cyclicRichardsonApply A θ b (A.richardsonStep r⁻¹ b x₀) - x₀
            = (A.richardsonStep r⁻¹ b x₀ - x₀) +
                (cyclicRichardsonApply A θ b (A.richardsonStep r⁻¹ b x₀) -
                  A.richardsonStep r⁻¹ b x₀) := by abel
        _ = r⁻¹ • (b - A *ᵥ x₀) +
              (aeval A q_θ * aeval A (1 - C r⁻¹ * X)) *ᵥ (b - A *ᵥ x₀) := by
            rw [hx1, ih_step]

/-- When `newtonResidualPoly θ` equals the GMRES residual polynomial
`1 - X * gmresInversePoly A b m`, `cyclicRichardsonApply A θ b 0` reproduces the `m`-th GMRES
iterate. -/
theorem cyclicRichardsonApply_zero_eq_gmresIterate [DecidableEq I] {A : Matrix I I ℝ}
    (hA : IsUnit A) (θ : List ℝ) (b : EuclideanSpace ℝ I) (m : ℕ)
    (hθ : 1 - X * gmresInversePoly A b m = newtonResidualPoly θ) :
    cyclicRichardsonApply A θ b 0 = (A.gmresIterate b 0 m).ofLp := by
  have h := cyclicRichardsonApply_sub_eq_aeval A θ b 0 hθ
  simpa [Matrix.mulVec_zero, sub_zero, aeval_mulVec_gmresInversePoly hA b m] using h

end NewtonCyclicRichardson

/-! ### 5. Automatic Truncation and nAIR Neumann Optimality Comparison -/

section TruncationAndNeumann

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Automatic hierarchy truncation criterion: polynomial `q` solves `A x = b` to relative residual
tolerance `α_trunc` when `‖b - A (q(A) b)‖ ≤ α_trunc * ‖b‖`. -/
def AutoTruncatePasses (A : Matrix I I ℝ) (q : ℝ[X]) (b : EuclideanSpace ℝ I)
    (α_trunc : ℝ) : Prop :=
  ‖b - A.toEuclideanLin ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b)‖ ≤
    α_trunc * ‖b‖

/-- Definitional expansion of `AutoTruncatePasses`. -/
theorem autoTruncatePasses_def (A : Matrix I I ℝ) (q : ℝ[X]) (b : EuclideanSpace ℝ I)
    (α_trunc : ℝ) :
    AutoTruncatePasses A q b α_trunc ↔
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b)‖ ≤
        α_trunc * ‖b‖ := Iff.rfl

/-- Simplification characterization of `AutoTruncatePasses`. -/
@[simp, grind =] theorem autoTruncatePasses_iff {A : Matrix I I ℝ} {q : ℝ[X]}
    {b : EuclideanSpace ℝ I} {α_trunc : ℝ} :
    AutoTruncatePasses A q b α_trunc ↔
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b)‖ ≤
        α_trunc * ‖b‖ := Iff.rfl

/-- Monotonicity of `AutoTruncatePasses` in the relative tolerance `α_trunc`. -/
theorem AutoTruncatePasses.mono {A : Matrix I I ℝ} {q : ℝ[X]} {b : EuclideanSpace ℝ I}
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hpass : AutoTruncatePasses A q b α₁) :
    AutoTruncatePasses A q b α₂ :=
  hpass.trans (mul_le_mul_of_nonneg_right hα (norm_nonneg b))

/-- At relative tolerance `α_trunc = 0`, `AutoTruncatePasses` forces exact residual annihilation
(both for `b = 0` and for `b ≠ 0`). -/
theorem AutoTruncatePasses.eq_zero_of_zero_tol {A : Matrix I I ℝ} {q : ℝ[X]}
    {b : EuclideanSpace ℝ I} (hpass : AutoTruncatePasses A q b 0) :
    b - A.toEuclideanLin ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b) =
      0 := by
  rw [autoTruncatePasses_def, zero_mul] at hpass
  exact norm_eq_zero.mp (le_antisymm hpass (norm_nonneg _))

/-- When `IsUnit A` and `AutoTruncatePasses A q b 0` holds, `(aeval A q) *ᵥ b.ofLp = A⁻¹ *ᵥ
b.ofLp`. -/
theorem AutoTruncatePasses.aeval_mulVec_eq_inv_of_zero_tol {A : Matrix I I ℝ} (hA : IsUnit A)
    {q : ℝ[X]} {b : EuclideanSpace ℝ I} (hpass : AutoTruncatePasses A q b 0) :
    (aeval A q) *ᵥ b.ofLp = A⁻¹ *ᵥ b.ofLp := by
  have hzero := hpass.eq_zero_of_zero_tol
  have hAx : A *ᵥ ((aeval A q) *ᵥ b.ofLp) = b.ofLp := by
    have h1 := congr_arg (WithLp.ofLp (p := 2)) (sub_eq_zero.mp hzero).symm
    simpa [Matrix.aeval_toEuclideanLin_eq] using h1
  calc
    (aeval A q) *ᵥ b.ofLp = A⁻¹ *ᵥ (A *ᵥ ((aeval A q) *ᵥ b.ofLp)) :=
      (inv_mulVec_cancel_of_isUnit hA _).symm
    _ = A⁻¹ *ᵥ b.ofLp := by rw [hAx]

/-- If any degree-`< m` polynomial `q` satisfies `AutoTruncatePasses A q b α_trunc` (for invertible
`A`), then `gmresInversePoly A b m` also passes at tolerance `α_trunc`. -/
theorem autoTruncatePasses_gmresInversePoly {A : Matrix I I ℝ} (hA : IsUnit A) {q : ℝ[X]}
    {m : ℕ} (hq : q ∈ Polynomial.degreeLT ℝ m) {b : EuclideanSpace ℝ I} {α_trunc : ℝ}
    (hpass : AutoTruncatePasses A q b α_trunc) :
    AutoTruncatePasses A (gmresInversePoly A b m) b α_trunc :=
  (norm_sub_gmresInversePoly_le hA b m hq).trans hpass

/-- Once `Fintype.card I ≤ m`, `gmresInversePoly A b m` passes `AutoTruncatePasses` at every
nonnegative tolerance `0 ≤ α_trunc`. -/
theorem autoTruncatePasses_gmresInversePoly_of_card_le {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) {m : ℕ} (hm : Fintype.card I ≤ m) {α_trunc : ℝ} (hα : 0 ≤ α_trunc) :
    AutoTruncatePasses A (gmresInversePoly A b m) b α_trunc := by
  rw [autoTruncatePasses_def, aeval_toEuclideanLin_gmresInversePoly hA b m,
    Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 hm, norm_zero]
  exact mul_nonneg hα (norm_nonneg b)

/-- The degree-`< m` Neumann inverse polynomial $\sum_{k=0}^{m-1} (1 - X)^k$ approximating
$X^{-1} = (1 - (1 - X))^{-1}$. -/
noncomputable def neumannPoly (m : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range m, (1 - X) ^ k

/-- Definitional expansion of `neumannPoly`. -/
theorem neumannPoly_def (m : ℕ) : neumannPoly m = ∑ k ∈ Finset.range m, (1 - X) ^ k := by rfl

@[simp, grind =] theorem neumannPoly_zero : neumannPoly 0 = 0 := by simp [neumannPoly_def]

@[simp, grind =] theorem neumannPoly_one : neumannPoly 1 = 1 := by simp [neumannPoly_def]

/-- Inductive recurrence `neumannPoly (m + 1) = neumannPoly m + (1 - X) ^ m`. -/
theorem neumannPoly_succ (m : ℕ) : neumannPoly (m + 1) = neumannPoly m + (1 - X) ^ m := by
  rw [neumannPoly_def, neumannPoly_def, Finset.sum_range_succ]

/-- For every `m : ℕ`, `neumannPoly m` belongs to `Polynomial.degreeLT ℝ m`. -/
theorem neumannPoly_mem_degreeLT (m : ℕ) : neumannPoly m ∈ Polynomial.degreeLT ℝ m := by
  rw [neumannPoly_def]
  refine Submodule.sum_mem _ fun k hk ↦ Polynomial.mem_degreeLT.mpr ?_
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hpow : ((1 - X : ℝ[X]) ^ k).natDegree ≤ k :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k h1).trans (Nat.mul_one k).le)
  have hkm : k < m := Finset.mem_range.mp hk
  exact (Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr hpow)).trans_lt (WithBot.coe_lt_coe.mpr hkm)

/-- Exact residual-polynomial identity `1 - X * neumannPoly m = (1 - X) ^ m`. -/
theorem one_sub_X_mul_neumannPoly (m : ℕ) : 1 - X * neumannPoly m = (1 - X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [neumannPoly_succ, mul_add, ← sub_sub, ih, pow_succ]
      ring

/-- `(1 - X) ^ m` belongs to `Polynomial.residualPolySet ℝ m`. -/
theorem one_sub_X_pow_mem_residualPolySet (m : ℕ) :
    (1 - X : ℝ[X]) ^ m ∈ Polynomial.residualPolySet ℝ m := by
  rw [← one_sub_X_mul_neumannPoly m]
  exact Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr
    ⟨neumannPoly m, neumannPoly_mem_degreeLT m, rfl⟩

/-- For `0 < m`, `Polynomial.aeval A (neumannPoly m)` coincides with the truncated Neumann series
`(1 - A).neumannTruncated (m - 1)`. -/
theorem aeval_neumannPoly_eq_neumannTruncated (A : Matrix I I ℝ) {m : ℕ} (hm : 0 < m) :
    aeval A (neumannPoly m) = (1 - A).neumannTruncated (m - 1) := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k =>
      simp only [Nat.add_sub_cancel, neumannPoly_def, Matrix.neumannTruncated_def, map_sum,
        map_pow, map_sub, map_one, aeval_X]

/-- Exact residual vector for `neumannPoly m` on `A x = b`: `((1 - A) ^ m) b`. -/
theorem sub_toEuclideanLin_aeval_neumannPoly (A : Matrix I I ℝ) (m : ℕ) (b : EuclideanSpace ℝ I) :
    b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (neumannPoly m)) b) =
      ((1 - A) ^ m).toEuclideanLin b := by
  rw [← aeval_one_sub_X_mul_toEuclideanLin, one_sub_X_mul_neumannPoly,
    Matrix.aeval_toEuclideanLin_eq, map_pow, map_sub, map_one, aeval_X]

/-- **nAIR optimality comparison (unpreconditioned)**: for every invertible `A`, step `m`, and
vector `b`, `gmresInversePoly A b m` attains a residual norm at least as small as
`neumannPoly m`. -/
theorem norm_sub_gmresInversePoly_le_neumannPoly {A : Matrix I I ℝ} (hA : IsUnit A)
    (m : ℕ) (b : EuclideanSpace ℝ I) :
    ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly A b m)) b)‖ ≤
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (neumannPoly m)) b)‖ :=
  norm_sub_gmresInversePoly_le hA b m (neumannPoly_mem_degreeLT m)

/-- Equivalent error-operator bound against `‖((1 - A) ^ m).toEuclideanLin b‖`. -/
theorem norm_sub_gmresInversePoly_le_pow_one_sub {A : Matrix I I ℝ} (hA : IsUnit A)
    (m : ℕ) (b : EuclideanSpace ℝ I) :
    ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly A b m)) b)‖ ≤
      ‖((1 - A) ^ m).toEuclideanLin b‖ := by
  rw [← sub_toEuclideanLin_aeval_neumannPoly A m b]
  exact norm_sub_gmresInversePoly_le_neumannPoly hA m b

/-- If `neumannPoly m` passes `AutoTruncatePasses`, then `gmresInversePoly A b m` also passes. -/
theorem autoTruncatePasses_gmresInversePoly_of_neumannPoly {A : Matrix I I ℝ} (hA : IsUnit A)
    (m : ℕ) {b : EuclideanSpace ℝ I} {α_trunc : ℝ}
    (hpass : AutoTruncatePasses A (neumannPoly m) b α_trunc) :
    AutoTruncatePasses A (gmresInversePoly A b m) b α_trunc :=
  autoTruncatePasses_gmresInversePoly hA (neumannPoly_mem_degreeLT m) hpass

private lemma isUnit_inv_of_isUnit {M : Matrix I I ℝ} (hM : IsUnit M) : IsUnit M⁻¹ := by
  have hdet := M.isUnit_iff_isUnit_det.mp hM
  exact isUnit_iff_exists_inv.mpr ⟨M, Matrix.nonsing_inv_mul M hdet⟩

private lemma one_sub_diagPart_inv_mul {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) :
    1 - A.diagPart⁻¹ * A = A.jacobiMatrix := by
  have hDdet := A.diagPart.isUnit_iff_isUnit_det.mp (Matrix.isUnit_diagPart_iff.mpr hdiag)
  rw [Matrix.jacobiMatrix_def, Matrix.mul_sub, Matrix.nonsing_inv_mul A.diagPart hDdet]

/-- For `0 < m` and invertible diagonal `A.diagPart`, evaluating `neumannPoly m` at the left
Jacobi-preconditioned matrix `A.diagPart⁻¹ * A` gives `A.jacobiMatrix.neumannTruncated (m - 1)`. -/
theorem aeval_diagPart_inv_mul_neumannPoly {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    aeval (A.diagPart⁻¹ * A) (neumannPoly m) = A.jacobiMatrix.neumannTruncated (m - 1) := by
  rw [aeval_neumannPoly_eq_neumannTruncated _ hm, one_sub_diagPart_inv_mul hdiag]

/-- **nAIR optimality comparison (left `D⁻¹ A`-preconditioned)**: on the Jacobi-preconditioned
system `(D⁻¹ A) x = D⁻¹ b`, `gmresInversePoly (D⁻¹ A) (D⁻¹ b) m` attains a preconditioned
residual norm at most that of `neumannPoly m` (equivalently `‖(A.jacobiMatrix ^ m) (D⁻¹ b)‖`). -/
theorem norm_sub_gmresInversePoly_diagPart_inv_mul_le_neumannPoly {A : Matrix I I ℝ}
    (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0) (m : ℕ) (b : EuclideanSpace ℝ I) :
    let A' : Matrix I I ℝ := A.diagPart⁻¹ * A
    let b' : EuclideanSpace ℝ I := A.diagPart⁻¹.toEuclideanLin b
    ‖b' - A'.toEuclideanLin
        ((aeval (A'.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly A' b' m)) b')‖ ≤
      ‖b' - A'.toEuclideanLin
        ((aeval (A'.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (neumannPoly m)) b')‖ ∧
      ‖b' - A'.toEuclideanLin
        ((aeval (A'.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (neumannPoly m)) b')‖ =
      ‖(A.jacobiMatrix ^ m).toEuclideanLin b'‖ := by
  have hD : IsUnit A.diagPart := Matrix.isUnit_diagPart_iff.mpr hdiag
  have hA' : IsUnit (A.diagPart⁻¹ * A) := (isUnit_inv_of_isUnit hD).mul hA
  refine ⟨norm_sub_gmresInversePoly_le_neumannPoly hA' m (A.diagPart⁻¹.toEuclideanLin b), ?_⟩
  rw [sub_toEuclideanLin_aeval_neumannPoly, one_sub_diagPart_inv_mul hdiag]

private lemma diagPart_inv_mul_pow_one_sub_mul_diagPart_inv {A : Matrix I I ℝ}
    (k : ℕ) :
    A.diagPart⁻¹ * (1 - A * A.diagPart⁻¹) ^ k = (1 - A.diagPart⁻¹ * A) ^ k * A.diagPart⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- Right Jacobi-preconditioned Neumann inverse `A.jacobiMatrix.neumannTruncated (m - 1) * D⁻¹`
coincides with `D⁻¹ * aeval (A * D⁻¹) (neumannPoly m)` for `0 < m`. -/
theorem jacobiMatrix_neumannTruncated_mul_diagPart_inv_eq {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) {m : ℕ} (hm : 0 < m) :
    A.jacobiMatrix.neumannTruncated (m - 1) * A.diagPart⁻¹ =
      A.diagPart⁻¹ * aeval (A * A.diagPart⁻¹) (neumannPoly m) := by
  rw [← aeval_diagPart_inv_mul_neumannPoly hdiag hm, neumannPoly_def]
  simp only [map_sum, map_pow, map_sub, map_one, aeval_X, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (diagPart_inv_mul_pow_one_sub_mul_diagPart_inv k).symm

/-- **nAIR optimality comparison (right `D⁻¹`-preconditioned, unpreconditioned residual norm)**:
with `x_gmres = D⁻¹ (gmresInversePoly (A D⁻¹) b m)(A D⁻¹) b` and
`x_neum = A.jacobiMatrix.neumannTruncated (m - 1) * D⁻¹ b` (`0 < m`), `‖b - A x_gmres‖ ≤
‖b - A x_neum‖`. -/
theorem norm_sub_gmresInversePoly_mul_diagPart_inv_le_neumannPoly {A : Matrix I I ℝ}
    (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0) {m : ℕ} (hm : 0 < m)
    (b : EuclideanSpace ℝ I) :
    let Ar : Matrix I I ℝ := A * A.diagPart⁻¹
    let x_gmres : EuclideanSpace ℝ I := A.diagPart⁻¹.toEuclideanLin
      ((aeval (Ar.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
        (gmresInversePoly Ar b m)) b)
    let x_neum : EuclideanSpace ℝ I :=
      (A.jacobiMatrix.neumannTruncated (m - 1) * A.diagPart⁻¹).toEuclideanLin b
    ‖b - A.toEuclideanLin x_gmres‖ ≤ ‖b - A.toEuclideanLin x_neum‖ := by
  have hD : IsUnit A.diagPart := Matrix.isUnit_diagPart_iff.mpr hdiag
  have hAr : IsUnit (A * A.diagPart⁻¹) := hA.mul (isUnit_inv_of_isUnit hD)
  have hcomp1 : A.toEuclideanLin
      (A.diagPart⁻¹.toEuclideanLin
        ((aeval ((A * A.diagPart⁻¹).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly (A * A.diagPart⁻¹) b m)) b)) =
      (A * A.diagPart⁻¹).toEuclideanLin
        ((aeval ((A * A.diagPart⁻¹).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (gmresInversePoly (A * A.diagPart⁻¹) b m)) b) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  have hcomp2 : A.toEuclideanLin
      ((A.jacobiMatrix.neumannTruncated (m - 1) * A.diagPart⁻¹).toEuclideanLin b) =
      (A * A.diagPart⁻¹).toEuclideanLin
        ((aeval ((A * A.diagPart⁻¹).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (neumannPoly m)) b) := by
    rw [Matrix.aeval_toEuclideanLin_eq]
    apply WithLp.ofLp_injective 2
    change A *ᵥ ((A.jacobiMatrix.neumannTruncated (m - 1) * A.diagPart⁻¹) *ᵥ b.ofLp) =
      (A * A.diagPart⁻¹) *ᵥ ((aeval (A * A.diagPart⁻¹) (neumannPoly m)) *ᵥ b.ofLp)
    rw [jacobiMatrix_neumannTruncated_mul_diagPart_inv_eq hdiag hm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  dsimp only
  rw [hcomp1, hcomp2]
  exact norm_sub_gmresInversePoly_le_neumannPoly hAr m b

end TruncationAndNeumann

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma finTwo_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Concrete `Fin 2` asymmetric non-vacuity and sharpness witness**: on the invertible
upper-triangular matrix `A = ![![4, 1], ![0, 4]]` and `b = ![1, 1]`:
1. `IsUnit A`, `A ≠ Aᵀ`, and every diagonal entry of `A` is nonzero;
2. `gmresInversePoly A b 2` achieves exact inversion `A⁻¹ *ᵥ b.ofLp` with residual `0`;
3. `gmresInversePoly A b 2` achieves strictly smaller residual norm than both `neumannPoly 1`
   and `neumannPoly 2`, and passes `AutoTruncatePasses` at tolerance `1 / 10` where
   `neumannPoly 1` fails;
4. `lumpedMatrixDrop A (1 / 2)` drops `(0, 1)`, lumps it onto `(0, 0)`, differs from `A`,
   preserves row sums `(lumpedMatrixDrop A (1 / 2)) *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)`, and
   keeps support inside `A.supportPattern`;
5. `fixedSparsityPolyApprox A (neumannPoly 3) 3` keeps support inside `A.supportPattern`. -/
theorem witness_fin_two_gmres_neumann_drop_sparsity :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![0, 4]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsUnit A ∧ A ≠ Aᵀ ∧ (∀ i : Fin 2, A i i ≠ 0) ∧
      (aeval A (gmresInversePoly A b 2)) *ᵥ b.ofLp = A⁻¹ *ᵥ b.ofLp ∧
      ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (gmresInversePoly A b 2)) b)‖ = 0 ∧
      ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (gmresInversePoly A b 2)) b)‖ <
        ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (neumannPoly 1)) b)‖ ∧
      ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (gmresInversePoly A b 2)) b)‖ <
        ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (neumannPoly 2)) b)‖ ∧
      AutoTruncatePasses A (gmresInversePoly A b 2) b (1 / 10) ∧
      ¬ AutoTruncatePasses A (neumannPoly 1) b (1 / 10) ∧
      lumpedMatrixDrop A (1 / 2) = Matrix.of ![![5, 0], ![0, 4]] ∧
      lumpedMatrixDrop A (1 / 2) ≠ A ∧
      (lumpedMatrixDrop A (1 / 2)) *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1) ∧
      Matrix.supportPattern (lumpedMatrixDrop A (1 / 2)) ⊆ Matrix.supportPattern A ∧
      Matrix.supportPattern (fixedSparsityPolyApprox A (neumannPoly 3) 3) ⊆
        Matrix.supportPattern A := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![0, 4]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hdet : A.det = 16 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hA : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hnsym : A ≠ Aᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [A] at h01
  have hdiag : ∀ i : Fin 2, A i i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [A]
  have hexact : (aeval A (gmresInversePoly A b 2)) *ᵥ b.ofLp = A⁻¹ *ᵥ b.ofLp :=
    aeval_mulVec_gmresInversePoly_eq_inv_of_card_le hA b (by simp)
  have hres_gmres0 :
      b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (gmresInversePoly A b 2)) b) = 0 := by
    rw [aeval_toEuclideanLin_gmresInversePoly hA b 2]
    exact Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 (by simp)
  have hnorm_gmres0 :
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (gmresInversePoly A b 2)) b)‖ = 0 := by
    rw [hres_gmres0, norm_zero]
  have hbnorm : ‖b‖ ^ 2 = 2 := by
    rw [finTwo_norm_sq_eq]; norm_num [b]
  have hneum1_sq :
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (neumannPoly 1)) b)‖ ^ 2 = 25 := by
    rw [sub_toEuclideanLin_aeval_neumannPoly, finTwo_norm_sq_eq]
    have h0 : (((1 - A) ^ 1).toEuclideanLin b).ofLp 0 = -4 := by
      rw [pow_one]
      change ((1 - A) *ᵥ b.ofLp) 0 = -4
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [A, b]
    have h1 : (((1 - A) ^ 1).toEuclideanLin b).ofLp 1 = -3 := by
      rw [pow_one]
      change ((1 - A) *ᵥ b.ofLp) 1 = -3
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [A, b]
    rw [h0, h1]
    norm_num
  have hneum2_sq :
      ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (neumannPoly 2)) b)‖ ^ 2 = 306 := by
    rw [sub_toEuclideanLin_aeval_neumannPoly, finTwo_norm_sq_eq]
    have hsq : (1 - A) ^ 2 = Matrix.of ![![9, 6], ![0, 9]] := by
      ext i j
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [A]
    have h0 : (((1 - A) ^ 2).toEuclideanLin b).ofLp 0 = 15 := by
      change (((1 - A) ^ 2) *ᵥ b.ofLp) 0 = 15
      rw [hsq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [b]
    have h1 : (((1 - A) ^ 2).toEuclideanLin b).ofLp 1 = 9 := by
      change (((1 - A) ^ 2) *ᵥ b.ofLp) 1 = 9
      rw [hsq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [b]
    rw [h0, h1]
    norm_num
  have hlt1 :
      ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (gmresInversePoly A b 2)) b)‖ <
        ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (neumannPoly 1)) b)‖ := by
    rw [hnorm_gmres0]
    have hpos : (0 : ℝ) < ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (neumannPoly 1)) b)‖ ^ 2 := by rw [hneum1_sq]; norm_num
    exact sq_pos_iff.mp hpos |> fun hne ↦ lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hlt2 :
      ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (gmresInversePoly A b 2)) b)‖ <
        ‖b - A.toEuclideanLin
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
            (neumannPoly 2)) b)‖ := by
    rw [hnorm_gmres0]
    have hpos : (0 : ℝ) < ‖b - A.toEuclideanLin
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (neumannPoly 2)) b)‖ ^ 2 := by rw [hneum2_sq]; norm_num
    exact sq_pos_iff.mp hpos |> fun hne ↦ lt_of_le_of_ne (norm_nonneg _) hne.symm
  have htrunc_gmres : AutoTruncatePasses A (gmresInversePoly A b 2) b (1 / 10) :=
    autoTruncatePasses_gmresInversePoly_of_card_le hA b (by simp) (by norm_num)
  have htrunc_neum1 : ¬ AutoTruncatePasses A (neumannPoly 1) b (1 / 10) := by
    rw [autoTruncatePasses_def]
    intro hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hneum1_sq, mul_pow, hbnorm] at hsq
    norm_num at hsq
  have hlump_eq : lumpedMatrixDrop A (1 / 2) = Matrix.of ![![5, 0], ![0, 4]] := by
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    ext i j
    fin_cases i <;> fin_cases j
    · change lumpedMatrixDrop A (1 / 2) 0 0 = 5
      rw [lumpedMatrixDrop_apply_eq, he0, Finset.sum_singleton]
      norm_num [A]
    · change lumpedMatrixDrop A (1 / 2) 0 1 = 0
      rw [lumpedMatrixDrop_apply_ne _ _ (by decide)]
      norm_num [A]
    · change lumpedMatrixDrop A (1 / 2) 1 0 = 0
      rw [lumpedMatrixDrop_apply_ne _ _ (by decide)]
      norm_num [A]
    · change lumpedMatrixDrop A (1 / 2) 1 1 = 4
      rw [lumpedMatrixDrop_apply_eq, he1, Finset.sum_singleton]
      norm_num [A]
  have hlump_ne : lumpedMatrixDrop A (1 / 2) ≠ A := fun h ↦ by
    have h01 := congr_fun (congr_fun (hlump_eq.symm.trans h) 0) 1
    norm_num [A] at h01
  have hlump_supp :
      Matrix.supportPattern (lumpedMatrixDrop A (1 / 2)) ⊆ Matrix.supportPattern A := by
    refine (supportPattern_lumpedMatrixDrop_subset A (1 / 2)).trans ?_
    rintro ⟨i, j⟩ (hAij | hij)
    · exact hAij
    · change i = j at hij; subst hij; exact hdiag i
  exact ⟨hA, hnsym, hdiag, hexact, hnorm_gmres0, hlt1, hlt2, htrunc_gmres, htrunc_neum1, hlump_eq,
    hlump_ne, lumpedMatrixDrop_mulVec_one A (1 / 2), hlump_supp,
    supportPattern_fixedSparsityPolyApprox_subset_of_diag_ne_zero hdiag (neumannPoly 3) 3⟩

/-- **Concrete `Fin 3` power fill-in separation witness for `fixedSparsityPolyApprox`**:
on the upper-bidiagonal matrix `A = ![![2, 1, 0], ![0, 2, 1], ![0, 0, 2]]`, `(A ^ 2) 0 2 = 1 ≠ 0`
lies outside `A.supportPattern`, whereas `fixedSparsityPolyApprox A (X ^ 2) 3` drops `(0, 2)`,
preserves `A.supportPattern`, and strictly differs from `aeval A (X ^ 2)`. -/
theorem witness_fin_three_fixedSparsity_fillin_drop :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![0, 2, 1], ![0, 0, 2]]
    A 0 2 = 0 ∧ (A ^ 2) 0 2 = 1 ∧
      fixedSparsityPolyApprox A (X ^ 2) 3 0 2 = 0 ∧
      Matrix.supportPattern (fixedSparsityPolyApprox A (X ^ 2) 3) ⊆ Matrix.supportPattern A ∧
      fixedSparsityPolyApprox A (X ^ 2) 3 ≠ aeval A (X ^ 2 : ℝ[X]) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![0, 2, 1], ![0, 0, 2]]
  have hA02 : A 0 2 = 0 := by norm_num [A]
  have hA2_02 : (A ^ 2) 0 2 = 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [A]
  have hdiag : ∀ i : Fin 3, A i i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [A]
  have hsupp := supportPattern_fixedSparsityPolyApprox_subset_of_diag_ne_zero hdiag (X ^ 2 : ℝ[X]) 3
  have hF02 : fixedSparsityPolyApprox A (X ^ 2) 3 0 2 = 0 := by
    by_contra hne
    have hmem : (0, 2) ∈ A.supportPattern := hsupp hne
    rw [Matrix.mem_supportPattern_iff] at hmem
    exact hmem hA02
  have hne : fixedSparsityPolyApprox A (X ^ 2) 3 ≠ aeval A (X ^ 2 : ℝ[X]) := by
    intro heq
    have h02 := congr_fun (congr_fun heq 0) 2
    rw [hF02, map_pow, aeval_X, hA2_02] at h02
    norm_num at h02
  exact ⟨hA02, hA2_02, hF02, hsupp, hne⟩

/-- **Concrete `Fin 2` Newton-basis cyclic Richardson witness**: for `A = !![4, 1; 0, 4]` and
harmonic Ritz roots `θ = [4, 4]`, `cyclicRichardsonApply A [4, 4] b 0` recovers `A⁻¹ *ᵥ b`
exactly in two matrix-free Richardson steps. -/
theorem witness_fin_two_newton_cyclicRichardson :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![0, 4]]
    let b : Fin 2 → ℝ := ![1, 1]
    let θ : List ℝ := [4, 4]
    (∀ r ∈ θ, (newtonResidualPoly θ).IsRoot r) ∧
      b - A *ᵥ cyclicRichardsonApply A θ b 0 = 0 ∧
      cyclicRichardsonApply A θ b 0 = A⁻¹ *ᵥ b := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![0, 4]]
  let b : Fin 2 → ℝ := ![1, 1]
  let θ : List ℝ := [4, 4]
  have hdet : A.det = 16 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hA : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hroots : ∀ r ∈ θ, (newtonResidualPoly θ).IsRoot r := by
    intro r hr
    refine isRoot_newtonResidualPoly_of_mem hr ?_
    simp only [θ, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num
  have haeval0 : aeval A (newtonResidualPoly θ) = 0 := by
    have h1 : (1 - (4 : ℝ)⁻¹ • A) = Matrix.of ![![0, -(4 : ℝ)⁻¹], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    rw [newtonResidualPoly_cons, newtonResidualPoly_cons, newtonResidualPoly_nil, mul_one,
      map_mul, map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, h1]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  have hres0 : b - A *ᵥ cyclicRichardsonApply A θ b 0 = 0 := by
    rw [sub_mulVec_cyclicRichardsonApply, haeval0, Matrix.zero_mulVec]
  have hinv : cyclicRichardsonApply A θ b 0 = A⁻¹ *ᵥ b := by
    have hAx : A *ᵥ cyclicRichardsonApply A θ b 0 = b := (sub_eq_zero.mp hres0).symm
    calc
      cyclicRichardsonApply A θ b 0 = A⁻¹ *ᵥ (A *ᵥ cyclicRichardsonApply A θ b 0) :=
        (inv_mulVec_cancel_of_isUnit hA _).symm
      _ = A⁻¹ *ᵥ b := by rw [hAx]
  exact ⟨hroots, hres0, hinv⟩

end Witnesses

end Papers.arxiv_2508_17517
