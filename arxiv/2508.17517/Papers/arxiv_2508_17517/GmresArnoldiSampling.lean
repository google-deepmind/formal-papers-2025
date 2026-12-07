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

public import Papers.arxiv_2508_17517.GmresPolynomials
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HessenbergGivens
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HarmonicRitzNodal
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Constructive Arnoldi GMRES Extraction, CPQR Rank Reduction, and Random RHS Sampling

Formalization under standard Lean axioms of the constructive Arnoldi polynomial extraction,
rank-revealing QR harmonic Ritz breakdown stability, and stochastic random right-hand side
sampling methods from Sections 2.2–2.4 (`paper.tex:309-311, 329, 336`) of Dargaville,
Smedley-Stevenson, Smith, and Pain, "Solving advection equations with reduction multigrids on
GPUs" (`arXiv:2508.17517v3`):

1. **Constructive Arnoldi GMRES polynomial extraction (`paper.tex:309-311`, `Nachtigal1992`)**:
   `arnoldiBasisPoly`, degree bounds, `(aeval A.toEuclideanLin (arnoldiBasisPoly A b r)) b =
   A.arnoldiVec b r`, rectangular Hessenberg `arnoldiRectH` with `A * A.arnoldiQ b m =
   A.arnoldiQ b (m + 1) * arnoldiRectH A b m`, and `arnoldiGmresPoly` coinciding with
   `gmresInversePoly A b m` under full Krylov dimension.
2. **Rank-revealing QR harmonic Ritz extraction & breakdown stability (`paper.tex:329`,
   `Loe2022`)**: CPQR factorization `exists_cpqr_krylovImage` of
   `A * Matrix.krylovMatrix A b.ofLp m` revealing Krylov dimension, complexification to
   `Matrix.gmresPoly` and `Matrix.gmresHarmonicRitzValues`, and rank-`1` breakdown stability on
   scaled identities `c • 1`.
3. **Stochastic random RHS sampling (`paper.tex:311, 336`)**: Rademacher distribution
   `rademacherVecPMF`, `randomGmresPoly`, two-stage pass probability `autoTruncatePassProb`,
   exact `= 1` pass probability for cyclic setup vectors and scaled identities, Frobenius
   expectation `rademacher_expected_residual_sq`, and Markov lower bounds.
4. **Concrete `Fin 2` non-vacuity and separation witness**:
   `witness_arnoldi_cpqr_randomRHS_fin_two`.

## Main declarations

- `arnoldiBasisPoly`, `arnoldiBasisPoly_natDegree_le`, `arnoldiBasisPoly_mem_degreeLT`,
  `aeval_arnoldiBasisPoly_eq_arnoldiVec`, `arnoldiRectH`,
  `mul_arnoldiQ_eq_arnoldiQ_mul_arnoldiRectH`, `arnoldiGmresPoly`,
  `arnoldiGmresPoly_mem_degreeLT`, `aeval_arnoldiGmresPoly_eq_gmresIterate`,
  `arnoldiGmresPoly_eq_gmresInversePoly`.
- `rank_mul_krylovMatrix`, `exists_cpqr_krylovImage`, `gmresPoly_complexify_eq_nodalResidualPoly`,
  `scaled_identity_cpqr_stability`.
- `rademacherVec`, `uniformSignPMF`, `rademacherVecPMF`, `randomGmresPoly`, `autoTruncatePassProb`,
  `autoTruncatePassProb_eq_one_of_cyclic`, `autoTruncatePassProb_smul_one_eq_one`,
  `rademacher_expected_residual_sq`, `rademacher_autoTruncatePassProb_ge_of_poly`,
  `rademacher_autoTruncatePassProb_ge`, `witness_arnoldi_cpqr_randomRHS_fin_two`.
-/

public section

open Polynomial

open scoped Matrix BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2508_17517

/-! ### 1. Constructive Arnoldi GMRES Polynomial Extraction -/

section ArnoldiExtraction

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Constructive Arnoldi basis polynomial `p_r ∈ ℝ[X]` satisfying `p_r(A) b = A.arnoldiVec b r`
prior to breakdown. -/
noncomputable def arnoldiBasisPoly (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ[X]
  | 0 => C (‖b‖⁻¹)
  | r + 1 =>
    C (A.arnoldiSubdiag b r)⁻¹ *
      (X * arnoldiBasisPoly A b r -
        ∑ s : Fin (r + 1), C (A.arnoldiColCoeff b r s) * arnoldiBasisPoly A b s)

@[simp, grind =]
theorem arnoldiBasisPoly_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    arnoldiBasisPoly A b 0 = C (‖b‖⁻¹) := by rw [arnoldiBasisPoly]

@[simp, grind =]
theorem arnoldiBasisPoly_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (r : ℕ) :
    arnoldiBasisPoly A b (r + 1) =
      C (A.arnoldiSubdiag b r)⁻¹ *
        (X * arnoldiBasisPoly A b r -
          ∑ s : Fin (r + 1), C (A.arnoldiColCoeff b r s) * arnoldiBasisPoly A b s) := by
  rw [arnoldiBasisPoly]

/-- Degree bound `(arnoldiBasisPoly A b r).natDegree ≤ r`. -/
theorem arnoldiBasisPoly_natDegree_le (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    ∀ r : ℕ, (arnoldiBasisPoly A b r).natDegree ≤ r
  | 0 => by simp
  | r + 1 => by
      rw [arnoldiBasisPoly_succ]
      refine (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · refine (Polynomial.natDegree_mul_le).trans ?_
        simpa [add_comm] using Nat.add_le_add_right (arnoldiBasisPoly_natDegree_le A b r) 1
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s _ ↦ ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((arnoldiBasisPoly_natDegree_le A b s).trans (Nat.le_succ_of_le (Nat.le_of_lt_succ s.2)))

/-- For `r < m`, `arnoldiBasisPoly A b r` belongs to `Polynomial.degreeLT ℝ m`. -/
theorem arnoldiBasisPoly_mem_degreeLT (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) {r m : ℕ}
    (hrm : r < m) : arnoldiBasisPoly A b r ∈ Polynomial.degreeLT ℝ m := by
  rw [Polynomial.mem_degreeLT]
  exact (Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (arnoldiBasisPoly_natDegree_le A b r))).trans_lt
      (WithBot.coe_lt_coe.mpr hrm)

/-- Whenever `b ≠ 0` and all prior Arnoldi subdiagonal entries `A.arnoldiSubdiag b s` (`s < r`)
are nonzero, `(aeval A.toEuclideanLin (arnoldiBasisPoly A b r)) b = A.arnoldiVec b r`. -/
theorem aeval_arnoldiBasisPoly_eq_arnoldiVec (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (_hb : b ≠ 0) :
    ∀ r : ℕ, (∀ s < r, A.arnoldiSubdiag b s ≠ 0) →
      (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
        (arnoldiBasisPoly A b r)) b = A.arnoldiVec b r
  | 0, _ => by
      rw [arnoldiBasisPoly_zero, Matrix.arnoldiVec_zero]; simp [Algebra.algebraMap_eq_smul_one]
  | r + 1, hsub => by
      have hr_sub : A.arnoldiSubdiag b r ≠ 0 := hsub r (Nat.lt_succ_self r)
      have hih_r := aeval_arnoldiBasisPoly_eq_arnoldiVec A b _hb r
        fun s hs ↦ hsub s (hs.trans (Nat.lt_succ_self r))
      have hih_s : ∀ s : Fin (r + 1),
          (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
            (arnoldiBasisPoly A b s)) b = A.arnoldiVec b s :=
        fun s ↦ aeval_arnoldiBasisPoly_eq_arnoldiVec A b _hb s fun t ht ↦ hsub t (ht.trans s.2)
      rw [arnoldiBasisPoly_succ, map_mul, aeval_C, map_sub, map_mul, aeval_X, map_sum]
      simp only [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self, LinearMap.sub_apply, LinearMap.sum_apply, map_mul, aeval_C,
        hih_r, hih_s]
      have hsub_eq : A.toEuclideanLin (A.arnoldiVec b r) -
          ∑ s : Fin (r + 1), A.arnoldiColCoeff b r s • A.arnoldiVec b s =
          A.arnoldiSubdiag b r • A.arnoldiVec b (r + 1) := by
        simpa using (eq_sub_iff_add_eq'.mpr (A.toEuclideanLin_arnoldiVec_eq b r).symm).symm
      rw [hsub_eq, smul_smul, inv_mul_cancel₀ hr_sub, one_smul]

/-- Rectangular `(m + 1) × m` Arnoldi Hessenberg matrix matching `A.arnoldiH b m` in its top
`m × m` block and placing `A.arnoldiSubdiag b (m - 1)` in `(Fin.last m, ⟨m - 1, _⟩)` for `0 < m`.
-/
noncomputable def arnoldiRectH (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  Matrix.of fun (s : Fin (m + 1)) (c : Fin m) ↦
    if h : (s : ℕ) < m then A.arnoldiH b m ⟨s, h⟩ c
    else if (c : ℕ) + 1 = m then A.arnoldiSubdiag b (m - 1)
    else 0

theorem arnoldiRectH_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    arnoldiRectH A b m = Matrix.of fun (s : Fin (m + 1)) (c : Fin m) ↦
      if h : (s : ℕ) < m then A.arnoldiH b m ⟨s, h⟩ c
      else if (c : ℕ) + 1 = m then A.arnoldiSubdiag b (m - 1)
      else 0 := by rfl

@[simp, grind =]
theorem arnoldiRectH_apply_castSucc (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ)
    (s c : Fin m) : arnoldiRectH A b m s.castSucc c = A.arnoldiH b m s c := by
  rw [arnoldiRectH_def]; simp [s.2]

@[simp, grind =]
theorem arnoldiRectH_apply_last (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) (c : Fin m) :
    arnoldiRectH A b m (Fin.last m) c =
      if (c : ℕ) + 1 = m then A.arnoldiSubdiag b (m - 1) else 0 := by
  rw [arnoldiRectH_def]; simp

@[simp, grind =]
theorem arnoldiRectH_topSquare (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    (arnoldiRectH A b m).topSquare = A.arnoldiH b m := by
  ext s c; simp [Matrix.topSquare_apply]

theorem arnoldiRectH_last_last (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) :
    arnoldiRectH A b m (Fin.last m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      A.arnoldiSubdiag b (m - 1) := by
  rw [arnoldiRectH_apply_last]; simp [Nat.sub_add_cancel hm]

/-- For every `m`, `arnoldiRectH A b m` is rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_arnoldiRectH (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    (arnoldiRectH A b m).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
      rw [arnoldiRectH_apply_last]
      have hne : (j : ℕ) + 1 ≠ m := by simp only [Fin.val_last] at hij; omega
      simp [hne]
  | cast s =>
      rw [arnoldiRectH_apply_castSucc]
      simp only [Fin.val_castSucc] at hij
      have hlt : Order.succ j < s :=
        (Order.succ_le_of_lt (show j < ⟨j.1 + 1, by omega⟩ from Nat.lt_succ_self _)).trans_lt
          (show ⟨j.1 + 1, by omega⟩ < s from hij)
      exact (Matrix.isUpperHessenberg_iff.mp (A.isUpperHessenberg_arnoldiH b m)) hlt

/-- Exact rectangular Arnoldi step relation:
`A * A.arnoldiQ b m = A.arnoldiQ b (m + 1) * arnoldiRectH A b m`. -/
theorem mul_arnoldiQ_eq_arnoldiQ_mul_arnoldiRectH (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (m : ℕ) : A * A.arnoldiQ b m = A.arnoldiQ b (m + 1) * arnoldiRectH A b m := by
  rw [A.mul_arnoldiQ_eq b m]
  ext i c
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, Matrix.arnoldiQ_castSucc, arnoldiRectH_apply_castSucc,
    Matrix.arnoldiQ_last, arnoldiRectH_apply_last]
  congr 1; split_ifs <;> simp [mul_comm]

/-- Constructive GMRES polynomial extracted from `m`-step Arnoldi orthogonalization and
Hessenberg least-squares coefficients `Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖`. -/
noncomputable def arnoldiGmresPoly (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ[X] :=
  ∑ r : Fin m, C ((Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖) r) * arnoldiBasisPoly A b r

theorem arnoldiGmresPoly_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    arnoldiGmresPoly A b m =
      ∑ r : Fin m,
        C ((Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖) r) * arnoldiBasisPoly A b r := by rfl

/-- Unconditionally, `arnoldiGmresPoly A b m` belongs to `Polynomial.degreeLT ℝ m`. -/
theorem arnoldiGmresPoly_mem_degreeLT (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    arnoldiGmresPoly A b m ∈ Polynomial.degreeLT ℝ m := by
  rw [arnoldiGmresPoly_def]
  refine Submodule.sum_mem _ fun r _ ↦ Polynomial.mem_degreeLT.mpr ?_
  have hdeg : (C ((Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖) r) *
      arnoldiBasisPoly A b r).natDegree ≤ r.1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (arnoldiBasisPoly_natDegree_le A b r.1)
  exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg)).trans_lt
    (WithBot.coe_lt_coe.mpr r.2)

private lemma arnoldiQ_toEuclideanLin_eq_sum (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    (A.arnoldiQ b m).toEuclideanLin y = ∑ r : Fin m, y r • A.arnoldiVec b r := by
  apply WithLp.ofLp_injective 2; ext i
  change ((A.arnoldiQ b m) *ᵥ y.ofLp) i = (∑ r : Fin m, y r • A.arnoldiVec b r).ofLp i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma aeval_arnoldiGmresPoly_eq_arnoldiQ_fgmresCoeff (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) {m : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = m) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      (arnoldiGmresPoly A b m)) b =
      (A.arnoldiQ b m).toEuclideanLin (Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖) := by
  rcases m with _ | k
  · simp [arnoldiGmresPoly_def, arnoldiQ_toEuclideanLin_eq_sum]
  · obtain ⟨hb, hsub⟩ := (A.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero (by omega)).mp hdim
    rw [arnoldiGmresPoly_def, map_sum, LinearMap.sum_apply, arnoldiQ_toEuclideanLin_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, aeval_C, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self,
      aeval_arnoldiBasisPoly_eq_arnoldiVec A b hb r.1 fun s hs ↦ hsub s (by omega)]

private lemma eq_zero_of_mem_degreeLT_of_finrank_eq {A : Matrix I I ℝ}
    {b : EuclideanSpace ℝ I} {m : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = m)
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ m)
    (hpa : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) b = 0) : p = 0 := by
  have hli := (A.finrank_krylovSubspace_eq_iff_linearIndependent b m).mp hdim
  have hsum : p = ∑ j : Fin m, C (p.coeff j.1) * X ^ j.1 := by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ C (p.coeff j) * X ^ j]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have hdeg : (p.natDegree : WithBot ℕ) < m := by
        rw [← Polynomial.degree_eq_natDegree hp0]; exact Polynomial.mem_degreeLT.mp hp
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using
        Polynomial.as_sum_range' p m (WithBot.coe_lt_coe.mp hdeg)
  have hlin : ∑ j : Fin m, p.coeff j.1 • ((A.toEuclideanLin ^ j.1) b) = 0 := by
    rw [hsum, map_sum, LinearMap.sum_apply] at hpa
    simpa [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one] using hpa
  have hcoeff := linearIndependent_iff'.mp hli Finset.univ (fun j ↦ p.coeff j.1) hlin
  rw [hsum]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hcoeff j (Finset.mem_univ j)]

omit [DecidableEq I] in
private lemma eq_starProjection_of_mem_of_norm_sub_le
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (b w : EuclideanSpace ℝ I) (hw : w ∈ W)
    (hle : ‖b - w‖ ≤ ‖b - W.starProjection b‖) : w = W.starProjection b := by
  have horth : ⟪b - W.starProjection b, W.starProjection b - w⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _
      (W.sub_mem (Submodule.starProjection_apply_mem W b) hw)
  have hpyth : ‖b - w‖ ^ 2 = ‖b - W.starProjection b‖ ^ 2 + ‖W.starProjection b - w‖ ^ 2 := by
    rw [show b - w = (b - W.starProjection b) + (W.starProjection b - w) by abel,
      norm_add_sq_real, horth, mul_zero, add_zero]
  have hsq : ‖b - w‖ ^ 2 ≤ ‖b - W.starProjection b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnorm0 : ‖W.starProjection b - w‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- When `IsUnit A` and `Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = m`,
evaluating `arnoldiGmresPoly A b m` at `A.toEuclideanLin` on `b` reproduces `A.gmresIterate b 0 m`.
-/
theorem aeval_arnoldiGmresPoly_eq_gmresIterate {A : Matrix I I ℝ} (hA : IsUnit A)
    {b : EuclideanSpace ℝ I} {m : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = m) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      (arnoldiGmresPoly A b m)) b = A.gmresIterate b 0 m := by
  rw [aeval_arnoldiGmresPoly_eq_arnoldiQ_fgmresCoeff A b hdim]
  rcases m with _ | k
  · simp [arnoldiQ_toEuclideanLin_eq_sum]
  · set m := k + 1
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hb, _⟩ := (A.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hm1).mp hdim
    let y := Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖
    let x := (A.arnoldiQ b m).toEuclideanLin y
    change x = A.gmresIterate b 0 m
    have hx_mem : x ∈ Module.End.krylovSubspace A.toEuclideanLin b m := by
      dsimp only [x]
      rw [← A.span_arnoldiVec_eq_krylovSubspace hdim, arnoldiQ_toEuclideanLin_eq_sum]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let W := (Module.End.krylovSubspace A.toEuclideanLin b m).map A.toEuclideanLin
    have hle : ‖b - A.toEuclideanLin x‖ ≤ ‖b - W.starProjection b‖ := by
      by_cases hsub0 : A.arnoldiSubdiag b (m - 1) = 0
      · have hAQ : A * A.arnoldiQ b m = A.arnoldiQ b m * A.arnoldiH b m :=
          ((A.arnoldi_breakdown_tfae hm1 hdim).out 3 5).mp hsub0
        have hQ_unit := A.conjTranspose_arnoldiQ_mul_self hdim
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQ_unit
        have hQ_inj : Function.Injective (A.arnoldiQ b m).mulVec := fun u v huv ↦ by
          have h1 := congrArg ((A.arnoldiQ b m)ᵀ *ᵥ ·) huv
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ_unit, Matrix.one_mulVec,
            Matrix.one_mulVec] at h1
        have hdet := A.isUnit_iff_isUnit_det.mp hA
        have hA_inj : Function.Injective A.mulVec := fun u v huv ↦ by
          calc u = A⁻¹ *ᵥ (A *ᵥ u) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
            _ = A⁻¹ *ᵥ (A *ᵥ v) := by rw [huv]
            _ = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        have hH_inj : Function.Injective (A.arnoldiH b m).mulVecLin := fun u v huv ↦ by
          have h1 : (A.arnoldiQ b m * A.arnoldiH b m) *ᵥ u =
              (A.arnoldiQ b m * A.arnoldiH b m) *ᵥ v := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            exact congrArg ((A.arnoldiQ b m) *ᵥ ·) huv
          rw [← hAQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
          exact hQ_inj (hA_inj h1)
        obtain ⟨y₀_vec, hy₀_vec⟩ :=
          (LinearMap.injective_iff_surjective.mp hH_inj) (‖b‖ • Pi.single 0 1)
        let y₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y₀_vec
        have hy₀_H : (A.arnoldiH b m).toEuclideanLin y₀ = ‖b‖ • EuclideanSpace.single 0 1 := by
          apply WithLp.ofLp_injective 2
          change (A.arnoldiH b m).mulVecLin y₀_vec = (‖b‖ • EuclideanSpace.single 0 1).ofLp
          rw [hy₀_vec]; ext r; simp [EuclideanSpace.single, Pi.single_apply, mul_ite]
        have hy₀_rect : (arnoldiRectH A b m).toEuclideanLin y₀ =
            ‖b‖ • EuclideanSpace.single 0 1 := by
          apply WithLp.ofLp_injective 2; ext i
          cases i using Fin.lastCases with
          | last =>
              change ((arnoldiRectH A b m) *ᵥ y₀.ofLp) (Fin.last m) = _
              simp [Matrix.mulVec, dotProduct, arnoldiRectH_apply_last, hsub0,
                EuclideanSpace.single]
          | cast s =>
              simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
                arnoldiRectH_apply_castSucc] using
                congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp s) hy₀_H
        have hy_rect_le := (Matrix.isLeastSquaresSol_fgmresCoeff (arnoldiRectH A b m) ‖b‖) y₀
        rw [hy₀_rect, sub_self, norm_zero] at hy_rect_le
        have hy_rect : (arnoldiRectH A b m).toEuclideanLin y =
            ‖b‖ • EuclideanSpace.single 0 1 :=
          sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hy_rect_le (norm_nonneg _)))
        have hy_H : (A.arnoldiH b m).toEuclideanLin y = ‖b‖ • EuclideanSpace.single 0 1 := by
          apply WithLp.ofLp_injective 2; ext s
          simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
            arnoldiRectH_apply_castSucc, EuclideanSpace.single] using
            congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v.ofLp s.castSucc) hy_rect
        have hAx_eq : A.toEuclideanLin x = b := by
          apply WithLp.ofLp_injective 2
          change A *ᵥ ((A.arnoldiQ b m) *ᵥ y.ofLp) = b.ofLp
          rw [Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec]
          have hy_H' : (A.arnoldiH b m) *ᵥ y.ofLp = ‖b‖ • Pi.single 0 1 := by
            simpa [Matrix.toEuclideanLin, EuclideanSpace.single] using
              congr_arg (WithLp.ofLp (p := 2)) hy_H
          have hq0 : (A.arnoldiQ b m) *ᵥ (Pi.single 0 1) = (A.arnoldiVec b 0).ofLp := by
            ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin m)]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hy_H', Matrix.mulVec_smul, hq0, Matrix.arnoldiVec_zero]
          simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb)]
        rw [hAx_eq, sub_self, norm_zero]; exact norm_nonneg _
      · have hlt : Module.End.krylovSubspace A.toEuclideanLin b m <
            Module.End.krylovSubspace A.toEuclideanLin b (m + 1) := by
          rcases A.arnoldi_step_dichotomy hm1 hdim with ⟨_, hlt, _⟩ | ⟨h0, _, _⟩
          · exact hlt
          · exact absurd h0 hsub0
        have hQ_succ_unit : (A.arnoldiQ b (m + 1)).IsUnitaryCols :=
          Matrix.isUnitaryCols_iff.mpr
            (A.conjTranspose_arnoldiQ_mul_self (A.finrank_krylovSubspace_succ_of_lt hdim hlt))
        have hfirst : (A.arnoldiQ b (m + 1)).firstCols = A.arnoldiQ b m := by
          ext i j; rw [Matrix.firstCols_apply, Matrix.arnoldiQ_castSucc]
        have hrect : A.IsRectArnoldi (A.arnoldiQ b (m + 1)) (arnoldiRectH A b m) := by
          rw [Matrix.isRectArnoldi_iff]
          exact ⟨hQ_succ_unit, isRectUpperHessenberg_arnoldiRectH A b m,
            by rw [hfirst]; exact mul_arnoldiQ_eq_arnoldiQ_mul_arnoldiRectH A b m⟩
        have hres0 : b - A.toEuclideanLin 0 =
            ‖b‖ • (A.arnoldiQ b (m + 1)).toEuclideanLin (EuclideanSpace.single 0 1) := by
          rw [map_zero, sub_zero]; apply WithLp.ofLp_injective 2; ext i
          have hq0 : ((A.arnoldiQ b (m + 1)).toEuclideanLin (EuclideanSpace.single 0 1)).ofLp i =
              (A.arnoldiVec b 0).ofLp i := by
            change ((A.arnoldiQ b (m + 1)) *ᵥ (EuclideanSpace.single 0 1).ofLp) i = _
            simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
          rw [WithLp.ofLp_smul, Pi.smul_apply, hq0, Matrix.arnoldiVec_zero, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq, ← mul_assoc,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_mul]
        have hopt := hrect.isFlexibleArnoldi.isLeast_norm_linearResidual_fgmresUpdate hres0
        have hfg : Matrix.fgmresUpdate (0 : EuclideanSpace ℝ I) (A.arnoldiQ b (m + 1)).firstCols
            (arnoldiRectH A b m) ‖b‖ = x := by simp [Matrix.fgmresUpdate_def, hfirst, x, y]
        rw [hfg, Matrix.linearResidual_def] at hopt
        rcases Submodule.starProjection_apply_mem W b with ⟨z, hz, hAz⟩
        rw [← A.span_arnoldiVec_eq_krylovSubspace hdim] at hz
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
        have hy' : (A.arnoldiQ b m).toEuclideanLin (WithLp.toLp 2 c) = z := by
          rw [arnoldiQ_toEuclideanLin_eq_sum]; exact hc
        have hle' := hopt.2 ⟨WithLp.toLp 2 c, rfl⟩
        dsimp only at hle'
        rw [zero_add, hfirst, hy', Matrix.linearResidual_def, hAz] at hle'
        exact hle'
    have hAx_proj := eq_starProjection_of_mem_of_norm_sub_le W b (A.toEuclideanLin x)
      (Submodule.mem_map_of_mem hx_mem) hle
    have hAgmres : A.toEuclideanLin (A.gmresIterate b 0 m) = W.starProjection b := by
      have hres := Matrix.gmresResidual_eq_sub_starProjection hA b 0 m
      simp only [map_zero, sub_zero] at hres
      simpa [sub_sub_cancel] using congr_arg (b - ·) hres
    have hdet := A.isUnit_iff_isUnit_det.mp hA
    apply WithLp.ofLp_injective 2
    have hAx_eq_g : A *ᵥ x.ofLp = A *ᵥ (A.gmresIterate b 0 m).ofLp := by
      simpa [Matrix.toEuclideanLin] using
        congr_arg (WithLp.ofLp (p := 2)) (hAx_proj.trans hAgmres.symm)
    calc x.ofLp = A⁻¹ *ᵥ (A *ᵥ x.ofLp) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ (A.gmresIterate b 0 m).ofLp) := by rw [hAx_eq_g]
      _ = (A.gmresIterate b 0 m).ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact coincidence between constructive Arnoldi polynomial extraction and `gmresInversePoly`
whenever `IsUnit A` and `Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = m`. -/
theorem arnoldiGmresPoly_eq_gmresInversePoly {A : Matrix I I ℝ} (hA : IsUnit A)
    {b : EuclideanSpace ℝ I} {m : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = m) :
    arnoldiGmresPoly A b m = gmresInversePoly A b m := by
  have hmem := Submodule.sub_mem _ (arnoldiGmresPoly_mem_degreeLT A b m)
    (gmresInversePoly_mem_degreeLT A b m)
  have hzero : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      (arnoldiGmresPoly A b m - gmresInversePoly A b m)) b = 0 := by
    rw [map_sub, LinearMap.sub_apply, aeval_arnoldiGmresPoly_eq_gmresIterate hA hdim,
      aeval_toEuclideanLin_gmresInversePoly hA b m, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mem_degreeLT_of_finrank_eq hdim hmem hzero)

end ArnoldiExtraction

/-! ### 2. Rank-Revealing QR Harmonic Ritz Extraction & Breakdown Stability -/

section CPQRHarmonicRitz

/-- For invertible `A : Matrix (Fin n) (Fin n) ℝ`, `A * Matrix.krylovMatrix A b.ofLp m` has rank
equal to `Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m)`. -/
theorem rank_mul_krylovMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    (A * Matrix.krylovMatrix A b.ofLp m).rank =
      Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) := by
  let K := Matrix.krylovMatrix A b.ofLp m
  rw [Matrix.rank_mul_eq_right_of_isUnit_det A K (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.rank, Matrix.range_mulVecLin_krylovMatrix]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hinter : e.toLinearMap ∘ₗ A.mulVecLin = A.toEuclideanLin ∘ₗ e.toLinearMap := by
    ext v i; simp [e, Matrix.toEuclideanLin]
  have hmap : (Module.End.krylovSubspace A.mulVecLin b.ofLp m).map e.toLinearMap =
      Module.End.krylovSubspace A.toEuclideanLin b m := by
    rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
    congr 1; ext x
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
    · induction j with
      | zero => rfl
      | succ j ih =>
          have ih' := ih (Nat.lt_of_succ_lt hj)
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih']
          exact (LinearMap.congr_fun hinter ((A.mulVecLin ^ j) b.ofLp)).symm
    · induction j with
      | zero => rfl
      | succ j ih =>
          have ih' := ih (Nat.lt_of_succ_lt hj)
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih']
          exact LinearMap.congr_fun hinter ((A.mulVecLin ^ j) b.ofLp)
  rw [← hmap]; exact (LinearEquiv.finrank_map_eq e _).symm

/-- **Rank-revealing CPQR factorization of the Krylov image matrix**: for invertible
`A : Matrix (Fin n) (Fin n) ℝ`, `M := A * Matrix.krylovMatrix A b.ofLp m` admits a column-pivoted
QR factorization `M * π⁻¹.permMatrix ℝ = Q * R` revealing
`r := Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m)` with strictly positive
leading `r` diagonal entries, invertible `r × r` upper-triangular block, and rows `≥ r` zero. -/
theorem exists_cpqr_krylovImage {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    let M := A * Matrix.krylovMatrix A b.ofLp m
    let r := Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m)
    ∃ hr_h : r ≤ n, ∃ hr_w : r ≤ m,
      ∃ Q ∈ Matrix.unitaryGroup (Fin n) ℝ, ∃ R : Matrix (Fin n) (Fin m) ℝ,
      ∃ π : Equiv.Perm (Fin m),
        R.IsUpperTrapezoidal ∧
        (∀ i : Fin n, r ≤ (i : ℕ) → ∀ j : Fin m, R i j = 0) ∧
        (∀ i : Fin r, 0 < R (Fin.castLE hr_h i) (Fin.castLE hr_w i)) ∧
        IsUnit (R.submatrix (Fin.castLE hr_h) (Fin.castLE hr_w)) ∧
        M * π⁻¹.permMatrix ℝ = (Q : Matrix (Fin n) (Fin n) ℝ) * R := by
  intro M r
  have hrank : M.rank = r := rank_mul_krylovMatrix hA b m
  obtain ⟨Q, hQ, R, π₀, hR_trap, hR_zero, hR_pos, hR_unit, hfac⟩ :=
    Matrix.exists_cpqr_factorization M
  have hr_h : r ≤ n := hrank ▸ M.rank_le_height
  have hr_w : r ≤ m := hrank ▸ M.rank_le_width
  refine ⟨hr_h, hr_w, Q, hQ, R, π₀⁻¹, hR_trap, ?_, ?_, ?_, ?_⟩
  · intro i hi j; exact hR_zero i (hrank.symm ▸ hi) j
  · intro i; simpa [Fin.castLE] using hR_pos ⟨i.1, hrank.symm ▸ i.2⟩
  · refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    have hdet_eq : (R.submatrix (Fin.castLE hr_h) (Fin.castLE hr_w)).det =
        ((R.submatrix (Fin.castLE M.rank_le_height) (Fin.castLE M.rank_le_width)).reindex
          (Fin.castOrderIso hrank).toEquiv (Fin.castOrderIso hrank).toEquiv).det := by congr 1
    rw [hdet_eq, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  · rw [inv_inv]
    calc M * π₀.permMatrix ℝ = ((Q : Matrix (Fin n) (Fin n) ℝ) * R * (π₀.permMatrix ℝ)ᴴ) *
          π₀.permMatrix ℝ := by rw [← hfac]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ) * R * ((π₀.permMatrix ℝ)ᴴ * π₀.permMatrix ℝ) := by
          rw [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ) * R := by
          rw [Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one]

section Complexification

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma le_krylovBreakdownIdx_iff_linearIndependent {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    k ≤ A.krylovBreakdownIdx b ↔
      LinearIndependent 𝕜 (fun j : Fin k ↦ (A.toEuclideanLin ^ (j : ℕ)) b) := by
  rw [← A.finrank_krylovSubspace_eq_iff_linearIndependent b k]
  constructor
  · intro hk; exact A.krylovSubspace_finrank_eq_of_le b hk
  · intro hdim
    have hle : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin b k) ≤
        A.krylovBreakdownIdx b := by
      rw [Matrix.krylovBreakdownIdx_def]
      refine Submodule.finrank_mono ?_
      rw [Module.End.krylovSubspace_def, Module.End.krylovSubmodule_def, Submodule.span_le]
      rintro y ⟨j, _, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    omega

private lemma isUnit_map_ofReal {A : Matrix I I ℝ} (hA : IsUnit A) :
    IsUnit (A.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
  rw [show (A.map Complex.ofReal).det = Complex.ofRealHom A.det from
    (RingHom.map_det Complex.ofRealHom A).symm]
  exact hA.map Complex.ofRealHom

private lemma pow_complexify (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    (((A.map Complex.ofReal).toEuclideanLin : Module.End ℂ (EuclideanSpace ℂ I)) ^ k)
      (WithLp.toLp 2 (Complex.ofReal ∘ b.ofLp)) =
      WithLp.toLp 2 (Complex.ofReal ∘ ((A.toEuclideanLin ^ k) b).ofLp) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      apply WithLp.ofLp_injective 2; ext i
      change ∑ j : I, (A.map Complex.ofReal) i j *
          Complex.ofReal (((A.toEuclideanLin ^ k) b).ofLp j) =
        Complex.ofReal (∑ j : I, A i j * ((A.toEuclideanLin ^ k) b).ofLp j)
      simp [Complex.ofReal_sum, Complex.ofReal_mul]

private lemma krylovBreakdownIdx_complexify (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    (A.map Complex.ofReal).krylovBreakdownIdx (WithLp.toLp 2 (Complex.ofReal ∘ b.ofLp)) =
      A.krylovBreakdownIdx b := by
  let AC := A.map Complex.ofReal
  let bC := WithLp.toLp 2 (Complex.ofReal ∘ b.ofLp)
  apply le_antisymm
  · by_contra hgt
    have hliC := (le_krylovBreakdownIdx_iff_linearIndependent AC bC _).mp (Nat.lt_of_not_ge hgt)
    have hliR : LinearIndependent ℝ
        (fun j : Fin (A.krylovBreakdownIdx b + 1) ↦ (A.toEuclideanLin ^ (j : ℕ)) b) := by
      rw [linearIndependent_iff']
      intro s c hc j hj
      have hcC : ∑ r ∈ s, (c r : ℂ) • (AC.toEuclideanLin ^ (r : ℕ)) bC = 0 := by
        apply WithLp.ofLp_injective 2; ext i
        have hci := congr_arg (fun v : EuclideanSpace ℝ I ↦ Complex.ofReal (v.ofLp i)) hc
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Complex.ofReal_zero] at hci
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
        have hpw : ∀ r : Fin (A.krylovBreakdownIdx b + 1),
            ((AC.toEuclideanLin ^ (r : ℕ)) bC).ofLp i =
              Complex.ofReal (((A.toEuclideanLin ^ (r : ℕ)) b).ofLp i) :=
          fun r ↦ congr_arg (fun v : EuclideanSpace ℂ I ↦ v.ofLp i) (pow_complexify A b r.1)
        simp_rw [hpw, ← Complex.ofReal_mul, ← Complex.ofReal_sum]; exact hci
      exact Complex.ofReal_eq_zero.mp
        (linearIndependent_iff'.mp hliC s (fun r ↦ (c r : ℂ)) hcC j hj)
    have hle := (le_krylovBreakdownIdx_iff_linearIndependent A b _).mpr hliR; omega
  · by_contra hgt
    have hliR := (le_krylovBreakdownIdx_iff_linearIndependent A b _).mp (Nat.lt_of_not_ge hgt)
    have hliC : LinearIndependent ℂ
        (fun j : Fin (AC.krylovBreakdownIdx bC + 1) ↦ (AC.toEuclideanLin ^ (j : ℕ)) bC) := by
      rw [linearIndependent_iff']
      intro s c hc j hj
      have hpw : ∀ r : Fin (AC.krylovBreakdownIdx bC + 1),
          ((AC.toEuclideanLin ^ (r : ℕ)) bC).ofLp =
            Complex.ofReal ∘ ((A.toEuclideanLin ^ (r : ℕ)) b).ofLp :=
        fun r ↦ congr_arg (WithLp.ofLp (p := 2)) (pow_complexify A b r.1)
      have hre : ∑ r ∈ s, (c r).re • (A.toEuclideanLin ^ (r : ℕ)) b = 0 := by
        apply WithLp.ofLp_injective 2; ext i
        have hci := congr_arg (fun v : EuclideanSpace ℂ I ↦ (v.ofLp i).re) hc
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_re] at hci
        simpa [hpw, Complex.mul_re] using hci
      have him : ∑ r ∈ s, (c r).im • (A.toEuclideanLin ^ (r : ℕ)) b = 0 := by
        apply WithLp.ofLp_injective 2; ext i
        have hci := congr_arg (fun v : EuclideanSpace ℂ I ↦ (v.ofLp i).im) hc
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_im] at hci
        simpa [hpw, Complex.mul_im] using hci
      exact Complex.ext (linearIndependent_iff'.mp hliR s (fun r ↦ (c r).re) hre j hj)
        (linearIndependent_iff'.mp hliR s (fun r ↦ (c r).im) him j hj)
    have hle := (le_krylovBreakdownIdx_iff_linearIndependent AC bC _).mpr hliC; omega

/-- **Complexification bridge to harmonic Ritz nodal factorization**: for invertible `A`,
complexifying `(A, b)` connects `Matrix.gmresPoly` and `Matrix.gmresHarmonicRitzValues` via
`Polynomial.nodalResidualPoly`, with root count bounded by `m` and (after Krylov-grade
truncation `r := min m (A.krylovBreakdownIdx b)`) bounded by `min m (A.krylovBreakdownIdx b)`
while realizing the exact same GMRES iterate `AC.gmresIterate bC 0 m`. -/
theorem gmresPoly_complexify_eq_nodalResidualPoly {A : Matrix I I ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    let AC : Matrix I I ℂ := A.map Complex.ofReal
    let bC : EuclideanSpace ℂ I := WithLp.toLp 2 (Complex.ofReal ∘ b.ofLp)
    let r : ℕ := min m (A.krylovBreakdownIdx b)
    AC.gmresPoly bC 0 m = Polynomial.nodalResidualPoly (AC.gmresHarmonicRitzValues bC 0 m) ∧
      (AC.gmresHarmonicRitzValues bC 0 m).card ≤ m ∧
      AC.gmresPoly bC 0 r = Polynomial.nodalResidualPoly (AC.gmresHarmonicRitzValues bC 0 r) ∧
      (AC.gmresHarmonicRitzValues bC 0 r).card ≤ min m (A.krylovBreakdownIdx b) ∧
      AC.gmresIterate bC 0 r = AC.gmresIterate bC 0 m := by
  have hAC := isUnit_map_ofReal hA
  let AC := A.map Complex.ofReal
  let bC := WithLp.toLp 2 (Complex.ofReal ∘ b.ofLp)
  let r := min m (A.krylovBreakdownIdx b)
  have hcard_le : ∀ k : ℕ, (AC.gmresHarmonicRitzValues bC 0 k).card ≤ k := fun k ↦ by
    have hmem := Polynomial.mem_residualPolySet_iff.mp
      (AC.gmresPoly_mem_residualPolySet hAC bC 0 k)
    rw [Matrix.gmresHarmonicRitzValues_def]
    exact (Polynomial.card_roots' _).trans
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hmem.1))
  have hit : AC.gmresIterate bC 0 r = AC.gmresIterate bC 0 m := by
    rcases le_total m (A.krylovBreakdownIdx b) with hm | hm
    · simp [r, min_eq_left hm]
    · have hr_eq : r = A.krylovBreakdownIdx b := min_eq_right hm
      have hdC : AC.krylovBreakdownIdx bC = A.krylovBreakdownIdx b :=
        krylovBreakdownIdx_complexify A b
      have hz1 : AC.gmresResidual bC 0 r = 0 :=
        AC.gmresResidual_eq_zero_of_krylovBreakdownIdx_le hAC bC 0
          (by simpa [hr_eq] using hdC.le)
      have hz2 : AC.gmresResidual bC 0 m = 0 :=
        AC.gmresResidual_eq_zero_of_krylovBreakdownIdx_le hAC bC 0
          (by simpa using hdC.le.trans hm)
      rw [Matrix.gmresResidual_def] at hz1 hz2
      have hAx : AC.toEuclideanLin (AC.gmresIterate bC 0 r) =
          AC.toEuclideanLin (AC.gmresIterate bC 0 m) :=
        (sub_eq_zero.mp hz1).symm.trans (sub_eq_zero.mp hz2)
      have hdet := AC.isUnit_iff_isUnit_det.mp hAC
      apply WithLp.ofLp_injective 2
      have h1 : AC *ᵥ (AC.gmresIterate bC 0 r).ofLp = AC *ᵥ (AC.gmresIterate bC 0 m).ofLp := by
        simpa [Matrix.toEuclideanLin] using congr_arg (WithLp.ofLp (p := 2)) hAx
      calc (AC.gmresIterate bC 0 r).ofLp = AC⁻¹ *ᵥ (AC *ᵥ (AC.gmresIterate bC 0 r).ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = AC⁻¹ *ᵥ (AC *ᵥ (AC.gmresIterate bC 0 m).ofLp) := by rw [h1]
        _ = (AC.gmresIterate bC 0 m).ofLp := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact ⟨AC.gmresPoly_eq_nodalResidualPoly_gmresHarmonicRitzValues hAC bC 0 m,
    hcard_le m, AC.gmresPoly_eq_nodalResidualPoly_gmresHarmonicRitzValues hAC bC 0 r,
    hcard_le r, hit⟩

end Complexification

private lemma isUnit_smul_one_fin {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ), by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]⟩

private lemma aeval_smul_one_eq {I : Type*} [Fintype I] [DecidableEq I]
    (c : ℝ) (q : ℝ[X]) :
    aeval ((c • (1 : Matrix I I ℝ)).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ I)) q = q.eval c • 1 := by
  have hX : (c • (1 : Matrix I I ℝ)).toEuclideanLin = c • 1 := by
    ext v i; simp [Matrix.toEuclideanLin]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval_add, add_smul]
  | monomial n a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, eval_monomial, hX,
        smul_pow, one_pow, smul_mul_smul_comm, mul_one]

private lemma mgsRes_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (q : Fin j → E) (k : Fin (j + 1)) : InnerProductSpace.mgsRes ℝ q 0 k = 0 := by
  induction k using Fin.inductionOn with
  | zero => simp [InnerProductSpace.mgsRes_zero]
  | succ i ih => rw [InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def, ih]; simp

private lemma mgsCoeff_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (q : Fin j → E) (i : Fin j) : InnerProductSpace.mgsCoeff ℝ q 0 i = 0 := by
  rw [InnerProductSpace.mgsCoeff_def, mgsRes_zero_right, inner_zero_right]

private lemma mgsFinalRes_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (q : Fin j → E) : InnerProductSpace.mgsFinalRes ℝ q 0 = 0 := by
  rw [InnerProductSpace.mgsFinalRes_def]; exact mgsRes_zero_right q (Fin.last j)

private lemma arnoldi_smul_one_data {n : ℕ} (c : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (hb : b ≠ 0) :
    let A : Matrix (Fin n) (Fin n) ℝ := c • 1
    A.arnoldiSubdiag b 0 = 0 ∧
      (∀ r : ℕ, 1 ≤ r → A.arnoldiVec b r = 0) ∧
      (∀ r : ℕ, 1 ≤ r → A.arnoldiColCoeff b r = 0) ∧
      (∀ r : ℕ, 1 ≤ r → A.arnoldiSubdiag b r = 0) ∧
      A.arnoldiColCoeff b 0 0 = c := by
  let A : Matrix (Fin n) (Fin n) ℝ := c • 1
  have hq0_norm : ‖A.arnoldiVec b 0‖ = 1 := by
    rw [Matrix.arnoldiVec_zero, norm_smul, norm_inv, RCLike.ofReal_real_eq_id, id_eq,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have hAq0 : A.toEuclideanLin (A.arnoldiVec b 0) = c • A.arnoldiVec b 0 := by
    apply WithLp.ofLp_injective 2; ext i; simp [A, Matrix.toEuclideanLin]; ring
  have hcol0 : A.arnoldiColCoeff b 0 0 = c := by
    rw [Matrix.arnoldiColCoeff_apply, InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal
      (fun a b hab ↦ absurd (Fin.ext (by omega)) hab)]
    rw [Fin.val_zero, hAq0, inner_smul_right, real_inner_self_eq_norm_sq, hq0_norm,
      one_pow, mul_one]
  have hres0 : A.arnoldiRes b 0 = 0 := by
    rw [Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
    simp only [Fin.val_zero, ← Matrix.arnoldiColCoeff_apply]
    rw [hAq0, hcol0, sub_self]
  have hsub0 : A.arnoldiSubdiag b 0 = 0 := by rw [Matrix.arnoldiSubdiag_def, hres0, norm_zero]
  have hvec : ∀ r : ℕ, 1 ≤ r → A.arnoldiVec b r = 0 := fun r hr ↦ by
    induction r with
    | zero => omega
    | succ k ih =>
        rw [Matrix.arnoldiVec_succ]
        rcases k with _ | k'
        · simp [hres0]
        · have hresk : A.arnoldiRes b (k' + 1) = 0 := by
            rw [Matrix.arnoldiRes_def, ih (by omega), map_zero, mgsFinalRes_zero_right]
          simp [hresk]
  exact ⟨hsub0, hvec, fun r hr ↦ by
      ext s
      rw [Matrix.arnoldiColCoeff_apply, hvec r hr, map_zero, mgsCoeff_zero_right, Pi.zero_apply],
    fun r hr ↦ by
      rw [Matrix.arnoldiSubdiag_def, Matrix.arnoldiRes_def, hvec r hr, map_zero,
        mgsFinalRes_zero_right, norm_zero], hcol0⟩

private lemma fgmresCoeff_single_top_left {m : ℕ} (hm : 1 ≤ m)
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    {c β : ℝ} (hc : c ≠ 0) (hH : ∀ i j, H i j = if i.1 = 0 ∧ j.1 = 0 then c else 0) :
    Matrix.fgmresCoeff H β ⟨0, hm⟩ = c⁻¹ * β ∧
      ∀ r : Fin m, r ≠ ⟨0, hm⟩ → Matrix.fgmresCoeff H β r = 0 := by
  let yOpt : EuclideanSpace ℝ (Fin m) := (c⁻¹ * β) • EuclideanSpace.single ⟨0, hm⟩ 1
  have hyOpt_H : H.toEuclideanLin yOpt = β • EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext i
    change (H *ᵥ yOpt.ofLp) i = (β • EuclideanSpace.single 0 1).ofLp i
    rw [Matrix.mulVec, dotProduct]; simp_rw [hH]
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [yOpt, EuclideanSpace.single, mul_inv_cancel_left₀ hc]
      · intro j _ hj; simp [Fin.ext_iff.not.mp hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi0 : i ≠ 0 := fun h ↦ hipos.ne' (by simp [h])
      simp [hipos.ne', EuclideanSpace.single, hi0]
  have hy_ls : H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) yOpt := by
    rw [Matrix.isLeastSquaresSol_iff]; intro z; rw [hyOpt_H, sub_self, norm_zero]
    exact norm_nonneg _
  let y := Matrix.fgmresCoeff H β
  have hy_eq : H.toEuclideanLin y = β • EuclideanSpace.single 0 1 := by
    have hle := (Matrix.isLeastSquaresSol_fgmresCoeff H β) yOpt
    rw [hyOpt_H, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hy0 : y ⟨0, hm⟩ = c⁻¹ * β := by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v.ofLp 0) hy_eq
    have hsum : (H *ᵥ y.ofLp) 0 = c * y ⟨0, hm⟩ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hm⟩]
      · rw [hH 0 ⟨0, hm⟩]; simp
      · intro j _ hj; rw [hH 0 j]; simp [Fin.ext_iff.not.mp hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsingle0 : (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    change (H *ᵥ y.ofLp) 0 = _ at h0
    rw [hsum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsingle0, mul_one] at h0
    calc y ⟨0, hm⟩ = c⁻¹ * (c * y ⟨0, hm⟩) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = c⁻¹ * β := by rw [h0]
  have hy_norm_le := pow_le_pow_left₀ (norm_nonneg y) (Matrix.norm_fgmresCoeff_le hy_ls) 2
  have hyOpt_sq : ‖yOpt‖ ^ 2 = (y ⟨0, hm⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [yOpt, EuclideanSpace.single, hy0, mul_pow]
    · intro j _ hj; simp [yOpt, EuclideanSpace.single, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hy_sq : ‖y‖ ^ 2 = ∑ r : Fin m, (y r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun r _ ↦ by simp [sq_abs]
  refine ⟨hy0, fun r hr ↦ ?_⟩
  have hsum_eq : ∑ j : Fin m, (y j) ^ 2 =
      (y ⟨0, hm⟩) ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, (y j) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (y j) ^ 2) (Finset.mem_univ _)).symm
  rw [hy_sq, hyOpt_sq, hsum_eq] at hy_norm_le
  have htail : ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, (y j) ^ 2 ≤ 0 := by linarith
  have hnonneg : ∀ j ∈ Finset.univ.erase ⟨0, hm⟩, 0 ≤ (y j) ^ 2 := fun _ _ ↦ sq_nonneg _
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    (le_antisymm htail (Finset.sum_nonneg hnonneg)) r
    (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩))

private lemma degreeLT_one_eq_C {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ 1) :
    q = C (q.coeff 0) := by
  rw [Polynomial.mem_degreeLT] at hq
  ext k; rcases k with _ | k
  · simp
  · simp only [coeff_C_succ]
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hq.trans_le (WithBot.coe_le_coe.mpr (Nat.succ_pos k)))

/-- **Scaled-identity breakdown stability (`paper.tex:329`)**: for `A = c • 1` (`c ≠ 0`, `b ≠ 0`,
`1 ≤ m`), the Krylov image matrix `M := A * Matrix.krylovMatrix A b.ofLp m` has `M.rank = 1`;
CPQR reveals rank `1` by zeroing rows `≥ 1` of `R`; `1 - X * arnoldiGmresPoly A b m =
newtonResidualPoly [c]` holds for all `m ≥ 1`; `1 - X * gmresInversePoly A b M.rank =
newtonResidualPoly [c]`; and `newtonResidualPoly [c]` divides `1 - X * gmresInversePoly A b m`. -/
theorem scaled_identity_cpqr_stability {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    let A : Matrix (Fin n) (Fin n) ℝ := c • 1
    let M : Matrix (Fin n) (Fin m) ℝ := A * Matrix.krylovMatrix A b.ofLp m
    IsUnit A ∧
      A.krylovBreakdownIdx b = 1 ∧
      M.rank = 1 ∧
      (∃ Q ∈ Matrix.unitaryGroup (Fin n) ℝ, ∃ R : Matrix (Fin n) (Fin m) ℝ,
        ∃ π : Equiv.Perm (Fin m),
          R.IsUpperTrapezoidal ∧
          (∀ i : Fin n, 1 ≤ (i : ℕ) → ∀ j : Fin m, R i j = 0) ∧
          (∃ h1n : 1 ≤ n, ∃ h1m : 1 ≤ m, 0 < R ⟨0, h1n⟩ ⟨0, h1m⟩) ∧
          M * π⁻¹.permMatrix ℝ = (Q : Matrix (Fin n) (Fin n) ℝ) * R) ∧
      1 - X * arnoldiGmresPoly A b m = newtonResidualPoly [c] ∧
      1 - X * gmresInversePoly A b M.rank = newtonResidualPoly [c] ∧
      (1 - X * gmresInversePoly A b m).IsRoot c ∧
      newtonResidualPoly [c] ∣ (1 - X * gmresInversePoly A b m) := by
  intro A M
  have hA : IsUnit A := isUnit_smul_one_fin hc
  have hsub_mod : Module.End.krylovSubmodule A.toEuclideanLin b = ℝ ∙ b := by
    apply le_antisymm
    · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hpow : (A.toEuclideanLin ^ k) b = (c ^ k) • b := by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
            have hAb : A.toEuclideanLin b = c • b := by
              apply WithLp.ofLp_injective 2; ext i; simp [A, Matrix.toEuclideanLin]
            rw [hAb, smul_smul, pow_succ', mul_comm c (c ^ k)]
      change (A.toEuclideanLin ^ k) b ∈ ℝ ∙ b
      rw [hpow]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
    · rw [Submodule.span_singleton_le_iff_mem]; exact Module.End.mem_krylovSubmodule_self _ _
  have hgrade : A.krylovBreakdownIdx b = 1 := by
    rw [Matrix.krylovBreakdownIdx_def, hsub_mod, finrank_span_singleton hb]
  have hdim_m : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b m) = 1 := by
    rw [A.krylovSubspace_eq_krylovSubmodule_of_le b (hgrade ▸ hm), ← Matrix.krylovBreakdownIdx_def]
    exact hgrade
  have hrank : M.rank = 1 := by rw [rank_mul_krylovMatrix hA b m, hdim_m]
  have hcpqr : ∃ Q ∈ Matrix.unitaryGroup (Fin n) ℝ, ∃ R : Matrix (Fin n) (Fin m) ℝ,
      ∃ π : Equiv.Perm (Fin m),
        R.IsUpperTrapezoidal ∧
        (∀ i : Fin n, 1 ≤ (i : ℕ) → ∀ j : Fin m, R i j = 0) ∧
        (∃ h1n : 1 ≤ n, ∃ h1m : 1 ≤ m, 0 < R ⟨0, h1n⟩ ⟨0, h1m⟩) ∧
        M * π⁻¹.permMatrix ℝ = (Q : Matrix (Fin n) (Fin n) ℝ) * R := by
    obtain ⟨hr_h, hr_w, Q, hQ, R, π, htrap, hzero, hpos, _, hfac⟩ :=
      exists_cpqr_krylovImage hA b m
    refine ⟨Q, hQ, R, π, htrap, ?_, ⟨hdim_m ▸ hr_h, hdim_m ▸ hr_w, ?_⟩, hfac⟩
    · intro i hi j; exact hzero i (hdim_m.symm ▸ hi) j
    · simpa [Fin.castLE] using hpos ⟨0, by omega⟩
  have harnoldi : 1 - X * arnoldiGmresPoly A b m = newtonResidualPoly [c] := by
    obtain ⟨hsub0, _, hcolr, hsubr, hcol0⟩ := arnoldi_smul_one_data c b hb
    have hH_entry : ∀ (i : Fin (m + 1)) (j : Fin m),
        arnoldiRectH A b m i j = if i.1 = 0 ∧ j.1 = 0 then c else 0 := by
      intro i j
      cases i using Fin.lastCases with
      | last =>
          rw [arnoldiRectH_apply_last]
          have hm0 : (Fin.last m : Fin (m + 1)).1 ≠ 0 := by simp; omega
          simp only [hm0, false_and, ↓reduceIte]
          by_cases hcm : (j : ℕ) + 1 = m
          · simp only [hcm, ↓reduceIte]
            rcases Nat.eq_zero_or_pos (m - 1) with hm1 | hm1
            · rw [hm1, hsub0]
            · exact hsubr (m - 1) hm1
          · simp [hcm]
      | cast s =>
          rw [arnoldiRectH_apply_castSucc, Matrix.arnoldiH_apply]
          by_cases hsc : s.1 ≤ j.1
          · simp only [hsc, ↓reduceDIte]
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
            · have hs0 : s.1 = 0 := by omega
              obtain rfl : j = ⟨0, hm⟩ := Fin.ext hj0
              obtain rfl : s = ⟨0, hm⟩ := Fin.ext hs0
              exact hcol0
            · have hz : A.arnoldiColCoeff b j.1 ⟨s.1, Nat.lt_succ_of_le hsc⟩ = 0 := by
                rw [hcolr j.1 hjpos]; rfl
              simp only [hjpos.ne', and_false, ↓reduceIte]; exact hz
          · simp only [hsc, ↓reduceDIte]
            by_cases hsj : s.1 = j.1 + 1
            · simp only [hsj, ↓reduceIte, Fin.val_castSucc]
              rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
              · rw [hj0, hsub0]; simp
              · rw [hsubr j.1 hjpos]; simp [hjpos.ne']
            · simp only [hsj, ↓reduceIte, Fin.val_castSucc]
              simp [show ¬ (s.1 = 0 ∧ j.1 = 0) by omega]
    obtain ⟨hy0, hy_rest⟩ := fgmresCoeff_single_top_left hm hc hH_entry
    have hpoly : arnoldiGmresPoly A b m = C c⁻¹ := by
      rw [arnoldiGmresPoly_def, Finset.sum_eq_single ⟨0, hm⟩]
      · change C (Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖ ⟨0, hm⟩) *
            arnoldiBasisPoly A b 0 = C c⁻¹
        rw [arnoldiBasisPoly_zero, hy0, ← map_mul, mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), mul_one]
      · intro r _ hr
        change C (Matrix.fgmresCoeff (arnoldiRectH A b m) ‖b‖ r) * arnoldiBasisPoly A b r.1 = 0
        rw [hy_rest r hr, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpoly, newtonResidualPoly_cons, newtonResidualPoly_nil, mul_one, mul_comm X (C c⁻¹)]
  have heval_c : ∀ k : ℕ, 1 ≤ k → (gmresInversePoly A b k).eval c = c⁻¹ := fun k hk ↦ by
    have hres0 := sub_toEuclideanLin_gmresInversePoly_eq_zero_of_smul_one hc hk b
    have haeval : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n)))
        (gmresInversePoly A b k)) b = ((gmresInversePoly A b k).eval c) • b := by
      rw [aeval_smul_one_eq c, LinearMap.smul_apply, one_apply_eq_self]
    have h2 : A.toEuclideanLin (((gmresInversePoly A b k).eval c) • b) =
        (c * (gmresInversePoly A b k).eval c) • b := by
      apply WithLp.ofLp_injective 2; ext i; simp [A, Matrix.toEuclideanLin]; ring
    have hzero : (1 - c * (gmresInversePoly A b k).eval c) • b = 0 := by
      rw [sub_smul, one_smul, ← h2, ← haeval]; exact hres0
    have hval := (smul_eq_zero.mp hzero).resolve_right hb
    calc (gmresInversePoly A b k).eval c = c⁻¹ * (c * (gmresInversePoly A b k).eval c) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = c⁻¹ := by rw [← sub_eq_zero.mp hval, mul_one]
  have hgmres1 : 1 - X * gmresInversePoly A b M.rank = newtonResidualPoly [c] := by
    rw [hrank]
    have hq_C := degreeLT_one_eq_C (gmresInversePoly_mem_degreeLT A b 1)
    have hcoeff : (gmresInversePoly A b 1).coeff 0 = c⁻¹ := by
      have hev := heval_c 1 le_rfl; rw [hq_C, eval_C] at hev; exact hev
    rw [hq_C, hcoeff, newtonResidualPoly_cons, newtonResidualPoly_nil, mul_one, mul_comm X (C c⁻¹)]
  have hroot : (1 - X * gmresInversePoly A b m).IsRoot c := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, heval_c m hm, mul_inv_cancel₀ hc, sub_self]
  have hdvd : newtonResidualPoly [c] ∣ (1 - X * gmresInversePoly A b m) := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hnewt : newtonResidualPoly [c] = C (-c⁻¹) * (X - C c) := by
      rw [newtonResidualPoly_cons, newtonResidualPoly_nil, mul_one, map_neg, neg_mul, mul_sub,
        neg_sub, ← map_mul, inv_mul_cancel₀ hc, map_one]
    refine ⟨C (-c) * q, ?_⟩
    rw [hnewt, hq]
    calc (X - C c) * q = (C (-c⁻¹) * C (-c)) * (X - C c) * q := by
          rw [← map_mul, neg_mul_neg, inv_mul_cancel₀ hc, map_one, one_mul]
      _ = C (-c⁻¹) * (X - C c) * (C (-c) * q) := by ring
  exact ⟨hA, hgrade, hrank, hcpqr, harnoldi, hgmres1, hroot, hdvd⟩

end CPQRHarmonicRitz

/-! ### 3. Stochastic Random RHS Sampling -/

section RandomRHSSampling

/-- Rademacher sign vector `s ↦ (±1)ᵢ` in `EuclideanSpace ℝ I`. -/
def rademacherVec {I : Type*} (s : I → Bool) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ if s i then (1 : ℝ) else -1)

theorem rademacherVec_def {I : Type*} (s : I → Bool) :
    rademacherVec s = WithLp.toLp 2 (fun i ↦ if s i then (1 : ℝ) else -1) := by rfl

@[simp, grind =]
theorem ofLp_rademacherVec {I : Type*} (s : I → Bool) (i : I) :
    (rademacherVec s).ofLp i = if s i then (1 : ℝ) else -1 := by rfl

/-- Uniform probability mass function over sign vectors `I → Bool`. -/
noncomputable def uniformSignPMF (I : Type*) [Fintype I] [DecidableEq I] : PMF (I → Bool) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

@[simp, grind =]
theorem uniformSignPMF_apply (I : Type*) [Fintype I] [DecidableEq I] (s : I → Bool) :
    uniformSignPMF I s = (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ := by
  rw [uniformSignPMF, PMF.ofFintype_apply]

/-- Uniform Rademacher distribution over `EuclideanSpace ℝ I` with entries in `{±1}`. -/
noncomputable def rademacherVecPMF (I : Type*) [Fintype I] [DecidableEq I] :
    PMF (EuclideanSpace ℝ I) :=
  (uniformSignPMF I).map rademacherVec

/-- Setup-time randomized GMRES polynomial distribution obtained by pushing a right-hand side
distribution `D_gen` through `gmresInversePoly A · m`. -/
noncomputable def randomGmresPoly {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (D_gen : PMF (EuclideanSpace ℝ I)) (m : ℕ) : PMF ℝ[X] :=
  D_gen.map fun b ↦ gmresInversePoly A b m

/-- Probability that `gmresInversePoly A b_gen m` (`b_gen ~ D_gen`) passes
`AutoTruncatePasses A · b_test α_trunc` on an independent test RHS `b_test ~ D_test`. -/
noncomputable def autoTruncatePassProb {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (D_gen D_test : PMF (EuclideanSpace ℝ I)) (m : ℕ) (α_trunc : ℝ) :
    ℝ≥0∞ := by
  classical
  exact (D_gen.bind fun b_gen ↦
    D_test.map fun b_test ↦
      decide (AutoTruncatePasses A (gmresInversePoly A b_gen m) b_test α_trunc)) true

private lemma autoTruncatePassProb_eq_one_of_forall {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (D_gen D_test : PMF (EuclideanSpace ℝ I)) (m : ℕ) (α_trunc : ℝ)
    (hpass : ∀ b_gen ∈ D_gen.support, ∀ b_test ∈ D_test.support,
      AutoTruncatePasses A (gmresInversePoly A b_gen m) b_test α_trunc) :
    autoTruncatePassProb A D_gen D_test m α_trunc = 1 := by
  classical
  rw [autoTruncatePassProb, PMF.bind_apply]
  have hinner : ∀ b_gen ∈ D_gen.support,
      (D_test.map fun b_test ↦
        decide (AutoTruncatePasses A (gmresInversePoly A b_gen m) b_test α_trunc)) true = 1 := by
    intro b_gen hb_gen; rw [PMF.map_apply]
    rw [tsum_congr (fun b_test ↦ by
      by_cases hmem : b_test ∈ D_test.support
      · split_ifs with hdec
        · rfl
        · rw [eq_comm, decide_eq_true_eq] at hdec
          exact absurd (hpass b_gen hb_gen b_test hmem) hdec
      · simp only [PMF.mem_support_iff, not_not] at hmem; simp [hmem]), D_test.tsum_coe]
  calc (∑' b_gen, D_gen b_gen *
        (D_test.map fun b_test ↦
          decide (AutoTruncatePasses A (gmresInversePoly A b_gen m) b_test α_trunc)) true)
      = ∑' b_gen, D_gen b_gen := by
          refine tsum_congr fun b_gen ↦ ?_
          by_cases hmem : b_gen ∈ D_gen.support
          · rw [hinner b_gen hmem, mul_one]
          · simp only [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
    _ = 1 := D_gen.tsum_coe

/-- **Exact cyclic setup pass theorem**: if `IsUnit A`, `Fintype.card I ≤ m`, `0 ≤ α_trunc`, and
every setup RHS `b ∈ D_gen.support` is cyclic for `A.toEuclideanLin`, then
`autoTruncatePassProb A D_gen D_test m α_trunc = 1` for ANY test distribution `D_test`. -/
theorem autoTruncatePassProb_eq_one_of_cyclic {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (D_gen D_test : PMF (EuclideanSpace ℝ I))
    {m : ℕ} (hm : Fintype.card I ≤ m) {α_trunc : ℝ} (hα : 0 ≤ α_trunc)
    (hcyc : ∀ b ∈ D_gen.support,
      Module.End.IsCyclicVector
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) b) :
    autoTruncatePassProb A D_gen D_test m α_trunc = 1 := by
  refine autoTruncatePassProb_eq_one_of_forall A D_gen D_test m α_trunc
    fun b_gen hb_gen b_test _ ↦ ?_
  let q := gmresInversePoly A b_gen m
  have hres0 : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      (1 - X * q)) b_gen = 0 := by
    rw [map_sub, map_one, map_mul, aeval_X, LinearMap.sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, Matrix.aeval_toEuclideanLin_eq]
    have hinv := aeval_mulVec_gmresInversePoly_eq_inv_of_card_le hA b_gen hm
    apply WithLp.ofLp_injective 2
    change b_gen.ofLp - A *ᵥ ((aeval A q) *ᵥ b_gen.ofLp) = 0
    rw [hinv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mulVec, sub_self]
  have haeval0 : aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (1 - X * q) = 0 :=
    (hcyc b_gen hb_gen).aeval_eq_zero_iff_krylovEval_eq_zero.mpr (by
      simpa [Module.End.krylovEval_apply] using hres0)
  rw [autoTruncatePasses_def]
  have htest0 : b_test - A.toEuclideanLin
      ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b_test) = 0 := by
    have := LinearMap.congr_fun haeval0 b_test
    simpa [map_sub, map_one, map_mul, aeval_X] using this
  rw [htest0, norm_zero]; exact mul_nonneg hα (norm_nonneg b_test)

/-- **Scaled-identity pass theorem**: if `A = c • 1` (`c ≠ 0`), `1 ≤ m`, `0 ∉ D_gen.support`, and
`0 ≤ α_trunc`, then `autoTruncatePassProb A D_gen D_test m α_trunc = 1` for ANY `D_test`. -/
theorem autoTruncatePassProb_smul_one_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {c : ℝ} (hc : c ≠ 0) (D_gen D_test : PMF (EuclideanSpace ℝ I))
    {m : ℕ} (hm : 1 ≤ m) (h0 : (0 : EuclideanSpace ℝ I) ∉ D_gen.support)
    {α_trunc : ℝ} (hα : 0 ≤ α_trunc) :
    autoTruncatePassProb (c • (1 : Matrix I I ℝ)) D_gen D_test m α_trunc = 1 := by
  refine autoTruncatePassProb_eq_one_of_forall _ D_gen D_test m α_trunc
    fun b_gen hb_gen b_test _ ↦ ?_
  have hb_ne : b_gen ≠ 0 := fun h ↦ h0 (h ▸ hb_gen)
  let A : Matrix I I ℝ := c • 1
  let q := gmresInversePoly A b_gen m
  have hres0 := sub_toEuclideanLin_gmresInversePoly_eq_zero_of_smul_one hc hm b_gen
  have haeval : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b_gen =
      (q.eval c) • b_gen := by
    rw [aeval_smul_one_eq c, LinearMap.smul_apply, one_apply_eq_self]
  have h2 : A.toEuclideanLin ((q.eval c) • b_gen) = (c * q.eval c) • b_gen := by
    apply WithLp.ofLp_injective 2; ext i; simp [A, Matrix.toEuclideanLin]; ring
  have hzero : (1 - c * q.eval c) • b_gen = 0 := by
    rw [sub_smul, one_smul, ← h2, ← haeval]; exact hres0
  have hqc : 1 - c * q.eval c = 0 := (smul_eq_zero.mp hzero).resolve_right hb_ne
  have htest0 : b_test - A.toEuclideanLin
      ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b_test) = 0 := by
    have haeval_t : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) b_test =
        (q.eval c) • b_test := by
      rw [aeval_smul_one_eq c, LinearMap.smul_apply, one_apply_eq_self]
    have h2_t : A.toEuclideanLin ((q.eval c) • b_test) = (c * q.eval c) • b_test := by
      apply WithLp.ofLp_injective 2; ext i; simp [A, Matrix.toEuclideanLin]; ring
    rw [haeval_t, h2_t]
    calc b_test - (c * q.eval c) • b_test = (1 - c * q.eval c) • b_test := by
          rw [sub_smul, one_smul]
      _ = 0 := by rw [hqc, zero_smul]
  rw [autoTruncatePasses_def, htest0, norm_zero]; exact mul_nonneg hα (norm_nonneg b_test)

private lemma sum_rademacher_sign_mul {I : Type*} [Fintype I] [DecidableEq I] (j k : I) :
    ∑ s : I → Bool, (if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1) =
      if j = k then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    have h1 : ∀ s : I → Bool,
        (if s j then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1) = 1 :=
      fun s ↦ by cases s j <;> norm_num
    simp [h1]
  · simp only [hjk, ↓reduceIte]
    let f : (I → Bool) → (I → Bool) := fun s ↦ Function.update s j (!s j)
    have hinv : Function.Involutive f := fun s ↦ by
      ext i; by_cases hi : i = j <;> simp [f, hi]
    have hsum : ∑ s : I → Bool, (if (f s) j then (1 : ℝ) else -1) *
          (if (f s) k then (1 : ℝ) else -1) =
        ∑ s : I → Bool, (if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1) :=
      Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl
    have hneg : ∑ s : I → Bool, (if (f s) j then (1 : ℝ) else -1) *
          (if (f s) k then (1 : ℝ) else -1) =
        -∑ s : I → Bool, (if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [f, Function.update_self, Function.update_of_ne (Ne.symm hjk)]
      cases s j <;> cases s k <;> norm_num
    linarith

/-- **Exact Rademacher residual-norm expectation identity (Frobenius norm squared)**:
for any `M : Matrix I I ℝ`,
`∑ s, ((uniformSignPMF I) s).toReal * ‖M.toEuclideanLin (rademacherVec s)‖ ^ 2 =
∑ i, ∑ j, (M i j) ^ 2`. -/
theorem rademacher_expected_residual_sq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) :
    ∑ s : I → Bool, ((uniformSignPMF I) s).toReal *
        ‖M.toEuclideanLin (rademacherVec s)‖ ^ 2 =
      ∑ i : I, ∑ j : I, (M i j) ^ 2 := by
  let N : ℝ := Fintype.card (I → Bool)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hprob : ∀ s : I → Bool, ((uniformSignPMF I) s).toReal = N⁻¹ := fun s ↦ by
    rw [uniformSignPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hprob, ← Finset.mul_sum]
  have hnorm : ∀ s : I → Bool, ‖M.toEuclideanLin (rademacherVec s)‖ ^ 2 =
      ∑ i : I, ∑ j : I, ∑ k : I,
        M i j * M i k *
          ((if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1)) := by
    intro s; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (M.toEuclideanLin (rademacherVec s)).ofLp i =
        ∑ j : I, M i j * (if s j then (1 : ℝ) else -1) := by
      change (M *ᵥ (rademacherVec s).ofLp) i = _; simp [Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, hi, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hnorm]; rw [Finset.sum_comm]
  have hinner : ∀ i : I, ∑ s : I → Bool, ∑ j : I, ∑ k : I,
      M i j * M i k * ((if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1)) =
      N * ∑ j : I, (M i j) ^ 2 := by
    intro i; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_rademacher_sign_mul]
    rw [Finset.sum_eq_single j]
    · dsimp only [N]; simp [sq]; ring
    · intro k _ hkj; simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hswap : ∑ s : I → Bool, ∑ i : I, ∑ j : I, ∑ k : I,
      M i j * M i k * ((if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1)) =
      ∑ i : I, ∑ s : I → Bool, ∑ j : I, ∑ k : I,
        M i j * M i k * ((if s j then (1 : ℝ) else -1) * (if s k then (1 : ℝ) else -1)) :=
    Finset.sum_comm
  rw [← Finset.sum_comm, hswap]
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

/-- **Markov truncation lower bound for a fixed polynomial `q` tested against `rademacherVecPMF`**:
for `[Nonempty I]` and `0 < α_trunc`, the pass probability is at least
`1 - ‖1 - A * aeval A q‖_F ^ 2 / (α_trunc ^ 2 * Fintype.card I)`. -/
theorem rademacher_autoTruncatePassProb_ge_of_poly {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (A : Matrix I I ℝ) (q : ℝ[X]) {α_trunc : ℝ} (hα : 0 < α_trunc) :
    ENNReal.ofReal
        (1 - (∑ i : I, ∑ j : I, ((1 - A * aeval A q) i j) ^ 2) /
          (α_trunc ^ 2 * Fintype.card I)) ≤
      ((rademacherVecPMF I).map fun b_test ↦ by
        classical
        exact decide (AutoTruncatePasses A q b_test α_trunc)) true := by
  classical
  let Rmat : Matrix I I ℝ := 1 - A * aeval A q
  have hR_apply : ∀ v : EuclideanSpace ℝ I, Rmat.toEuclideanLin v = v -
      A.toEuclideanLin ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) v) := by
    intro v; apply WithLp.ofLp_injective 2; rw [Matrix.aeval_toEuclideanLin_eq]
    change (1 - A * aeval A q) *ᵥ v.ofLp = v.ofLp - A *ᵥ ((aeval A q) *ᵥ v.ofLp)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hrad_norm : ∀ s : I → Bool, ‖rademacherVec s‖ = Real.sqrt (Fintype.card I) := fun s ↦ by
    have hsq : ‖rademacherVec s‖ ^ 2 = (Fintype.card I : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : I, ‖(rademacherVec s).ofLp i‖ ^ 2 = 1 := fun i ↦ by
        simp only [ofLp_rademacherVec, Real.norm_eq_abs, sq_abs]; cases s i <;> norm_num
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg (rademacherVec s)), hsq]
  let N : ℕ := Fintype.card (I → Bool)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let bad := Finset.univ.filter fun s : I → Bool ↦
    ¬ AutoTruncatePasses A q (rademacherVec s) α_trunc
  let good := Finset.univ.filter fun s : I → Bool ↦ AutoTruncatePasses A q (rademacherVec s) α_trunc
  have hmarkov : (bad.card : ℝ) * (α_trunc ^ 2 * Fintype.card I) ≤
      ∑ s : I → Bool, ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2 := by
    have h1 : ∀ s ∈ bad, α_trunc ^ 2 * Fintype.card I ≤
        ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2 := fun s hs ↦ by
      rw [Finset.mem_filter] at hs
      have hlt : α_trunc * ‖rademacherVec s‖ < ‖Rmat.toEuclideanLin (rademacherVec s)‖ := by
        rw [hR_apply]; exact lt_of_not_ge (by simpa [autoTruncatePasses_def] using hs.2)
      have hsq : (α_trunc * ‖rademacherVec s‖) ^ 2 ≤
          ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2 := by
        nlinarith [mul_nonneg hα.le (norm_nonneg (rademacherVec s)),
          norm_nonneg (Rmat.toEuclideanLin (rademacherVec s))]
      rw [mul_pow, hrad_norm, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq; exact hsq
    calc (bad.card : ℝ) * (α_trunc ^ 2 * Fintype.card I)
        = ∑ _ ∈ bad, (α_trunc ^ 2 * Fintype.card I) := by simp
      _ ≤ ∑ s ∈ bad, ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2 := Finset.sum_le_sum h1
      _ ≤ ∑ s : I → Bool, ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hexp := rademacher_expected_residual_sq Rmat
  have hsum_sq : ∑ s : I → Bool, ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2 =
      (N : ℝ) * ∑ i : I, ∑ j : I, (Rmat i j) ^ 2 := by
    have hprob : ∀ s : I → Bool, ((uniformSignPMF I) s).toReal = (N : ℝ)⁻¹ := fun s ↦ by
      rw [uniformSignPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hprob, ← Finset.mul_sum] at hexp
    calc ∑ s : I → Bool, ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2
        = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ s : I → Bool, ‖Rmat.toEuclideanLin (rademacherVec s)‖ ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      _ = (N : ℝ) * ∑ i : I, ∑ j : I, (Rmat i j) ^ 2 := by rw [hexp]
  have hden_pos : 0 < α_trunc ^ 2 * Fintype.card I :=
    mul_pos (sq_pos_of_pos hα) (Nat.cast_pos.mpr Fintype.card_pos)
  have hbad_div : (bad.card : ℝ) / N ≤
      (∑ i : I, ∑ j : I, (Rmat i j) ^ 2) / (α_trunc ^ 2 * Fintype.card I) := by
    rw [div_le_div_iff₀ hN_pos hden_pos]; linarith [hmarkov, hsum_sq]
  have hpart : good.card + bad.card = N := by
    simpa [good, bad, N] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (I → Bool)))
        (p := fun s ↦ AutoTruncatePasses A q (rademacherVec s) α_trunc)
  have hgood_ge : 1 - (∑ i : I, ∑ j : I, (Rmat i j) ^ 2) / (α_trunc ^ 2 * Fintype.card I) ≤
      (good.card : ℝ) / N := by
    have : (good.card : ℝ) / N = 1 - (bad.card : ℝ) / N := by
      have hcast : (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hpart
      field_simp [hN_pos.ne']; linarith
    linarith
  have hmap_eq : ((rademacherVecPMF I).map fun b_test ↦
      decide (AutoTruncatePasses A q b_test α_trunc)) true = (good.card : ℝ≥0∞) / N := by
    rw [rademacherVecPMF, PMF.map_comp, PMF.map_apply]
    simp only [Function.comp_apply, uniformSignPMF_apply, tsum_fintype]
    have hsum : (∑ a : I → Bool,
        if true = decide (AutoTruncatePasses A q (rademacherVec a) α_trunc)
        then (N : ℝ≥0∞)⁻¹ else 0) = (good.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_filter (p := fun a ↦
        true = decide (AutoTruncatePasses A q (rademacherVec a) α_trunc))]
      have hf : (Finset.univ.filter fun a : I → Bool ↦
          true = decide (AutoTruncatePasses A q (rademacherVec a) α_trunc)) = good := by
        ext a; simp [good]
      rw [hf, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, div_eq_mul_inv]
  rw [hmap_eq, show ((good.card : ℝ≥0∞) / N) = ENNReal.ofReal ((good.card : ℝ) / N) by
    rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]]
  exact ENNReal.ofReal_le_ofReal hgood_ge

/-- **Markov truncation lower bound for `autoTruncatePassProb`**: if `[Nonempty I]`,
`0 < α_trunc`, and every `b_gen ∈ D_gen.support` yields residual matrix Frobenius squared norm at
most `C_err`, then `ENNReal.ofReal (1 - C_err / (α_trunc ^ 2 * Fintype.card I)) ≤
autoTruncatePassProb A D_gen (rademacherVecPMF I) m α_trunc`. -/
theorem rademacher_autoTruncatePassProb_ge {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) (D_gen : PMF (EuclideanSpace ℝ I)) (m : ℕ) {α_trunc : ℝ}
    (hα : 0 < α_trunc) {C_err : ℝ}
    (hbound : ∀ b_gen ∈ D_gen.support,
      ∑ i : I, ∑ j : I, ((1 - A * aeval A (gmresInversePoly A b_gen m)) i j) ^ 2 ≤ C_err) :
    ENNReal.ofReal (1 - C_err / (α_trunc ^ 2 * Fintype.card I)) ≤
      autoTruncatePassProb A D_gen (rademacherVecPMF I) m α_trunc := by
  classical
  let L : ℝ≥0∞ := ENNReal.ofReal (1 - C_err / (α_trunc ^ 2 * Fintype.card I))
  rw [autoTruncatePassProb, PMF.bind_apply]
  have hinner : ∀ b_gen ∈ D_gen.support,
      L ≤ ((rademacherVecPMF I).map fun b_test ↦
        decide (AutoTruncatePasses A (gmresInversePoly A b_gen m) b_test α_trunc)) true := by
    intro b_gen hb_gen
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (rademacher_autoTruncatePassProb_ge_of_poly A (gmresInversePoly A b_gen m) hα)
    linarith [div_le_div_of_nonneg_right (hbound b_gen hb_gen)
      (mul_nonneg (sq_nonneg α_trunc) (Nat.cast_nonneg (Fintype.card I)))]
  calc L = ∑' b_gen, D_gen b_gen * L := by rw [ENNReal.tsum_mul_right, D_gen.tsum_coe, one_mul]
    _ ≤ ∑' b_gen, D_gen b_gen * ((rademacherVecPMF I).map fun b_test ↦
          decide (AutoTruncatePasses A (gmresInversePoly A b_gen m) b_test α_trunc)) true := by
        refine tsum_le_tsum fun b_gen ↦ ?_
        by_cases hmem : b_gen ∈ D_gen.support
        · exact mul_le_mul_of_nonneg_left (hinner b_gen hmem) bot_le
        · simp only [PMF.mem_support_iff, not_not] at hmem; simp [hmem]

end RandomRHSSampling

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Separation Witness -/

section Witnesses

private lemma finTwo_linearIndependent {v₀ v₁ : EuclideanSpace ℝ (Fin 2)}
    (hdet : v₀.ofLp 0 * v₁.ofLp 1 - v₀.ofLp 1 * v₁.ofLp 0 ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ if i = 0 then v₀ else v₁) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
  simp only [Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide] at h0 h1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
    calc (v₀.ofLp 0 * v₁.ofLp 1 - v₀.ofLp 1 * v₁.ofLp 0) * c 0
        = v₁.ofLp 1 * (c 0 * v₀.ofLp 0 + c 1 * v₁.ofLp 0) -
            v₁.ofLp 0 * (c 0 * v₀.ofLp 1 + c 1 * v₁.ofLp 1) := by ring
      _ = 0 := by rw [h0, h1]; ring)).resolve_left hdet
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
    calc (v₀.ofLp 0 * v₁.ofLp 1 - v₀.ofLp 1 * v₁.ofLp 0) * c 1
        = v₀.ofLp 0 * (c 0 * v₀.ofLp 1 + c 1 * v₁.ofLp 1) -
            v₀.ofLp 1 * (c 0 * v₀.ofLp 0 + c 1 * v₁.ofLp 0) := by ring
      _ = 0 := by rw [h0, h1]; ring)).resolve_left hdet
  fin_cases i <;> [exact hc0; exact hc1]

/-- **Concrete `Fin 2` non-vacuity and separation witness**: verifies full-rank Arnoldi polynomial
coincidence (`A = ![![4, 1], ![0, 4]]`), CPQR rank-`1` breakdown stability (`A₁ = 3 • 1`), and
deterministic `0` vs. Rademacher `1` truncation pass probability on `D = diagonal ![1, 2]`. -/
theorem witness_arnoldi_cpqr_randomRHS_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![0, 4]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let M₁ := A₁ * Matrix.krylovMatrix A₁ b₁.ofLp 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let b_gen : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b_test : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (IsUnit A ∧ Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin b 2) = 2 ∧
      arnoldiGmresPoly A b 2 = gmresInversePoly A b 2 ∧
      (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
        (arnoldiGmresPoly A b 2)) b = A⁻¹.toEuclideanLin b) ∧
    (M₁.rank = 1 ∧
      (∃ Q ∈ Matrix.unitaryGroup (Fin 2) ℝ, ∃ R : Matrix (Fin 2) (Fin 2) ℝ,
        ∃ π : Equiv.Perm (Fin 2),
          R.IsUpperTrapezoidal ∧ (∀ j : Fin 2, R 1 j = 0) ∧ 0 < R 0 0 ∧
          M₁ * π⁻¹.permMatrix ℝ = (Q : Matrix (Fin 2) (Fin 2) ℝ) * R) ∧
      1 - X * arnoldiGmresPoly A₁ b₁ 2 = newtonResidualPoly [3] ∧
      1 - X * gmresInversePoly A₁ b₁ M₁.rank = newtonResidualPoly [3]) ∧
    (¬ AutoTruncatePasses D (gmresInversePoly D b_gen 1) b_test 0 ∧
      ¬ AutoTruncatePasses D (arnoldiGmresPoly D b_gen 2) b_test 0 ∧
      autoTruncatePassProb D (PMF.pure b_gen) (PMF.pure b_test) 1 0 = 0 ∧
      autoTruncatePassProb D (rademacherVecPMF (Fin 2)) (rademacherVecPMF (Fin 2)) 2 0 = 1) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![0, 4]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by
    rw [show A.det = 16 by rw [Matrix.det_fin_two]; norm_num [A]]
    exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![5, 4] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, b, Matrix.toEuclideanLin]; norm_num
  have hliA : LinearIndependent ℝ (fun i : Fin 2 ↦ (A.toEuclideanLin ^ (i : ℕ)) b) := by
    have hfun : (fun i : Fin 2 ↦ (A.toEuclideanLin ^ (i : ℕ)) b) =
        fun i : Fin 2 ↦ if i = 0 then b else A.toEuclideanLin b := by
      ext i j; fin_cases i
      · simp
      · simp
    rw [hfun]; refine finTwo_linearIndependent ?_; rw [hAb]; norm_num [b]
  have hdimA := (A.finrank_krylovSubspace_eq_iff_linearIndependent b 2).mpr hliA
  have harnoldi_eq := arnoldiGmresPoly_eq_gmresInversePoly hA hdimA
  have harnoldi_inv : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
      (arnoldiGmresPoly A b 2)) b = A⁻¹.toEuclideanLin b := by
    rw [harnoldi_eq]; apply WithLp.ofLp_injective 2; rw [Matrix.aeval_toEuclideanLin_eq]
    exact aeval_mulVec_gmresInversePoly_eq_inv_of_card_le hA b (by simp)
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
  let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hb₁ : b₁ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num [b₁] at h0
  obtain ⟨_, _, hrank1, ⟨Q, hQ, R, π, htrap, hzero, ⟨_, _, hpos⟩, hfac⟩,
      hnewt_arn, hnewt_gmres, _, _⟩ :=
    scaled_identity_cpqr_stability (n := 2) (c := 3) (by norm_num) hb₁ (m := 2) (by omega)
  have hrow1 : ∀ j : Fin 2, R 1 j = 0 := fun j ↦ hzero 1 le_rfl j
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let b_gen : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b_test : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hdetD : D.det = 2 := by rw [Matrix.det_diagonal]; norm_num
  have hD : IsUnit D :=
    D.isUnit_iff_isUnit_det.mpr (by rw [hdetD]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hq_gen1 : gmresInversePoly D b_gen 1 = 1 := by
    have hq_C := degreeLT_one_eq_C (gmresInversePoly_mem_degreeLT D b_gen 1)
    have haeval : (aeval (D.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
        (gmresInversePoly D b_gen 1)) b_gen = ((gmresInversePoly D b_gen 1).coeff 0) • b_gen := by
      nth_rw 1 [hq_C]
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    have hC1_res : b_gen - D.toEuclideanLin ((aeval (D.toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (Fin 2))) (1 : ℝ[X])) b_gen) = 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [D, b_gen, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hle := norm_sub_gmresInversePoly_le hD b_gen 1 (q := 1)
      (Polynomial.mem_degreeLT.mpr (by simp))
    rw [hC1_res, norm_zero] at hle
    have hzero_res :
        b_gen - D.toEuclideanLin ((gmresInversePoly D b_gen 1).coeff 0 • b_gen) = 0 := by
      rw [← haeval]; exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hzero_res
    simp [D, b_gen, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hc0 : (gmresInversePoly D b_gen 1).coeff 0 = 1 := by linarith
    rw [hq_C, hc0, map_one]
  have hfail1 : ¬ AutoTruncatePasses D (gmresInversePoly D b_gen 1) b_test 0 := by
    rw [autoTruncatePasses_def, hq_gen1, zero_mul, map_one, one_apply_eq_self]; intro hle
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
      (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    simp [D, b_test, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  have harnoldi_D : arnoldiGmresPoly D b_gen 2 = 1 := by
    have hb_gen : b_gen ≠ 0 := fun h ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num [b_gen] at this
    have hq0_norm : ‖D.arnoldiVec b_gen 0‖ = 1 := by
      rw [Matrix.arnoldiVec_zero, norm_smul, norm_inv, RCLike.ofReal_real_eq_id, id_eq,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb_gen)]
    have hDq0 : D.toEuclideanLin (D.arnoldiVec b_gen 0) = D.arnoldiVec b_gen 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [D, b_gen, Matrix.arnoldiVec_zero, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    have hcol0 : D.arnoldiColCoeff b_gen 0 0 = 1 := by
      rw [Matrix.arnoldiColCoeff_apply, InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal
        (fun a b hab ↦ absurd (Fin.ext (by omega)) hab), Fin.val_zero, hDq0,
        real_inner_self_eq_norm_sq, hq0_norm, one_pow]
    have hres0 : D.arnoldiRes b_gen 0 = 0 := by
      rw [Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
      simp only [Fin.val_zero, ← Matrix.arnoldiColCoeff_apply]; rw [hDq0, hcol0, one_smul, sub_self]
    have hsub0 : D.arnoldiSubdiag b_gen 0 = 0 := by rw [Matrix.arnoldiSubdiag_def, hres0, norm_zero]
    have hvec1 : D.arnoldiVec b_gen 1 = 0 := by rw [Matrix.arnoldiVec_succ]; simp [hres0]
    have hcol1 : D.arnoldiColCoeff b_gen 1 = 0 := by
      ext s; rw [Matrix.arnoldiColCoeff_apply, hvec1, map_zero, mgsCoeff_zero_right, Pi.zero_apply]
    have hsub1 : D.arnoldiSubdiag b_gen 1 = 0 := by
      rw [Matrix.arnoldiSubdiag_def, Matrix.arnoldiRes_def, hvec1, map_zero,
        mgsFinalRes_zero_right, norm_zero]
    have hH_entry : ∀ (i : Fin 3) (j : Fin 2),
        arnoldiRectH D b_gen 2 i j = if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> dsimp
      · rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, arnoldiRectH_apply_castSucc,
          Matrix.arnoldiH_apply]; simp only [Fin.val_zero, le_refl, ↓reduceDIte]; exact hcol0
      · rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, arnoldiRectH_apply_castSucc,
          Matrix.arnoldiH_apply]; simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, ↓reduceDIte]
        change D.arnoldiColCoeff b_gen 1 ⟨0, by omega⟩ = 0; rw [hcol1]; rfl
      · rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, arnoldiRectH_apply_castSucc,
          Matrix.arnoldiH_apply]; simp [hsub0]
      · rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, arnoldiRectH_apply_castSucc,
          Matrix.arnoldiH_apply]; simp only [Fin.val_one, le_refl, ↓reduceDIte]
        change D.arnoldiColCoeff b_gen 1 ⟨1, by omega⟩ = 0; rw [hcol1]; rfl
      · rw [show (2 : Fin 3) = Fin.last 2 from rfl, arnoldiRectH_apply_last]; simp
      · rw [show (2 : Fin 3) = Fin.last 2 from rfl, arnoldiRectH_apply_last]; simp [hsub1]
    have hbnorm : ‖b_gen‖ = 1 := by
      have hsq : ‖b_gen‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [b_gen]
      nlinarith [norm_nonneg b_gen]
    obtain ⟨hy0, hy1⟩ := fgmresCoeff_single_top_left (m := 2) (by omega) one_ne_zero hH_entry
    have hy0' : Matrix.fgmresCoeff (arnoldiRectH D b_gen 2) ‖b_gen‖ 0 = 1⁻¹ * ‖b_gen‖ := hy0
    have hy1' : Matrix.fgmresCoeff (arnoldiRectH D b_gen 2) ‖b_gen‖ 1 = 0 := hy1 1 (by simp)
    rw [arnoldiGmresPoly_def, Fin.sum_univ_two]
    change C (Matrix.fgmresCoeff (arnoldiRectH D b_gen 2) ‖b_gen‖ 0) * arnoldiBasisPoly D b_gen 0 +
      C (Matrix.fgmresCoeff (arnoldiRectH D b_gen 2) ‖b_gen‖ 1) * arnoldiBasisPoly D b_gen 1 = 1
    rw [hy0', hy1', arnoldiBasisPoly_zero, hbnorm, inv_one, mul_one, map_one, map_zero, zero_mul,
      add_zero, mul_one]
  have hfail2 : ¬ AutoTruncatePasses D (arnoldiGmresPoly D b_gen 2) b_test 0 := by
    rw [harnoldi_D]; simpa [hq_gen1] using hfail1
  have hprob0 : autoTruncatePassProb D (PMF.pure b_gen) (PMF.pure b_test) 1 0 = 0 := by
    classical
    rw [autoTruncatePassProb, PMF.bind_apply, tsum_eq_single b_gen]
    · rw [PMF.pure_apply_self, one_mul, PMF.map_apply, tsum_eq_single b_test]
      · split_ifs with hdec
        · rw [eq_comm, decide_eq_true_eq] at hdec; exact absurd hdec hfail1
        · rfl
      · intro x hx; simp [PMF.pure_apply, hx]
    · intro x hx; simp [PMF.pure_apply, hx]
  have hprob1 : autoTruncatePassProb D (rademacherVecPMF (Fin 2))
      (rademacherVecPMF (Fin 2)) 2 0 = 1 := by
    refine autoTruncatePassProb_eq_one_of_cyclic hD _ _ (by simp) le_rfl fun v hv ↦ ?_
    rw [rademacherVecPMF, PMF.support_map] at hv; rcases hv with ⟨s, _, rfl⟩
    have hDv : D.toEuclideanLin (rademacherVec s) =
        WithLp.toLp 2 ![if s 0 then (1 : ℝ) else -1, 2 * (if s 1 then (1 : ℝ) else -1)] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [D, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hli : LinearIndependent ℝ
        (fun i : Fin 2 ↦ (D.toEuclideanLin ^ (i : ℕ)) (rademacherVec s)) := by
      have hfun : (fun i : Fin 2 ↦ (D.toEuclideanLin ^ (i : ℕ)) (rademacherVec s)) =
          fun i : Fin 2 ↦
            if i = 0 then rademacherVec s else D.toEuclideanLin (rademacherVec s) := by
        ext i j; fin_cases i <;> simp
      rw [hfun]; refine finTwo_linearIndependent ?_; rw [hDv]
      rcases h0 : s 0 with _ | _ <;> rcases h1 : s 1 with _ | _ <;> simp [h0, h1] <;> norm_num
    rw [Module.End.isCyclicVector_iff_span_eq_top]
    have hspan_top := hli.span_eq_top_of_card_eq_finrank (by simp)
    refine eq_top_iff.mpr ?_; rw [← hspan_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩
  exact ⟨⟨hA, hdimA, harnoldi_eq, harnoldi_inv⟩,
    ⟨hrank1, ⟨Q, hQ, R, π, htrap, hrow1, hpos, hfac⟩, hnewt_arn, hnewt_gmres⟩,
    ⟨hfail1, hfail2, hprob0, hprob1⟩⟩

end Witnesses

end Papers.arxiv_2508_17517
