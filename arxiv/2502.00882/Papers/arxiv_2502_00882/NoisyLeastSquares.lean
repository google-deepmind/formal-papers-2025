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

public import Papers.arxiv_2502_00882.NoisyRegression
public import Papers.arxiv_2502_00882.UniformRBK

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Noisy RBK-U (`thm:rbk_noisy`) and ReBlocK-U (`thm:reblock_noisy`) Convergence

Formalizes Theorems D.1 and D.2 from
Appendix D (`\label{app:noisy}`, lines 1032–1065 of `reblock_article.tex`) of Goldshlager, Hu,
and Lin (`arXiv:2502.00882v3`) on top of `Papers.arxiv_2502_00882.NoisyRegression`:

1. **RBK-U on noisy linear regression (`thm:rbk_noisy`)**:
   `rbk_noisy_iterate_norm_sq_expect_le`, `rbk_noisy_main_theorem`.
2. **ReBlocK-U on noisy linear regression (`thm:reblock_noisy`)**:
   `reblock_noisy_stepVariance_le`, `reblock_noisy_iterate_norm_sq_expect_le`,
   `reblock_noisy_main_theorem`.
3. **Intended-domain witness**: `noisyLeastSquares_witness_three_two` (`m = 3, n = 2, k = 2`
   empirical row distribution with symmetric `±1` zero-mean noise).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators MatrixOrder NNReal ENNReal InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00882

/-! ### 1. Step projector and variance helpers for RBK-U and ReBlocK-U -/

section NoisyStepHelpers

private lemma measurable_coord_euclideanSpace (k : ℕ) (j : Fin k) :
    Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) = ⇑(coordCLM k j) from
    funext fun x ↦ (coordCLM_apply k j x).symm]
  exact (coordCLM k j).continuous.measurable

private lemma measurable_matrix_transpose_mul_self {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M) :
    Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ Xᵀ * M X) :=
  measurable_matrix_mul (measurable_matrix_transpose measurable_id) hM_meas

private lemma posSemidef_of_isHermitian_idem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hH : P.IsHermitian) (hidem : P * P = P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P; rwa [hH.eq, hidem] at h

private lemma rbk_stepProj_posSemidef_and_le_one {k n : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    let P := Xᵀ * rbkMassMatrix k n X * X
    P.PosSemidef ∧ P ≤ 1 := by
  intro P
  have hP_eq : P = X.pinv * X := by
    dsimp only [P]; rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  have hH : P.IsHermitian := by rw [hP_eq]; exact Matrix.isHermitian_pinv_mul X
  have hidem : P * P = P := by
    rw [hP_eq]; simpa only [Matrix.mul_assoc] using
      congrArg (· * X) (Matrix.pinv_mul_self_mul_pinv X)
  have h1H : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hH
  have h1idem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hidem]; abel
  exact ⟨posSemidef_of_isHermitian_idem hH hidem,
    Matrix.le_iff.mpr (posSemidef_of_isHermitian_idem h1H h1idem)⟩

private lemma rbk_stepProj_ker_eq_zero {k n : ℕ} (X : Matrix (Fin k) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n))
    (h0 : ⟪v, (Xᵀ * rbkMassMatrix k n X * X).toEuclideanLin v⟫_ℝ = 0) :
    X.toEuclideanLin v = 0 := by
  have hP_eq : Xᵀ * rbkMassMatrix k n X * X = X.pinv * X := by
    rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  have hH : (X.pinv * X).IsHermitian := Matrix.isHermitian_pinv_mul X
  have hidem : (X.pinv * X) * (X.pinv * X) = X.pinv * X := by
    simpa only [Matrix.mul_assoc] using congrArg (· * X) (Matrix.pinv_mul_self_mul_pinv X)
  have hnorm : ‖(X.pinv * X).toEuclideanLin v‖ ^ 2 = 0 := by
    calc ‖(X.pinv * X).toEuclideanLin v‖ ^ 2
        = ⟪(X.pinv * X).toEuclideanLin v, (X.pinv * X).toEuclideanLin v⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪v, (LinearMap.adjoint (X.pinv * X).toEuclideanLin)
            ((X.pinv * X).toEuclideanLin v)⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪v, ((X.pinv * X) * (X.pinv * X)).toEuclideanLin v⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq,
            ← Matrix.mul_toEuclideanLin_apply]
      _ = 0 := by rwa [hidem, ← hP_eq]
  have hPv : (X.pinv * X).toEuclideanLin v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  calc X.toEuclideanLin v = (X * (X.pinv * X)).toEuclideanLin v := by
        rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    _ = X.toEuclideanLin ((X.pinv * X).toEuclideanLin v) := Matrix.mul_toEuclideanLin_apply _ _ v
    _ = 0 := by rw [hPv, map_zero]

private lemma reblock_stepProj_posSemidef_and_le_one {k n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hk : 1 ≤ k) (X : Matrix (Fin k) (Fin n) ℝ) :
    let P := Xᵀ * reblockMassMatrix k n lam X * X
    P.PosSemidef ∧ P ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have h := posSemidef_genProjMatrix (M := reblockMassMatrix k n lam)
      (S := (1 : Matrix (Fin k) (Fin k) ℝ)) (A := X)
      (by simpa using posSemidef_reblockMassMatrix hlam hk X)
    rw [genProjMatrix_def] at h; simpa using h
  · have h := reblock_genProjMatrix_le_one hlam hk X (1 : Matrix (Fin k) (Fin k) ℝ)
    rw [genProjMatrix_def] at h; simpa using h

private lemma reblock_stepProj_ker_eq_zero {k n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    (X : Matrix (Fin k) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    (h0 : ⟪v, (Xᵀ * reblockMassMatrix k n lam X * X).toEuclideanLin v⟫_ℝ = 0) :
    X.toEuclideanLin v = 0 := by
  let w := X.toEuclideanLin v
  have hw : ⟪w, (reblockMassMatrix k n lam X).toEuclideanLin w⟫_ℝ = 0 := by
    calc ⟪w, (reblockMassMatrix k n lam X).toEuclideanLin w⟫_ℝ
        = ⟪X.toEuclideanLin v, (reblockMassMatrix k n lam X).toEuclideanLin (X.toEuclideanLin v)⟫_ℝ
            := rfl
      _ = ⟪v, (Xᵀ * reblockMassMatrix k n lam X * X).toEuclideanLin v⟫_ℝ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_toEuclideanLin_apply,
            ← Matrix.mul_toEuclideanLin_apply]
      _ = 0 := h0
  by_contra hne
  have hne' : w.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hpos := (posDef_reblockMassMatrix hlam hk X).dotProduct_mulVec_pos hne'
  have heq : star w.ofLp ⬝ᵥ (reblockMassMatrix k n lam X *ᵥ w.ofLp) =
      ⟪w, (reblockMassMatrix k n lam X).toEuclideanLin w⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  linarith [heq, hw, hpos]

private lemma integrable_pinv_entries {k n : ℕ}
    {νA : Measure (Matrix (Fin k) (Fin n) ℝ)} [IsProbabilityMeasure νA]
    (hpinv_sq : Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖ ^ 2) νA)
    (i : Fin n) (j : Fin k) :
    Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ (Xᵀ * rbkMassMatrix k n X) i j) νA := by
  have hnorm_meas : Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖) :=
    continuous_norm.measurable.comp (Matrix.measurable_pinv (m := k) (n := n))
  have hnorm_int : Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖) νA :=
    integrable_of_norm_sq hnorm_meas.aestronglyMeasurable
      (by simpa [Real.norm_eq_abs, sq_abs] using hpinv_sq)
  have heq : (fun X : Matrix (Fin k) (Fin n) ℝ ↦ (Xᵀ * rbkMassMatrix k n X) i j) =
      fun X ↦ X.pinv i j := by
    funext X; rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  rw [heq]
  refine hnorm_int.mono'
    (((Matrix.measurable_apply (i := i) (j := j)).comp
      (Matrix.measurable_pinv (m := k) (n := n))).aestronglyMeasurable)
    (Eventually.of_forall fun X ↦ ?_)
  let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (1 : ℝ)
  have hcoord : (X.pinv.toEuclideanLin ej) i = X.pinv i j := by
    simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have h1 : ‖X.pinv i j‖ ≤ ‖X.pinv.toEuclideanLin ej‖ := by
    rw [← hcoord]; exact PiLp.norm_apply_le _ i
  have h2 : ‖X.pinv.toEuclideanLin ej‖ ≤ ‖X.pinv‖ := by
    simpa [ej, PiLp.norm_single] using Matrix.norm_toEuclideanLin_le X.pinv ej
  exact h1.trans h2

private lemma rbk_noisy_stepVariance_props {k n : ℕ}
    {νA : Measure (Matrix (Fin k) (Fin n) ℝ)} {νZ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νZ]
    (hpinv_sq : Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖ ^ 2) νA)
    (hz_sq : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) νZ) :
    Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * rbkMassMatrix k n p.1).toEuclideanLin p.2‖ ^ 2) (νA.prod νZ) ∧
      noisyStepVariance (rbkMassMatrix k n) νA νZ ≤
        (∫ X : Matrix (Fin k) (Fin n) ℝ, ‖X.pinv‖ ^ 2 ∂νA) *
          ∫ z : EuclideanSpace ℝ (Fin k), ‖z‖ ^ 2 ∂νZ := by
  have hprod_int :
      Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        ‖p.1.pinv‖ ^ 2 * ‖p.2‖ ^ 2) (νA.prod νZ) := hpinv_sq.mul_prod hz_sq
  have hmeas : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * rbkMassMatrix k n p.1).toEuclideanLin p.2‖ ^ 2) := by
    have hK_prod : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        p.1ᵀ * rbkMassMatrix k n p.1) :=
      (measurable_matrix_transpose_mul_self (measurable_rbkMassMatrix k n)).comp measurable_fst
    have hlin : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        (p.1ᵀ * rbkMassMatrix k n p.1).toEuclideanLin p.2) :=
      measurable_euclideanSpace_iff.mpr fun i ↦ by
        have heq : (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
            ((p.1ᵀ * rbkMassMatrix k n p.1).toEuclideanLin p.2) i) =
            fun p ↦ ∑ j : Fin k, (p.1ᵀ * rbkMassMatrix k n p.1) i j * p.2 j := by
          funext p; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          ((Matrix.measurable_apply (i := i) (j := j)).comp hK_prod).mul
            ((measurable_coord_euclideanSpace k j).comp measurable_snd)
    exact (continuous_norm.measurable.pow_const 2).comp hlin
  have hpt (p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)) :
      ‖(p.1ᵀ * rbkMassMatrix k n p.1).toEuclideanLin p.2‖ ^ 2 ≤ ‖p.1.pinv‖ ^ 2 * ‖p.2‖ ^ 2 := by
    rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
    calc ‖p.1.pinv.toEuclideanLin p.2‖ ^ 2
        ≤ (‖p.1.pinv‖ * ‖p.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le p.1.pinv p.2) 2
      _ = ‖p.1.pinv‖ ^ 2 * ‖p.2‖ ^ 2 := mul_pow _ _ _
  have hint :
      Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        ‖(p.1ᵀ * rbkMassMatrix k n p.1).toEuclideanLin p.2‖ ^ 2) (νA.prod νZ) :=
    hprod_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨hint, ?_⟩
  rw [noisyStepVariance_def]
  refine (integral_mono hint hprod_int hpt).trans_eq ?_
  exact integral_prod_mul (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖ ^ 2)
    (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2)

private lemma integrable_reblock_K_entries {k n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    {νA : Measure (Matrix (Fin k) (Fin n) ℝ)} [IsProbabilityMeasure νA]
    (i : Fin n) (j : Fin k) :
    Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ (Xᵀ * reblockMassMatrix k n lam X) i j) νA := by
  refine Integrable.of_bound (((Matrix.measurable_apply (i := i) (j := j)).comp
    (measurable_matrix_transpose_mul_self (measurable_reblockMassMatrix k n hlam hk))
    ).aestronglyMeasurable) (1 / (2 * Real.sqrt (lam * k))) (Eventually.of_forall fun X ↦ ?_)
  let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (1 : ℝ)
  have hcoord : ((Xᵀ * reblockMassMatrix k n lam X).toEuclideanLin ej) i =
      (Xᵀ * reblockMassMatrix k n lam X) i j := by
    simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  have h1 : ‖(Xᵀ * reblockMassMatrix k n lam X) i j‖ ≤
      ‖(Xᵀ * reblockMassMatrix k n lam X).toEuclideanLin ej‖ := by
    rw [← hcoord]; exact PiLp.norm_apply_le _ i
  have h2 : ‖(Xᵀ * reblockMassMatrix k n lam X).toEuclideanLin ej‖ ≤
      ‖Xᵀ * reblockMassMatrix k n lam X‖ := by
    simpa [ej, PiLp.norm_single] using
      Matrix.norm_toEuclideanLin_le (Xᵀ * reblockMassMatrix k n lam X) ej
  exact (h1.trans h2).trans (l2_opNorm_transpose_mul_reblockMassMatrix_le hlam hk X)

end NoisyStepHelpers

/-! ### 2. RBK-U (`thm:rbk_noisy`) and ReBlocK-U (`thm:reblock_noisy`) on noisy least-squares -/

section NoisyRBKAndReBlocK

/-- Regularized variance bound: for `0 < lam` and `1 ≤ k`,
`noisyStepVariance (reblockMassMatrix k n lam) νA νZ ≤ (1 / (4 λ k)) 𝔼_{νZ}[‖z‖²]`. -/
theorem reblock_noisy_stepVariance_le {k n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    {νA : Measure (Matrix (Fin k) (Fin n) ℝ)} {νZ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νZ]
    (hz_sq : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) νZ) :
    Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * reblockMassMatrix k n lam p.1).toEuclideanLin p.2‖ ^ 2) (νA.prod νZ) ∧
      noisyStepVariance (reblockMassMatrix k n lam) νA νZ ≤
        (1 / (4 * lam * k)) * ∫ z : EuclideanSpace ℝ (Fin k), ‖z‖ ^ 2 ∂νZ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpt (p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)) :
      ‖(p.1ᵀ * reblockMassMatrix k n lam p.1).toEuclideanLin p.2‖ ^ 2 ≤
        (1 / (4 * lam * k)) * ‖p.2‖ ^ 2 := by
    have hnorm :=
      (Matrix.norm_toEuclideanLin_le (p.1ᵀ * reblockMassMatrix k n lam p.1) p.2).trans
        (mul_le_mul_of_nonneg_right
          (l2_opNorm_transpose_mul_reblockMassMatrix_le hlam hk p.1) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (mul_nonneg hlam.le hk_pos.le)]; ring)
  have hmeas : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * reblockMassMatrix k n lam p.1).toEuclideanLin p.2‖ ^ 2) := by
    have hK_prod : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        p.1ᵀ * reblockMassMatrix k n lam p.1) :=
      (measurable_matrix_transpose_mul_self
        (measurable_reblockMassMatrix k n hlam hk)).comp measurable_fst
    have hlin : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        (p.1ᵀ * reblockMassMatrix k n lam p.1).toEuclideanLin p.2) :=
      measurable_euclideanSpace_iff.mpr fun i ↦ by
        have heq : (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
            ((p.1ᵀ * reblockMassMatrix k n lam p.1).toEuclideanLin p.2) i) =
            fun p ↦ ∑ j : Fin k, (p.1ᵀ * reblockMassMatrix k n lam p.1) i j * p.2 j := by
          funext p; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          ((Matrix.measurable_apply (i := i) (j := j)).comp hK_prod).mul
            ((measurable_coord_euclideanSpace k j).comp measurable_snd)
    exact (continuous_norm.measurable.pow_const 2).comp hlin
  have hsnd_int : Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (1 / (4 * lam * k)) * ‖p.2‖ ^ 2) (νA.prod νZ) :=
    (integrable_const (1 / (4 * lam * k) : ℝ)).mul_prod hz_sq
  have hint : Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * reblockMassMatrix k n lam p.1).toEuclideanLin p.2‖ ^ 2) (νA.prod νZ) :=
    hsnd_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨hint, ?_⟩
  rw [noisyStepVariance_def]
  refine (integral_mono hint hsnd_int hpt).trans_eq ?_
  rw [integral_prod_mul (fun _ : Matrix (Fin k) (Fin n) ℝ ↦ (1 / (4 * lam * k) : ℝ))
    (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2), integral_const, probReal_univ, one_smul]

/-- **Theorem D.1 (`thm:rbk_noisy`, single-iterate bound)**: Mean-square convergence bound
`𝔼‖x_t - x^*‖² ≤ (1 - α)^t ‖x₀ - x^*‖² + V / α` for RBK-U (`M(X) = (X Xᵀ)^†`) applied to the
noisy least-squares problem `\eqref{eq:noisy_prob}` with `k` i.i.d. samples from `(νa, νz)`. -/
theorem rbk_noisy_iterate_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    (hpinv_sq : Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖ ^ 2)
      (rowBlockMeasure k νa))
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj (rbkMassMatrix k n) (rowBlockMeasure k νa)).toEuclideanLin)
    (t : ℕ) :
    let M := rbkMassMatrix k n
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M (rowBlockMeasure k νa)
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M (rowBlockMeasure k νa) (noiseBlockMeasure k νz)
    ∫ ω, ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2 ∂μ ≤
      (1 - α) ^ t * ‖x₀ - xStar‖ ^ 2 + V / α := by
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have := isProbabilityMeasure_noiseBlockMeasure k νz
  have hK_int := integrable_pinv_entries hpinv_sq
  have hV_int := (rbk_noisy_stepVariance_props hpinv_sq (noiseBlockMeasure_sq_moments k hz_sq).1).1
  exact (noisy_iterate_norm_sq_expect_le hk (measurable_rbkMassMatrix k n)
    (fun X ↦ (rbk_stepProj_posSemidef_and_le_one X).1)
    (fun X ↦ (rbk_stepProj_posSemidef_and_le_one X).2)
    rbk_stepProj_ker_eq_zero ha_nz hz_sq hz_zero hK_int hV_int
    hind hA_meas hz_meas hAZ_law hx₀_rng t).2.2

/-- **Theorem D.1 (`thm:rbk_noisy`)**: Convergence and fixed-point recovery for RBK-U applied to
the noisy linear least-squares problem `\eqref{eq:noisy_prob}` with `k` i.i.d. samples from
`(νa, νz)`:
1. `Pbar.PosSemidef`, `Pbar ≤ 1`, and `0 < α`;
2. Zero-bias and fixed-point characterization `x^{(ρ)} = x^*`;
3. Expectation convergence `‖𝔼[x_T] - x^*‖ ≤ (1 - α)^T ‖x₀ - x^*‖`;
4. Single-iterate mean-square bound `𝔼‖x_T - x^*‖² ≤ (1 - α)^T ‖x₀ - x^*‖² + V / α`;
5. Tail-averaged mean-square convergence
   `𝔼‖x̄_{T_b, T} - x^*‖² ≤ (1 - α)^{T_b + 1} ‖x₀ - x^*‖² + 2 / (α² (T - T_b)) · V`;
6. Step-variance bound `V ≤ (∫ ‖X⁺‖² dνA) · σ_z²` where `σ_z² = k ∫ r² dνz`. -/
theorem rbk_noisy_main_theorem {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    (hpinv_sq : Integrable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ ‖X.pinv‖ ^ 2)
      (rowBlockMeasure k νa))
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj (rbkMassMatrix k n) (rowBlockMeasure k νa)).toEuclideanLin)
    {Tb T : ℕ} (hTb : Tb < T) :
    let νA := rowBlockMeasure k νa
    let νZ := noiseBlockMeasure k νz
    let M := rbkMassMatrix k n
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M νA
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M νA νZ
    let σ_z_sq := ∫ z : EuclideanSpace ℝ (Fin k), ‖z‖ ^ 2 ∂νZ
    Pbar.PosSemidef ∧ Pbar ≤ 1 ∧ 0 < α ∧
      (∀ t, ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin
        ((Z_seq t ω).2 - (A_seq t ω).toEuclideanLin xStar) ∂μ = 0) ∧
      (∀ t x_ρ, x_ρ - xStar ∈ LinearMap.range Pbar.toEuclideanLin →
        Pbar.toEuclideanLin x_ρ =
          ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (Z_seq t ω).2 ∂μ →
        x_ρ = xStar) ∧
      ‖(∫ ω, randBlockIterate M Z_seq x₀ T ω ∂μ) - xStar‖ ≤ (1 - α) ^ T * ‖x₀ - xStar‖ ∧
      ∫ ω, ‖randBlockIterate M Z_seq x₀ T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ T * ‖x₀ - xStar‖ ^ 2 + V / α ∧
      ∫ ω, ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V ∧
      σ_z_sq = (k : ℝ) * ∫ r : ℝ, r ^ 2 ∂νz ∧
      V ≤ (∫ X : Matrix (Fin k) (Fin n) ℝ, ‖X.pinv‖ ^ 2 ∂νA) * σ_z_sq := by
  intro νA νZ M Z_seq Pbar α V σ_z_sq
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have := isProbabilityMeasure_noiseBlockMeasure k νz
  have hK_int := integrable_pinv_entries hpinv_sq
  obtain ⟨hz_sq_ν, hσ_eq⟩ := noiseBlockMeasure_sq_moments k hz_sq
  obtain ⟨hV_int, hV_le⟩ := rbk_noisy_stepVariance_props hpinv_sq hz_sq_ν
  obtain ⟨hPbar_psd, hPbar_le, hα_pos, hzero_bias, hfp, hexp, hsingle, htail⟩ :=
    noisy_unified_convergence hk (measurable_rbkMassMatrix k n)
      (fun X ↦ (rbk_stepProj_posSemidef_and_le_one X).1)
      (fun X ↦ (rbk_stepProj_posSemidef_and_le_one X).2)
      rbk_stepProj_ker_eq_zero ha_nz hz_sq hz_zero hK_int hV_int
      hind hA_meas hz_meas hAZ_law hx₀_rng hTb
  exact ⟨hPbar_psd, hPbar_le, hα_pos, hzero_bias, hfp, hexp, hsingle, htail, hσ_eq, hV_le⟩

/-- **Theorem D.2 (`thm:reblock_noisy`, single-iterate bound)**: Mean-square convergence bound
`𝔼‖x_t - x^*‖² ≤ 2 (1 - α)^t ‖x₀ - x^*‖² + (2 / α) V` for ReBlocK-U applied to
`\eqref{eq:noisy_prob}` with `k` i.i.d. samples from `(νa, νz)`. -/
theorem reblock_noisy_iterate_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj (reblockMassMatrix k n lam)
        (rowBlockMeasure k νa)).toEuclideanLin)
    (t : ℕ) :
    let M := reblockMassMatrix k n lam
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M (rowBlockMeasure k νa)
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M (rowBlockMeasure k νa) (noiseBlockMeasure k νz)
    ∫ ω, ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2 ∂μ ≤
      2 * (1 - α) ^ t * ‖x₀ - xStar‖ ^ 2 + (2 / α) * V := by
  intro M Z_seq Pbar α V
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have := isProbabilityMeasure_noiseBlockMeasure k νz
  have hK_int := integrable_reblock_K_entries hlam hk (νA := rowBlockMeasure k νa)
  have hV_int := (reblock_noisy_stepVariance_le hlam hk (νA := rowBlockMeasure k νa)
    (noiseBlockMeasure_sq_moments k hz_sq).1).1
  obtain ⟨_, hPbar_psd, hPbar_le, _, hα_pos, _⟩ :=
    expectedBlockProj_props hk (measurable_reblockMassMatrix k n hlam hk)
      (fun X ↦ (reblock_stepProj_posSemidef_and_le_one hlam hk X).1)
      (fun X ↦ (reblock_stepProj_posSemidef_and_le_one hlam hk X).2)
      (reblock_stepProj_ker_eq_zero hlam hk) ha_nz
  have hsingle := (noisy_iterate_norm_sq_expect_le hk (measurable_reblockMassMatrix k n hlam hk)
    (fun X ↦ (reblock_stepProj_posSemidef_and_le_one hlam hk X).1)
    (fun X ↦ (reblock_stepProj_posSemidef_and_le_one hlam hk X).2)
    (reblock_stepProj_ker_eq_zero hlam hk) ha_nz hz_sq hz_zero hK_int hV_int
    hind hA_meas hz_meas hAZ_law hx₀_rng t).2.2
  have hα_le : α ≤ 1 := minPosSingularValue_le_one_of_posSemidef_le_one hPbar_psd hPbar_le
  have hV_nn : 0 ≤ V := by
    dsimp only [V]; rw [noisyStepVariance_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have ht1 : 0 ≤ (1 - α) ^ t * ‖x₀ - xStar‖ ^ 2 :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hα_le) t) (sq_nonneg _)
  have ht2 : 0 ≤ V / α := div_nonneg hV_nn hα_pos.le
  linarith [show (2 / α) * V = 2 * (V / α) by ring]

/-- **Theorem D.2 (`thm:reblock_noisy`)**: Convergence, fixed-point recovery, and variance bound
for ReBlocK-U applied to the noisy linear least-squares problem `\eqref{eq:noisy_prob}` with `k`
i.i.d. samples from `(νa, νz)`:
1. `Pbar.PosSemidef`, `Pbar ≤ 1`, and `0 < α`;
2. Zero-bias and fixed-point characterization `x^{(ρ)} = x^*`;
3. Expectation convergence `‖𝔼[x_T] - x^*‖ ≤ (1 - α)^T ‖x₀ - x^*‖`;
4. Single-iterate mean-square bound `𝔼‖x_T - x^*‖² ≤ 2 (1 - α)^T ‖x₀ - x^*‖² + (2 / α) V`;
5. Tail-averaged mean-square convergence
   `𝔼‖x̄_{T_b, T} - x^*‖² ≤ 2 (1 - α)^{T_b + 1} ‖x₀ - x^*‖² + 4 / (α² (T - T_b)) · V`;
6. Regularized noise variance bound `V ≤ (1 / (4 λ k)) σ_z²` where `σ_z² = k ∫ r² dνz`. -/
theorem reblock_noisy_main_theorem {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) (hk : 1 ≤ k)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj (reblockMassMatrix k n lam)
        (rowBlockMeasure k νa)).toEuclideanLin)
    {Tb T : ℕ} (hTb : Tb < T) :
    let νA := rowBlockMeasure k νa
    let νZ := noiseBlockMeasure k νz
    let M := reblockMassMatrix k n lam
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M νA
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M νA νZ
    let σ_z_sq := ∫ z : EuclideanSpace ℝ (Fin k), ‖z‖ ^ 2 ∂νZ
    Pbar.PosSemidef ∧ Pbar ≤ 1 ∧ 0 < α ∧
      (∀ t, ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin
        ((Z_seq t ω).2 - (A_seq t ω).toEuclideanLin xStar) ∂μ = 0) ∧
      (∀ t x_ρ, x_ρ - xStar ∈ LinearMap.range Pbar.toEuclideanLin →
        Pbar.toEuclideanLin x_ρ =
          ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (Z_seq t ω).2 ∂μ →
        x_ρ = xStar) ∧
      ‖(∫ ω, randBlockIterate M Z_seq x₀ T ω ∂μ) - xStar‖ ≤ (1 - α) ^ T * ‖x₀ - xStar‖ ∧
      ∫ ω, ‖randBlockIterate M Z_seq x₀ T ω - xStar‖ ^ 2 ∂μ ≤
        2 * (1 - α) ^ T * ‖x₀ - xStar‖ ^ 2 + (2 / α) * V ∧
      ∫ ω, ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        2 * (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 4 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V ∧
      σ_z_sq = (k : ℝ) * ∫ r : ℝ, r ^ 2 ∂νz ∧
      V ≤ (1 / (4 * lam * k)) * σ_z_sq := by
  intro νA νZ M Z_seq Pbar α V σ_z_sq
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have := isProbabilityMeasure_noiseBlockMeasure k νz
  have hK_int := integrable_reblock_K_entries hlam hk (νA := νA)
  obtain ⟨hz_sq_ν, hσ_eq⟩ := noiseBlockMeasure_sq_moments k hz_sq
  obtain ⟨hV_int, hV_le⟩ := reblock_noisy_stepVariance_le hlam hk (νA := νA) hz_sq_ν
  obtain ⟨hPbar_psd, hPbar_le, hα_pos, hzero_bias, hfp, hexp, _, htail⟩ :=
    noisy_unified_convergence hk (measurable_reblockMassMatrix k n hlam hk)
      (fun X ↦ (reblock_stepProj_posSemidef_and_le_one hlam hk X).1)
      (fun X ↦ (reblock_stepProj_posSemidef_and_le_one hlam hk X).2)
      (reblock_stepProj_ker_eq_zero hlam hk) ha_nz hz_sq hz_zero hK_int hV_int
      hind hA_meas hz_meas hAZ_law hx₀_rng hTb
  have hα_le : α ≤ 1 := minPosSingularValue_le_one_of_posSemidef_le_one hPbar_psd hPbar_le
  have hV_nn : 0 ≤ V := by
    dsimp only [V]; rw [noisyStepVariance_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have ht1 : 0 ≤ (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hα_le) (Tb + 1)) (sq_nonneg _)
  have hK_pos : (0 : ℝ) < (T - Tb : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTb)
  have ht2 : 0 ≤ 2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V := by positivity
  refine ⟨hPbar_psd, hPbar_le, hα_pos, hzero_bias, hfp, hexp,
    reblock_noisy_iterate_norm_sq_expect_le hlam hk ha_nz hz_sq hz_zero
      hind hA_meas hz_meas hAZ_law hx₀_rng T,
    by linarith [show 4 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V =
      2 * (2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V) by ring],
    hσ_eq, hV_le⟩

end NoisyRBKAndReBlocK

/-! ### 3. Intended-domain non-vacuity witness (`m = 3, n = 2, k = 2`, symmetric `±1` noise) -/

section NoisyWitness

private def noisyWitnessMat : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

private def witnessRho1 : PMF (Fin 3) :=
  PMF.ofFinset (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹) Finset.univ
    (by simp [ENNReal.mul_inv_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)])
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)

private def witnessRho2 : PMF Bool :=
  PMF.ofFinset (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) Finset.univ
    (by simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)

private def witnessRowVec : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦ WithLp.toLp 2 (noisyWitnessMat s)

private def witnessSignVal : Bool → ℝ := fun u ↦ if u then 1 else -1

private def witnessNuA : Measure (EuclideanSpace ℝ (Fin 2)) :=
  witnessRho1.toMeasure.map witnessRowVec

private def witnessNuZ : Measure ℝ := witnessRho2.toMeasure.map witnessSignVal

private lemma isProb_witnessNuA : IsProbabilityMeasure witnessNuA := by
  have : IsProbabilityMeasure witnessRho1.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite witnessRowVec).aemeasurable).mpr inferInstance

private lemma isProb_witnessNuZ : IsProbabilityMeasure witnessNuZ := by
  have : IsProbabilityMeasure witnessRho2.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite witnessSignVal).aemeasurable).mpr inferInstance

private lemma witnessRho1_integral (g : Fin 3 → ℝ) :
    ∫ s, g s ∂witnessRho1.toMeasure = (3 : ℝ)⁻¹ * ∑ s : Fin 3, g s := by
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite (Set.toFinite _) g,
    show (Set.toFinite witnessRho1.support).toFinset = Finset.univ by
      ext s; simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, Finset.mem_univ,
        iff_true, witnessRho1, PMF.ofFinset_apply, ne_eq]; norm_num,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [witnessRho1, PMF.ofFinset_apply, ENNReal.toReal_inv]

private lemma witnessRho2_integral (g : Bool → ℝ) :
    ∫ u, g u ∂witnessRho2.toMeasure = (2 : ℝ)⁻¹ * ∑ u : Bool, g u := by
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite (Set.toFinite _) g,
    show (Set.toFinite witnessRho2.support).toFinset = Finset.univ by
      ext u; simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, Finset.mem_univ,
        iff_true, witnessRho2, PMF.ofFinset_apply, ne_eq]; norm_num,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp [witnessRho2, PMF.ofFinset_apply, ENNReal.toReal_inv]

private lemma witness_hz_zero : ∫ r : ℝ, r ∂witnessNuZ = 0 := by
  change ∫ r : ℝ, id r ∂(witnessRho2.toMeasure.map witnessSignVal) = 0
  rw [integral_map (measurable_of_finite witnessSignVal).aemeasurable aestronglyMeasurable_id,
    show (fun u : Bool ↦ id (witnessSignVal u)) = witnessSignVal from rfl, witnessRho2_integral]
  simp [witnessSignVal]

private lemma witness_hz_sq_int : Integrable (fun r : ℝ ↦ r ^ 2) witnessNuZ := by
  have : IsProbabilityMeasure witnessNuZ := isProb_witnessNuZ
  refine Integrable.of_bound (continuous_pow 2).measurable.aestronglyMeasurable 1 ?_
  rw [MeasureTheory.ae_iff]
  have hsub : {r : ℝ | ¬ ‖r ^ 2‖ ≤ 1} ⊆ (Set.range witnessSignVal)ᶜ := by
    intro r hr; rintro ⟨u, rfl⟩; apply hr
    cases u <;> simp [witnessSignVal]
  refine measure_mono_null hsub ?_
  rw [witnessNuZ, Measure.map_apply (measurable_of_finite witnessSignVal)
    (Set.toFinite (Set.range witnessSignVal)).measurableSet.compl]
  simp [Set.preimage_compl]

private lemma witness_hz_sq_eq : ∫ r : ℝ, r ^ 2 ∂witnessNuZ = 1 := by
  rw [witnessNuZ, integral_map (measurable_of_finite witnessSignVal).aemeasurable
    (continuous_pow 2).measurable.aestronglyMeasurable]
  change ∫ u : Bool, (witnessSignVal u) ^ 2 ∂witnessRho2.toMeasure = 1
  rw [witnessRho2_integral]; simp [witnessSignVal]

private lemma witness_ha_nz : ¬ (∀ᵐ a ∂witnessNuA, a = 0) := by
  have ha_sq_eq : ∫ a : EuclideanSpace ℝ (Fin 2), ‖a‖ ^ 2 ∂witnessNuA = 4 / 3 := by
    rw [witnessNuA, integral_map (measurable_of_finite witnessRowVec).aemeasurable
      (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
    change ∫ s : Fin 3, ‖witnessRowVec s‖ ^ 2 ∂witnessRho1.toMeasure = 4 / 3
    rw [witnessRho1_integral, Fin.sum_univ_three]
    simp only [witnessRowVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, noisyWitnessMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    norm_num
  intro ha0
  have h0 : ∫ a : EuclideanSpace ℝ (Fin 2), ‖a‖ ^ 2 ∂witnessNuA = 0 := by
    have hae : (fun a : EuclideanSpace ℝ (Fin 2) ↦ ‖a‖ ^ 2) =ᵐ[witnessNuA] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ha0] with a ha; simp [ha]
    rw [integral_congr_ae hae, integral_zero]
  linarith [ha_sq_eq]

private lemma witness_ha_pd (w : EuclideanSpace ℝ (Fin 2)) (hw : w ≠ 0) :
    0 < ∫ a : EuclideanSpace ℝ (Fin 2), ⟪a, w⟫_ℝ ^ 2 ∂witnessNuA := by
  have hinner_meas : Measurable (fun a : EuclideanSpace ℝ (Fin 2) ↦ ⟪a, w⟫_ℝ ^ 2) :=
    (Continuous.inner continuous_id continuous_const).measurable.pow_const 2
  rw [witnessNuA, integral_map (measurable_of_finite witnessRowVec).aemeasurable
    hinner_meas.aestronglyMeasurable]
  change 0 < ∫ s : Fin 3, ⟪witnessRowVec s, w⟫_ℝ ^ 2 ∂witnessRho1.toMeasure
  rw [witnessRho1_integral, Fin.sum_univ_three]
  have h01 : 0 ≤ ⟪witnessRowVec 0, w⟫_ℝ ^ 2 ∧ 0 ≤ ⟪witnessRowVec 1, w⟫_ℝ ^ 2 ∧
      0 ≤ ⟪witnessRowVec 2, w⟫_ℝ ^ 2 := ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have hr0 : ⟪witnessRowVec 0, w⟫_ℝ = w 0 := by
    simp [witnessRowVec, noisyWitnessMat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hr1 : ⟪witnessRowVec 1, w⟫_ℝ = w 1 := by
    simp [witnessRowVec, noisyWitnessMat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hsum_pos :
      0 < ⟪witnessRowVec 0, w⟫_ℝ ^ 2 + ⟪witnessRowVec 1, w⟫_ℝ ^ 2 + ⟪witnessRowVec 2, w⟫_ℝ ^ 2 := by
    by_contra hle
    have hle' :
        ⟪witnessRowVec 0, w⟫_ℝ ^ 2 + ⟪witnessRowVec 1, w⟫_ℝ ^ 2 + ⟪witnessRowVec 2, w⟫_ℝ ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (by linarith)
    have hw0 : w 0 = 0 := by
      have : (w 0) ^ 2 = 0 := by rw [← hr0]; nlinarith
      exact sq_eq_zero_iff.mp this
    have hw1 : w 1 = 0 := by
      have : (w 1) ^ 2 = 0 := by rw [← hr1]; nlinarith
      exact sq_eq_zero_iff.mp this
    exact hw (by ext i; fin_cases i <;> assumption)
  positivity

private lemma witness_hpinv_sq :
    Integrable (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖X.pinv‖ ^ 2)
      (rowBlockMeasure 2 witnessNuA) := by
  have : IsProbabilityMeasure witnessNuA := isProb_witnessNuA
  have : IsProbabilityMeasure (rowBlockMeasure 2 witnessNuA) :=
    isProbabilityMeasure_rowBlockMeasure 2 witnessNuA
  let rowOf : (Fin 2 → Fin 3) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Matrix.of fun i j ↦ witnessRowVec (s i) j
  let C : ℝ := ∑ s : Fin 2 → Fin 3, ‖(rowOf s).pinv‖ ^ 2
  have hS₃ :
      ∀ᵐ a ∂witnessNuA,
        a ∈ (Finset.univ.image witnessRowVec : Finset (EuclideanSpace ℝ (Fin 2))) := by
    have hScompl :
        {a : EuclideanSpace ℝ (Fin 2) |
          ¬ a ∈ (Finset.univ.image witnessRowVec : Finset (EuclideanSpace ℝ (Fin 2)))} =
          ((Finset.univ.image witnessRowVec : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))ᶜ := rfl
    have hpre : witnessRowVec ⁻¹'
        ((Finset.univ.image witnessRowVec : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))ᶜ = ∅ := by
      ext s; simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, Set.mem_empty_iff_false, iff_false, not_not]; exact ⟨s, rfl⟩
    rw [ae_iff, hScompl, witnessNuA, Measure.map_apply (measurable_of_finite witnessRowVec)
      (Finset.measurableSet _).compl, hpre, measure_empty]
  have hae_rows :
      ∀ᵐ rows : Fin 2 → EuclideanSpace ℝ (Fin 2) ∂(Measure.pi fun _ : Fin 2 ↦ witnessNuA),
        ∀ i : Fin 2,
          rows i ∈ (Finset.univ.image witnessRowVec : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ witnessNuA) i).quasiMeasurePreserving.ae hS₃
  have hmeas_rowOf : Measurable (fun rows : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
      Matrix.of fun i j ↦ rows i j) :=
    measurable_matrix_iff.mpr fun i j ↦
      (measurable_coord_euclideanSpace 2 j).comp (measurable_pi_apply i)
  have hsupp_map : ∀ᵐ X ∂(rowBlockMeasure 2 witnessNuA), ∃ s : Fin 2 → Fin 3, rowOf s = X := by
    have hset_eq : (Set.range rowOf)ᶜ = {X : Matrix (Fin 2) (Fin 2) ℝ | ¬ ∃ s, rowOf s = X} := rfl
    have hmeas_set : MeasurableSet (Set.range rowOf) :=
      (Set.toFinite (Set.range rowOf)).measurableSet
    rw [MeasureTheory.ae_iff, ← hset_eq, rowBlockMeasure_def,
      Measure.map_apply hmeas_rowOf hmeas_set.compl]
    refine measure_mono_null (fun rows hrows ↦ ?_)
      (by simpa only [MeasureTheory.ae_iff] using hae_rows)
    intro hmem
    apply hrows
    choose s hs using fun i ↦ Finset.mem_image.mp (hmem i)
    refine ⟨s, ?_⟩
    ext i j; simp [rowOf, hs i]
  have hmeas_pinv2 : Measurable (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖X.pinv‖ ^ 2) :=
    (continuous_norm.measurable.pow_const 2).comp (Matrix.measurable_pinv (m := 2) (n := 2))
  refine Integrable.of_bound hmeas_pinv2.aestronglyMeasurable C ?_
  filter_upwards [hsupp_map] with X ⟨s, hs⟩
  rw [← hs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun t : Fin 2 → Fin 3 ↦ ‖(rowOf t).pinv‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)

/-- Concrete intended-domain witness (`m = 3, n = 2, k = 2`, empirical row distribution on
`[[1,0],[0,1],[1,1]]` with `k = 2` i.i.d. draws per step and symmetric `±1` zero-mean noise)
demonstrating joint non-vacuity of all hypotheses and conclusions of `thm:rbk_noisy` and
`thm:reblock_noisy`. -/
theorem noisyLeastSquares_witness_three_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (νa : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure νa)
      (νz : Measure ℝ) (_ : IsProbabilityMeasure νz)
      (A_seq : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ) (z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      let νA := rowBlockMeasure 2 νa
      let νZ := noiseBlockMeasure 2 νz
      let Pbar_rbk := expectedBlockProj (rbkMassMatrix 2 2) νA
      let Pbar_reb := expectedBlockProj (reblockMassMatrix 2 2 1) νA
      let V_rbk := noisyStepVariance (rbkMassMatrix 2 2) νA νZ
      let V_reb := noisyStepVariance (reblockMassMatrix 2 2 1) νA νZ
      xStar ≠ 0 ∧ (∫ r : ℝ, r ∂νz = 0) ∧ (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂νZ = 2) ∧
        Pbar_rbk.PosDef ∧ Pbar_reb.PosDef ∧
        0 < Pbar_rbk.minPosSingularValue ∧ 0 < Pbar_reb.minPosSingularValue ∧
        ‖(∫ ω, randBlockIterate (rbkMassMatrix 2 2)
          (fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)) 0 2 ω ∂μ) -
          xStar‖ ≤ (1 - Pbar_rbk.minPosSingularValue) ^ 2 *
            ‖(0 : EuclideanSpace ℝ (Fin 2)) - xStar‖ ∧
        V_rbk ≤ (∫ X : Matrix (Fin 2) (Fin 2) ℝ, ‖X.pinv‖ ^ 2 ∂νA) * 2 ∧
        ∫ ω, ‖tailAverage (randBlockIterate (reblockMassMatrix 2 2 1)
          (fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)) 0) 0 2 ω -
          xStar‖ ^ 2 ∂μ ≤ 2 * (1 - Pbar_reb.minPosSingularValue) ^ 1 *
            ‖(0 : EuclideanSpace ℝ (Fin 2)) - xStar‖ ^ 2 +
            4 / (Pbar_reb.minPosSingularValue ^ 2 * ((2 - 0 : ℕ) : ℝ)) * V_reb ∧
        V_reb ≤ (1 / (4 * (1 : ℝ) * 2)) * 2 := by
  have : IsProbabilityMeasure witnessNuA := isProb_witnessNuA
  have : IsProbabilityMeasure witnessNuZ := isProb_witnessNuZ
  let νA := rowBlockMeasure 2 witnessNuA
  let νZ := noiseBlockMeasure 2 witnessNuZ
  have : IsProbabilityMeasure νA := isProbabilityMeasure_rowBlockMeasure 2 witnessNuA
  have : IsProbabilityMeasure νZ := isProbabilityMeasure_noiseBlockMeasure 2 witnessNuZ
  let Ω := Matrix (Fin 2) (Fin 2) ℝ × EuclideanSpace ℝ (Fin 2)
  let μ : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ νA.prod νZ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let A_seq : ℕ → (ℕ → Ω) → Matrix (Fin 2) (Fin 2) ℝ := fun t ω ↦ (ω t).1
  let z_seq : ℕ → (ℕ → Ω) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ (ω t).2
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [xStar] at h0
  have hPbar_rbk_pd : (expectedBlockProj (rbkMassMatrix 2 2) νA).PosDef :=
    posDef_expectedBlockProj_of_cov_posDef (hk := by decide) (measurable_rbkMassMatrix 2 2)
      (fun X ↦ (rbk_stepProj_posSemidef_and_le_one X).1)
      (fun X ↦ (rbk_stepProj_posSemidef_and_le_one X).2) rbk_stepProj_ker_eq_zero witness_ha_pd
  have hPbar_reb_pd : (expectedBlockProj (reblockMassMatrix 2 2 1) νA).PosDef :=
    posDef_expectedBlockProj_of_cov_posDef (hk := by decide)
      (measurable_reblockMassMatrix 2 2 zero_lt_one (by decide))
      (fun X ↦ (reblock_stepProj_posSemidef_and_le_one zero_lt_one (by decide) X).1)
      (fun X ↦ (reblock_stepProj_posSemidef_and_le_one zero_lt_one (by decide) X).2)
      (reblock_stepProj_ker_eq_zero zero_lt_one (by decide)) witness_ha_pd
  have hmem_pd {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
      (y : EuclideanSpace ℝ (Fin 2)) : y ∈ LinearMap.range P.toEuclideanLin :=
    ⟨P⁻¹.toEuclideanLin y, WithLp.ofLp_injective 2 <| by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
        Matrix.one_mulVec]⟩
  have hA_meas (t : ℕ) : Measurable (A_seq t) := measurable_fst.comp (measurable_pi_apply t)
  have hz_meas (t : ℕ) : Measurable (z_seq t) := measurable_snd.comp (measurable_pi_apply t)
  have hind_pair : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hAZ_law (t : ℕ) : HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω)) (νA.prod νZ) μ :=
    ⟨((hA_meas t).prodMk (hz_meas t)).aemeasurable, Measure.infinitePi_map_eval _ t⟩
  have hrbk_res := rbk_noisy_main_theorem (by decide : 1 ≤ 2) witness_ha_nz witness_hz_sq_int
    witness_hz_zero witness_hpinv_sq hind_pair hA_meas hz_meas hAZ_law
    (hmem_pd hPbar_rbk_pd (0 - xStar)) (by decide : 0 < 2)
  have hreb_res := reblock_noisy_main_theorem zero_lt_one (by decide : 1 ≤ 2) witness_ha_nz
    witness_hz_sq_int witness_hz_zero hind_pair hA_meas hz_meas hAZ_law
    (hmem_pd hPbar_reb_pd (0 - xStar)) (by decide : 0 < 2)
  have hσ_val : ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂νZ = 2 := by
    rw [hrbk_res.2.2.2.2.2.2.2.2.1, witness_hz_sq_eq]; norm_num
  have hV_rbk := hrbk_res.2.2.2.2.2.2.2.2.2
  have hV_reb := hreb_res.2.2.2.2.2.2.2.2.2
  change noisyStepVariance (rbkMassMatrix 2 2) νA νZ ≤
    (∫ X : Matrix (Fin 2) (Fin 2) ℝ, ‖X.pinv‖ ^ 2 ∂νA) *
      (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂νZ) at hV_rbk
  change noisyStepVariance (reblockMassMatrix 2 2 1) νA νZ ≤
    (1 / (4 * (1 : ℝ) * 2)) * (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂νZ) at hV_reb
  rw [hσ_val] at hV_rbk hV_reb
  refine ⟨ℕ → Ω, inferInstance, μ, hμ_prob, witnessNuA, ‹_›, witnessNuZ, ‹_›, A_seq, z_seq, xStar,
    hxStar_ne, witness_hz_zero, hσ_val, hPbar_rbk_pd, hPbar_reb_pd, hrbk_res.2.2.1,
    hreb_res.2.2.1, hrbk_res.2.2.2.2.2.1, hV_rbk, hreb_res.2.2.2.2.2.2.2.1, hV_reb⟩

end NoisyWitness

end Papers.arxiv_2502_00882
