module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06475.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Error Estimation, Norm Estimation, and QR Updating (`arXiv:2504.06475v2`, Appendix C)

Formalizes Appendix C (`sec:approx`) of Camaño–Epperly–Tropp under standard Lean axioms:
1. Deterministic leave-one-out (LOO) identity (`loo_inv_colNormSq_eq`, `looErrorEstSq_eq_of_qr`).
2. Theorem 4 (`thm:loo`): `loo_error_est_unbiased_and_ge`,
   `loo_error_est_unbiased_and_ge_of_rank_eq`.
3. Proposition 5 (Girard–Hutchinson norm estimation): `normEst_eq_of_qr`, `normEstSq_unbiased`,
   `variance_normEstSq_eq_div` (`O(1 / p)` variance decay).
4. Section C.3 (`app:qr-updating`): `block_qr_update_orthonormal_and_eq` (with `Z := Y' - Q * R'`,
   correcting the `Y - Q R'` typo in `report.tex:1299`), `block_upper_inv_conjTranspose`, and
   `looErrorEstSq_block_upper_eq`.
5. Concrete `Fin 2 × Fin 2` non-vacuity witnesses for isotropy, Theorem 4, Proposition 5, and C.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped ENNReal InnerProductSpace Matrix
open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Deterministic Leave-One-Out Identity -/

section DeterministicLOO

/-- Matrix formed by deleting column `i` of `Y : Matrix (Fin M) (Fin (p + 1)) ℂ`. -/
def removeCol {M p : ℕ} (Y : Matrix (Fin M) (Fin (p + 1)) ℂ) (i : Fin (p + 1)) :
    Matrix (Fin M) (Fin p) ℂ := Y.submatrix id i.succAbove

/-- Definitional unfolding of `removeCol`. -/
theorem removeCol_def {M p : ℕ} (Y : Matrix (Fin M) (Fin (p + 1)) ℂ) (i : Fin (p + 1)) :
    removeCol Y i = Y.submatrix id i.succAbove := by rfl

/-- Entrywise evaluation of `removeCol`. -/
@[simp] theorem removeCol_apply {M p : ℕ} (Y : Matrix (Fin M) (Fin (p + 1)) ℂ) (i : Fin (p + 1))
    (r : Fin M) (j : Fin p) : removeCol Y i r j = Y r (i.succAbove j) := by rfl

/-- Deleting column `i` commutes with left matrix multiplication. -/
theorem mul_removeCol {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Ω : Matrix (Fin N) (Fin (p + 1)) ℂ) (i : Fin (p + 1)) :
    A * removeCol Ω i = removeCol (A * Ω) i := by
  ext r j; simp [Matrix.mul_apply, removeCol_apply]

private lemma star_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (A : Matrix m n ℂ) (w : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ u) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul, Matrix.conjTranspose_apply, star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma star_dotProduct_self_eq {m : Type*} [Fintype m] (v : m → ℂ) :
    star v ⬝ᵥ v = ((∑ r : m, ‖v r‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma normSq_mulVec_of_orthonormalCols {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {Q : Matrix m k ℂ} (hQ : Qᴴ * Q = 1) (g : k → ℂ) :
    ∑ r : m, ‖(Q *ᵥ g) r‖ ^ 2 = ∑ j : k, ‖g j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← star_dotProduct_self_eq, ← star_dotProduct_self_eq,
    star_dotProduct_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

private lemma mulVec_insertNth_zero {M p : ℕ} (Y : Matrix (Fin M) (Fin (p + 1)) ℂ)
    (i : Fin (p + 1)) (z : Fin p → ℂ) :
    Y *ᵥ i.insertNth 0 z = removeCol Y i *ᵥ z := by
  ext r; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i,
    Fin.insertNth_apply_same, mul_zero, Fin.insertNth_apply_succAbove, zero_add, removeCol_apply]

private lemma isUnit_det_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    {R : Matrix k k ℂ} (hR : IsUnit R.det) : IsUnit (Rᴴ).det := by
  rw [Matrix.det_conjTranspose]
  exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hR))

/-- Deterministic leave-one-out identity (Epperly–Tropp 2024): for any `Y = Q * R` with
`Qᴴ * Q = 1` and `IsUnit R.det`, letting `G = (Rᴴ)⁻¹`, `(∑ j, ‖G j i‖ ^ 2)⁻¹` equals the
squared residual norm `‖(1 - colProj (removeCol Y i)) *ᵥ Y_i‖₂²`. -/
theorem loo_inv_colNormSq_eq {M p : ℕ} (Y Q : Matrix (Fin M) (Fin (p + 1)) ℂ)
    (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)
    (hQ : Qᴴ * Q = 1) (hR : IsUnit R.det) (hQR : Y = Q * R) (i : Fin (p + 1)) :
    let G := (Rᴴ)⁻¹
    (∑ j : Fin (p + 1), ‖G j i‖ ^ 2)⁻¹ =
      ∑ r : Fin M, ‖((1 - Matrix.colProj (removeCol Y i)) *ᵥ (fun m ↦ Y m i)) r‖ ^ 2 := by
  intro G
  have hRconj : IsUnit (Rᴴ).det := isUnit_det_conjTranspose hR
  have hRHG : Rᴴ * G = 1 := Matrix.mul_nonsing_inv Rᴴ hRconj
  have hGRH : G * Rᴴ = 1 := Matrix.nonsing_inv_mul Rᴴ hRconj
  set y : Fin M → ℂ := fun m ↦ Y m i
  set P : Matrix (Fin M) (Fin M) ℂ := Matrix.colProj (removeCol Y i)
  set v : Fin M → ℂ := (1 - P) *ᵥ y
  set g : Fin (p + 1) → ℂ := fun j ↦ G j i
  set u : Fin M → ℂ := Q *ᵥ g
  rcases (show (Matrix.colProj (removeCol Y i)).toEuclideanLin (WithLp.toLp 2 y) ∈
      LinearMap.range (removeCol Y i).toEuclideanLin by
    rw [Matrix.toEuclideanLin_colProj]; exact Submodule.starProjection_apply_mem _ _) with ⟨z0, hz0⟩
  have hPy : P *ᵥ y = removeCol Y i *ᵥ z0.ofLp := by
    simpa [P, Matrix.toLpLin_apply] using (congrArg WithLp.ofLp hz0).symm
  have hy_single : y = Y *ᵥ Pi.single i (1 : ℂ) := by ext r; simp [y, Matrix.mulVec_single]
  set w : Fin (p + 1) → ℂ := Pi.single i (1 : ℂ) - i.insertNth 0 z0.ofLp
  have hv_eq_Yw : v = Y *ᵥ w := by
    have hv_sub : v = y - P *ᵥ y := by dsimp [v]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hv_sub, hPy, hy_single, ← mulVec_insertNth_zero Y i z0.ofLp, ← Matrix.mulVec_sub]
  have hQQY : (Q * Qᴴ) * Y = Y := by
    rw [hQR, ← Matrix.mul_assoc, Matrix.mul_assoc Q Qᴴ Q, hQ, Matrix.mul_one]
  have hQQ_fac : Q * Qᴴ = (Q * G) * Yᴴ := by
    calc Q * Qᴴ = Q * (G * Rᴴ) * Qᴴ := by rw [hGRH, Matrix.mul_one]
      _ = (Q * G) * (Q * R)ᴴ := by rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = (Q * G) * Yᴴ := by rw [hQR]
  have hYHv_other : ∀ j : Fin p, (Yᴴ *ᵥ v) (i.succAbove j) = 0 := fun j ↦ by
    have hortho : (removeCol Y i)ᴴ * (1 - P) = 0 := by
      have h0 := congrArg Matrix.conjTranspose (Matrix.one_sub_colProj_mul_self (removeCol Y i))
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_colProj, Matrix.conjTranspose_zero] at h0
    have hrow : (Yᴴ *ᵥ v) (i.succAbove j) = ((removeCol Y i)ᴴ *ᵥ v) j := by
      simp [Matrix.mulVec, dotProduct, removeCol_apply]
    rw [hrow]; change (((removeCol Y i)ᴴ *ᵥ ((1 - P) *ᵥ y)) j) = 0
    rw [Matrix.mulVec_mulVec, hortho, Matrix.zero_mulVec, Pi.zero_apply]
  have hYHv_i : (Yᴴ *ᵥ v) i = ((∑ r : Fin M, ‖v r‖ ^ 2 : ℝ) : ℂ) := by
    have hPidem : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_colProj]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.colProj_mul_self (removeCol Y i), P]; abel
    calc (Yᴴ *ᵥ v) i = star y ⬝ᵥ v := by
          simp [y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      _ = star y ⬝ᵥ (((1 - P)ᴴ * (1 - P)) *ᵥ y) := by rw [hPidem]
      _ = star v ⬝ᵥ v := by rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec]; simp [v]
      _ = ((∑ r : Fin M, ‖v r‖ ^ 2 : ℝ) : ℂ) := star_dotProduct_self_eq v
  set c : ℝ := ∑ r : Fin M, ‖v r‖ ^ 2
  have hYHv : Yᴴ *ᵥ v = (c : ℂ) • Pi.single i (1 : ℂ) := by
    ext k; by_cases hk : k = i
    · subst hk; simpa [c] using hYHv_i
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [hYHv_other j, Fin.succAbove_ne]
  have hg : G *ᵥ Pi.single i (1 : ℂ) = g := by ext j; simp [g, Matrix.mulVec_single]
  have hv_smul_u : v = (c : ℂ) • u := by
    calc v = (Q * Qᴴ) *ᵥ v := by rw [hv_eq_Yw, Matrix.mulVec_mulVec, hQQY]
      _ = ((Q * G) * Yᴴ) *ᵥ v := by rw [hQQ_fac]
      _ = Q *ᵥ (G *ᵥ (Yᴴ *ᵥ v)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (c : ℂ) • u := by rw [hYHv, Matrix.mulVec_smul, hg, Matrix.mulVec_smul]
  have hYHu : Yᴴ *ᵥ u = Pi.single i (1 : ℂ) := by
    calc Yᴴ *ᵥ u = (Q * R)ᴴ *ᵥ (Q *ᵥ g) := by rw [hQR]
      _ = (Rᴴ * (Qᴴ * Q)) *ᵥ g := by
          rw [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Rᴴ * G) *ᵥ Pi.single i 1 := by rw [hQ, Matrix.mul_one, ← hg, ← Matrix.mulVec_mulVec]
      _ = Pi.single i 1 := by rw [hRHG, Matrix.one_mulVec]
  have huv : star u ⬝ᵥ v = 1 := by
    rw [hv_eq_Yw, star_dotProduct_mulVec, hYHu]; simp [dotProduct, Pi.single_apply, w]
  have hc_pos : 0 < c := by
    by_contra hc_le
    have hc0 : c = 0 := le_antisymm (not_lt.mp hc_le) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
    have hv0 : v = 0 := by rw [hv_smul_u, hc0, Complex.ofReal_zero, zero_smul]
    rw [hv0, dotProduct_zero] at huv; exact zero_ne_one huv
  set s : ℝ := ∑ j : Fin (p + 1), ‖g j‖ ^ 2
  have hc_eq : c = c ^ 2 * s := by
    calc c = ∑ r : Fin M, ‖v r‖ ^ 2 := rfl
      _ = ∑ r : Fin M, ‖(c : ℂ) * u r‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hv_smul_u]; rfl
      _ = c ^ 2 * ∑ r : Fin M, ‖u r‖ ^ 2 := by
          simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow,
            ← Finset.mul_sum]
      _ = c ^ 2 * s := by rw [normSq_mulVec_of_orthonormalCols hQ g]
  exact inv_eq_of_mul_eq_one_right (by
    simpa [mul_comm] using mul_left_cancel₀ hc_pos.ne' (by linarith : c * (c * s) = c * 1))

/-- `looErrorEstSq R` equals the average of the squared leave-one-out projection residuals, and
depends only on `Y = Q * R` (not on the choice of QR factorization). -/
theorem looErrorEstSq_eq_of_qr {M p : ℕ} (Y Q : Matrix (Fin M) (Fin (p + 1)) ℂ)
    (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)
    (hQ : Qᴴ * Q = 1) (hR : IsUnit R.det) (hQR : Y = Q * R) :
    looErrorEstSq R = (1 / (p + 1 : ℝ)) *
      ∑ i : Fin (p + 1), ∑ r : Fin M,
        ‖((1 - Matrix.colProj (removeCol Y i)) *ᵥ (fun m ↦ Y m i)) r‖ ^ 2 := by
  rw [looErrorEstSq_def]; push_cast; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ loo_inv_colNormSq_eq Y Q R hQ hR hQR i

/-- Two full-column-rank QR factorizations of `Y` produce the same `looErrorEstSq`. -/
theorem looErrorEstSq_eq_of_qr_eq {M p : ℕ} (Y Q₁ Q₂ : Matrix (Fin M) (Fin (p + 1)) ℂ)
    (R₁ R₂ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)
    (hQ₁ : Q₁ᴴ * Q₁ = 1) (hR₁ : IsUnit R₁.det) (hQR₁ : Y = Q₁ * R₁)
    (hQ₂ : Q₂ᴴ * Q₂ = 1) (hR₂ : IsUnit R₂.det) (hQR₂ : Y = Q₂ * R₂) :
    looErrorEstSq R₁ = looErrorEstSq R₂ := by
  rw [looErrorEstSq_eq_of_qr Y Q₁ R₁ hQ₁ hR₁ hQR₁, looErrorEstSq_eq_of_qr Y Q₂ R₂ hQ₂ hR₂ hQR₂]

/-- Every full-column-rank matrix `Y : Matrix (Fin M) (Fin k) ℂ` admits a thin QR factorization
`Y = Q * R` with `Qᴴ * Q = 1`, upper-triangular `R`, and `IsUnit R.det`. -/
theorem exists_thin_qr_of_rank_eq {M k : ℕ} {Y : Matrix (Fin M) (Fin k) ℂ}
    (hrank : Y.rank = k) :
    ∃ (Q : Matrix (Fin M) (Fin k) ℂ) (R : Matrix (Fin k) (Fin k) ℂ),
      Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ IsUnit R.det ∧ Y = Q * R := by
  let v : Fin k → EuclideanSpace ℂ (Fin M) := fun j ↦ WithLp.toLp 2 (fun r ↦ Y r j)
  have hv_span : LinearMap.range Y.toEuclideanLin = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hsum : Y.toEuclideanLin x = ∑ j : Fin k, x.ofLp j • v j := by
        ext r; simp [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]; rintro y ⟨j, rfl⟩
      exact ⟨WithLp.toLp 2 (Pi.single j 1), by
        ext r; simp [v, Matrix.toLpLin_apply, Matrix.mulVec_single]⟩
  have hfinrank : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = k := by
    rw [← hv_span, ← Y.rank_eq_finrank_range_toEuclideanLin, hrank]
  have hli : LinearIndependent ℂ v :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by simp [Set.finrank, hfinrank])
  let q : Fin k → EuclideanSpace ℂ (Fin M) := InnerProductSpace.gramSchmidtNormed ℂ v
  have hq_ortho : Orthonormal ℂ q := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  let Q : Matrix (Fin M) (Fin k) ℂ := Matrix.of fun r c ↦ q c r
  let R : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ ⟪q i, v j⟫_ℂ
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    have hij := (orthonormal_iff_ite.mp hq_ortho) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hij
    simpa [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.one_apply, eq_comm, mul_comm] using hij
  have hRut : R.IsUpperTriangular := fun i j hij ↦ by
    have htri := InnerProductSpace.gramSchmidt_inv_triangular ℂ v (show j < i from hij)
    simp only [R, Matrix.of_apply, q, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      htri, mul_zero]
  have hQR : Y = Q * R := by
    have hspan_q : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range q) := by
      rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    have hb : ∀ j : Fin k, v j = ∑ i : Fin k, ⟪q i, v j⟫_ℂ • q i := fun j ↦ by
      have hvj : v j ∈ Submodule.span ℂ (Set.range q) :=
        hspan_q ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hvj
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪q i, ∑ l : Fin k, c l • q l⟫_ℂ = c i := by
        simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp hq_ortho]
      rw [hinner]
    ext r j; simpa [v, Q, R, Matrix.mul_apply, mul_comm] using
      congrArg (fun x : EuclideanSpace ℂ (Fin M) ↦ x r) (hb j)
  have hRrank : R.rank = k := le_antisymm (by simpa using R.rank_le_card_width)
    (by calc k = Y.rank := hrank.symm
      _ ≤ R.rank := by rw [hQR]; exact Matrix.rank_mul_le_right Q R)
  have hRdet : IsUnit R.det := by
    have hrange_top : LinearMap.range R.toEuclideanLin = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [← R.rank_eq_finrank_range_toEuclideanLin, hRrank, finrank_euclideanSpace_fin])
    obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective R.toEuclideanLin hrange_top
    let Sm : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.of fun i j ↦ (S (WithLp.toLp 2 (Pi.single j 1))).ofLp i
    have hRS : R * Sm = 1 := by
      ext i j
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin k) ↦ x.ofLp i)
        (LinearMap.congr_fun hS (WithLp.toLp 2 (Pi.single j 1)))
      simpa [Sm, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, eq_comm] using h1
    exact isUnit_iff_exists_inv.mpr ⟨Sm.det, by rw [← Matrix.det_mul, hRS, Matrix.det_one]⟩
  exact ⟨Q, R, hQ, hRut, hRdet, hQR⟩

end DeterministicLOO

/-! ### 2. Isotropy and Expected Squared Norm -/

section IsotropicVector

private lemma normSq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma integrable_mul_conj_of_isIsotropicColLaw {N : ℕ} {μ : Measure (Fin N → ℂ)}
    (hμ : IsIsotropicColLaw μ) (a b : Fin N) :
    Integrable (fun ω : Fin N → ℂ ↦ ω a * star (ω b)) μ := by
  have hmem := ((isIsotropicColLaw_def μ).mp hμ).2.1
  exact (hmem a).integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hmem b))

private lemma mulVec_mul_conj_expand {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℂ) (r : Fin M) :
    (fun ω : Fin N → ℂ ↦ (B *ᵥ ω) r * star ((B *ᵥ ω) r)) =
      fun ω ↦ ∑ a : Fin N, ∑ b : Fin N, (B r a * star (B r b)) * (ω a * star (ω b)) := by
  funext ω; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma integrable_mulVec_mul_conj {M N : ℕ} {μ : Measure (Fin N → ℂ)}
    (hμ : IsIsotropicColLaw μ) (B : Matrix (Fin M) (Fin N) ℂ) (r : Fin M) :
    Integrable (fun ω : Fin N → ℂ ↦ (B *ᵥ ω) r * star ((B *ᵥ ω) r)) μ := by
  rw [mulVec_mul_conj_expand B r]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_conj_of_isIsotropicColLaw hμ a b).const_mul _

private lemma sum_normSq_mulVec_le {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℂ) (v : Fin N → ℂ) :
    ∑ r : Fin M, ‖(B *ᵥ v) r‖ ^ 2 ≤ Matrix.matrixFrobNorm B ^ 2 * ∑ a : Fin N, ‖v a‖ ^ 2 := by
  calc ∑ r : Fin M, ‖(B *ᵥ v) r‖ ^ 2
      ≤ ∑ r : Fin M, (∑ a : Fin N, ‖B r a‖ * ‖v a‖) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [Matrix.mulVec, dotProduct, norm_mul] using
            norm_sum_le Finset.univ (fun a ↦ B r a * v a)
    _ ≤ ∑ r : Fin M, (∑ a : Fin N, ‖B r a‖ ^ 2) * (∑ a : Fin N, ‖v a‖ ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = Matrix.matrixFrobNorm B ^ 2 * ∑ a : Fin N, ‖v a‖ ^ 2 := by
          rw [← Finset.sum_mul, Matrix.matrixFrobNorm_sq]

/-- For any isotropic column law `μ` and matrix `B`, `ω ↦ ∑ r, ‖(B *ᵥ ω) r‖ ^ 2` is
`μ`-integrable. -/
theorem integrable_normSq_mulVec_of_isIsotropicColLaw {M N : ℕ} {μ : Measure (Fin N → ℂ)}
    (hμ : IsIsotropicColLaw μ) (B : Matrix (Fin M) (Fin N) ℂ) :
    Integrable (fun ω : Fin N → ℂ ↦ ∑ r : Fin M, ‖(B *ᵥ ω) r‖ ^ 2) μ := by
  refine integrable_finsetSum _ fun r _ ↦ ?_
  rw [show (fun ω : Fin N → ℂ ↦ ‖(B *ᵥ ω) r‖ ^ 2) =
      fun ω ↦ Complex.reCLM ((B *ᵥ ω) r * star ((B *ᵥ ω) r)) from
    funext fun _ ↦ normSq_eq_re_mul_star _]
  exact Complex.reCLM.integrable_comp (integrable_mulVec_mul_conj hμ B r)

/-- Expected squared norm under an isotropic vector: `∫ ω, ∑ r, ‖(B *ᵥ ω) r‖ ^ 2 ∂μ = ‖B‖_F²`. -/
theorem integral_normSq_mulVec_of_isIsotropicColLaw {M N : ℕ} {μ : Measure (Fin N → ℂ)}
    (hμ : IsIsotropicColLaw μ) (B : Matrix (Fin M) (Fin N) ℂ) :
    ∫ ω : Fin N → ℂ, ∑ r : Fin M, ‖(B *ᵥ ω) r‖ ^ 2 ∂μ = Matrix.matrixFrobNorm B ^ 2 := by
  have hiso := ((isIsotropicColLaw_def μ).mp hμ).2.2
  have hprod := integrable_mul_conj_of_isIsotropicColLaw hμ
  have hrow : ∀ r : Fin M,
      ∫ ω : Fin N → ℂ, ‖(B *ᵥ ω) r‖ ^ 2 ∂μ = ∑ a : Fin N, ‖B r a‖ ^ 2 := fun r ↦ by
    rw [show (fun ω : Fin N → ℂ ↦ ‖(B *ᵥ ω) r‖ ^ 2) =
        fun ω ↦ Complex.reCLM ((B *ᵥ ω) r * star ((B *ᵥ ω) r)) from
      funext fun _ ↦ normSq_eq_re_mul_star _,
      Complex.reCLM.integral_comp_comm (integrable_mulVec_mul_conj hμ B r)]
    have hCint : ∫ ω : Fin N → ℂ, (B *ᵥ ω) r * star ((B *ᵥ ω) r) ∂μ =
        ∑ a : Fin N, B r a * star (B r a) := by
      rw [mulVec_mul_conj_expand B r, integral_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun b _ ↦ (hprod a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ (hprod a b).const_mul _]
      simp_rw [integral_const_mul, hiso a]; simp
    rw [hCint]
    change (∑ a : Fin N, B r a * star (B r a)).re = _
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (normSq_eq_re_mul_star (B r a)).symm
  rw [integral_finsetSum _ fun r _ ↦ by
    rw [show (fun ω : Fin N → ℂ ↦ ‖(B *ᵥ ω) r‖ ^ 2) =
        fun ω ↦ Complex.reCLM ((B *ᵥ ω) r * star ((B *ᵥ ω) r)) from
      funext fun _ ↦ normSq_eq_re_mul_star _]
    exact Complex.reCLM.integrable_comp (integrable_mulVec_mul_conj hμ B r)]
  simp_rw [hrow, ← Matrix.matrixFrobNorm_sq]

/-- If every coordinate of `ω` lies in `L⁴(μ)`, then `ω ↦ ∑ r, ‖(B *ᵥ ω) r‖ ^ 2` lies in
`L²(μ)`. -/
theorem memLp_normSq_mulVec_of_memLp_four {M N : ℕ} {μ : Measure (Fin N → ℂ)}
    (h4 : ∀ a : Fin N, MemLp (fun ω : Fin N → ℂ ↦ ω a) 4 μ)
    (B : Matrix (Fin M) (Fin N) ℂ) :
    MemLp (fun ω : Fin N → ℂ ↦ ∑ r : Fin M, ‖(B *ᵥ ω) r‖ ^ 2) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hsq : ∀ a : Fin N, MemLp (fun ω : Fin N → ℂ ↦ ‖ω a‖ ^ 2) 2 μ := fun a ↦ by
    simpa [sq, Pi.mul_def] using (h4 a).norm.mul (h4 a).norm
  have hsum_sq : MemLp (fun ω : Fin N → ℂ ↦ Matrix.matrixFrobNorm B ^ 2 * ∑ a : Fin N, ‖ω a‖ ^ 2)
      2 μ := (memLp_finsetSum Finset.univ fun a _ ↦ hsq a).const_mul _
  have hmeas : Measurable (fun ω : Fin N → ℂ ↦ ∑ r : Fin M, ‖(B *ᵥ ω) r‖ ^ 2) := by
    refine Finset.measurable_sum _ fun r _ ↦ Measurable.pow_const (Measurable.norm ?_) 2
    change Measurable (fun ω : Fin N → ℂ ↦ ∑ a : Fin N, B r a * ω a)
    exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)
  refine hsum_sq.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact sum_normSq_mulVec_le B ω

end IsotropicVector

/-! ### 3. Theorem 4 (`thm:loo`): Leave-One-Out Error Estimation -/

section Theorem4LOO

/-- Rank-`k` randomized QB MSE `Err_k² = 𝔼[‖A - QB(A, Ω)‖_F²]` for i.i.d. columns `~ μ`. -/
def randomizedQBMSE {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (μ : Measure (Fin N → ℂ)) (k : ℕ) : ℝ :=
  ∫ Ω, Matrix.matrixFrobNorm
    (A - randomizedQB A (Matrix.of fun r c ↦ Ω c r)) ^ 2 ∂(Measure.pi fun _ : Fin k ↦ μ)

/-- Definitional unfolding of `randomizedQBMSE`. -/
theorem randomizedQBMSE_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (μ : Measure (Fin N → ℂ)) (k : ℕ) :
    randomizedQBMSE A μ k =
      ∫ Ω, Matrix.matrixFrobNorm
        (A - randomizedQB A (Matrix.of fun r c ↦ Ω c r)) ^ 2 ∂(Measure.pi fun _ : Fin k ↦ μ) := by
  rfl

/-- Nonnegativity of `randomizedQBMSE`. -/
theorem randomizedQBMSE_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (μ : Measure (Fin N → ℂ)) (k : ℕ) : 0 ≤ randomizedQBMSE A μ k := by
  rw [randomizedQBMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- When `A = 0`, `randomizedQBMSE` vanishes. -/
@[simp] theorem randomizedQBMSE_zero_left {M N : ℕ} (μ : Measure (Fin N → ℂ)) (k : ℕ) :
    randomizedQBMSE (0 : Matrix (Fin M) (Fin N) ℂ) μ k = 0 := by simp [randomizedQBMSE_def]

private def colMat {N k : ℕ} (X : Fin k → Fin N → ℂ) : Matrix (Fin N) (Fin k) ℂ :=
  Matrix.of fun r c ↦ X c r

private lemma continuous_colMat {N k : ℕ} : Continuous (@colMat N k) :=
  continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply r).comp (continuous_apply c)

private lemma continuous_removeCol_colMat {N p : ℕ} (i : Fin (p + 1)) :
    Continuous (fun X : Fin (p + 1) → Fin N → ℂ ↦ removeCol (colMat X) i) :=
  continuous_pi fun r ↦ continuous_pi fun j ↦
    (continuous_apply r).comp (continuous_apply (i.succAbove j))

private lemma measurable_frob_sub_qb_of {α : Type*} [MeasurableSpace α] {M N k : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ) {F : α → Matrix (Fin N) (Fin k) ℂ} (hF : Measurable F) :
    Measurable (fun x ↦ Matrix.matrixFrobNorm (A - randomizedQB A (F x)) ^ 2) :=
  (measurable_matrixFrobNorm_sub_randomizedQB_sq A).comp hF

private lemma integrable_frob_sub_qb_of {α : Type*} [MeasurableSpace α] {M N k : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ) {ν : Measure α} [IsFiniteMeasure ν]
    {F : α → Matrix (Fin N) (Fin k) ℂ} (hF : Measurable F) :
    Integrable (fun x ↦ Matrix.matrixFrobNorm (A - randomizedQB A (F x)) ^ 2) ν :=
  Integrable.of_bound (measurable_frob_sub_qb_of A hF).aestronglyMeasurable
    (Matrix.matrixFrobNorm A ^ 2) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact matrixFrobNorm_sub_randomizedQB_sq_le_self A _)

/-- Any `Ω` with mutually independent columns distributed according to `μ` attains
`randomizedQBMSE A μ k`. -/
theorem randomizedQBMSE_eq_integral_of_iIndepFun {ΩSpace : Type*} [MeasurableSpace ΩSpace]
    {P : Measure ΩSpace} {M N k : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Measure (Fin N → ℂ)}
    {Ω : ΩSpace → Matrix (Fin N) (Fin k) ℂ}
    (hIndep : iIndepFun (fun c ω r ↦ Ω ω r c) P)
    (hLaw : ∀ c : Fin k, HasLaw (fun ω r ↦ Ω ω r c) μ P) :
    ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2 ∂P = randomizedQBMSE A μ k := by
  have hPi := hIndep.hasLaw_pi hLaw
  have hcomp : (fun ω ↦ Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2) =
      (fun X : Fin k → Fin N → ℂ ↦ Matrix.matrixFrobNorm (A - randomizedQB A (colMat X)) ^ 2) ∘
        fun ω c r ↦ Ω ω r c := rfl
  rw [randomizedQBMSE_def, hcomp, hPi.integral_comp
    (measurable_frob_sub_qb_of A continuous_colMat.measurable).aestronglyMeasurable]
  rfl

private lemma range_mul_removeCol_le {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Ω : Matrix (Fin N) (Fin (p + 1)) ℂ) (i : Fin (p + 1)) :
    LinearMap.range (A * removeCol Ω i).toEuclideanLin ≤
      LinearMap.range (A * Ω).toEuclideanLin := by
  rintro y ⟨x, rfl⟩
  exact ⟨WithLp.toLp 2 (i.insertNth 0 x.ofLp), by
    ext r; simp only [Matrix.toLpLin_apply, mul_removeCol, ← mulVec_insertNth_zero]⟩

private lemma pi_integral_removeCol_eq {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (p + 1) → Measure (Fin N → ℂ)) [∀ c, IsProbabilityMeasure (μ c)]
    (i : Fin (p + 1)) :
    ∫ X : Fin (p + 1) → Fin N → ℂ,
      Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (colMat X) i)) ^ 2 ∂(Measure.pi μ) =
      ∫ Y' : Fin p → Fin N → ℂ,
        Matrix.matrixFrobNorm (A - randomizedQB A (colMat Y')) ^ 2
        ∂(Measure.pi fun j ↦ μ (i.succAbove j)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin N → ℂ) i
  have hmp_snd : MeasurePreserving (Prod.snd ∘ e) (Measure.pi μ)
      (Measure.pi fun j ↦ μ (i.succAbove j)) :=
    measurePreserving_snd.comp (measurePreserving_piFinSuccAbove μ i)
  rw [← hmp_snd.map_eq, integral_map hmp_snd.measurable.aemeasurable
    (measurable_frob_sub_qb_of A continuous_colMat.measurable).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  have hmat : colMat ((Prod.snd ∘ e) X) = removeCol (colMat X) i := by
    ext r j; simp [colMat, e, removeCol_apply, Fin.removeNth_apply]
  simp only [Function.comp_apply]; rw [← hmat]; rfl

/-- Monotonicity of `randomizedQBMSE` in the sketch dimension: `Err_{p+1}² ≤ Err_p²`. -/
theorem randomizedQBMSE_succ_le {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Measure (Fin N → ℂ)} [IsProbabilityMeasure μ] :
    randomizedQBMSE A μ (p + 1) ≤ randomizedQBMSE A μ p := by
  rw [randomizedQBMSE_def, randomizedQBMSE_def]
  change (∫ X : Fin (p + 1) → Fin N → ℂ,
      Matrix.matrixFrobNorm (A - randomizedQB A (colMat X)) ^ 2
      ∂(Measure.pi fun _ : Fin (p + 1) ↦ μ)) ≤
    ∫ Y' : Fin p → Fin N → ℂ,
      Matrix.matrixFrobNorm (A - randomizedQB A (colMat Y')) ^ 2
      ∂(Measure.pi fun _ : Fin p ↦ μ)
  rw [← pi_integral_removeCol_eq A (fun _ ↦ μ) (Fin.last p)]
  refine integral_mono (integrable_frob_sub_qb_of A continuous_colMat.measurable)
    (integrable_frob_sub_qb_of A (continuous_removeCol_colMat (Fin.last p)).measurable) fun X ↦ ?_
  simp only [randomizedQB_def, mul_removeCol]
  exact matrixFrobNorm_sub_colProj_sq_mono
    (by rw [← mul_removeCol]; exact range_mul_removeCol_le A (colMat X) (Fin.last p)) A

private def looTerm {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (i : Fin (p + 1))
    (X : Fin (p + 1) → Fin N → ℂ) : ℝ :=
  ∑ r : Fin M,
    ‖((1 - Matrix.colProj (removeCol (A * colMat X) i)) *ᵥ (fun m ↦ (A * colMat X) m i)) r‖ ^ 2

private lemma looTerm_symm_eq {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (i : Fin (p + 1))
    (v : Fin N → ℂ) (Y' : Fin p → Fin N → ℂ) :
    looTerm A i
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin N → ℂ) i).symm (v, Y')) =
      ∑ r : Fin M, ‖((A - randomizedQB A (colMat Y')) *ᵥ v) r‖ ^ 2 := by
  have hcol_i : (fun m ↦ (A * colMat ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (p + 1) ↦ Fin N → ℂ) i).symm (v, Y'))) m i) = A *ᵥ v := by
    ext m; simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hrem_i : removeCol (A * colMat ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (p + 1) ↦ Fin N → ℂ) i).symm (v, Y'))) i = A * colMat Y' := by
    ext m j; simp [colMat, removeCol_apply, Matrix.mul_apply]
  simp only [looTerm, hcol_i, hrem_i, Matrix.mulVec_mulVec, randomizedQB_def, Matrix.sub_mul,
    Matrix.one_mul]

private lemma measurable_looTerm {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (i : Fin (p + 1)) :
    Measurable (looTerm A i) := by
  refine Finset.measurable_sum _ fun r _ ↦ Measurable.pow_const (Measurable.norm ?_) 2
  have hrem : Measurable (fun X : Fin (p + 1) → Fin N → ℂ ↦
      1 - Matrix.colProj (removeCol (A * colMat X) i)) :=
    (continuous_const.sub continuous_id).measurable.comp (Matrix.measurable_colProj.comp
      (continuous_pi fun m ↦ continuous_pi fun j ↦ (continuous_apply (i.succAbove j)).comp <|
        (continuous_apply m).comp (continuous_const.matrix_mul continuous_colMat)).measurable)
  have hcol : Continuous (fun X : Fin (p + 1) → Fin N → ℂ ↦ fun m ↦ (A * colMat X) m i) :=
    continuous_pi fun m ↦ (continuous_apply i).comp <|
      (continuous_apply m).comp (continuous_const.matrix_mul continuous_colMat)
  change Measurable (fun X ↦ ∑ t : Fin M,
    (1 - Matrix.colProj (removeCol (A * colMat X) i)) r t * (A * colMat X) t i)
  exact Finset.measurable_sum _ fun t _ ↦ Measurable.mul
    ((measurable_pi_apply t).comp ((measurable_pi_apply r).comp hrem))
    ((continuous_apply t).comp hcol).measurable

private lemma integrable_looTerm {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Fin (p + 1) → Measure (Fin N → ℂ)} (hIso : ∀ c, IsIsotropicColLaw (μ c))
    (i : Fin (p + 1)) : Integrable (looTerm A i) (Measure.pi μ) := by
  have : ∀ c, IsProbabilityMeasure (μ c) := fun c ↦ ((isIsotropicColLaw_def (μ c)).mp (hIso c)).1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin N → ℂ) i
  rw [← (measurePreserving_piFinSuccAbove μ i).symm.integrable_comp_emb e.symm.measurableEmbedding]
  have hv_int : Integrable (fun v : Fin N → ℂ ↦
      Matrix.matrixFrobNorm A ^ 2 * ∑ a : Fin N, ‖v a‖ ^ 2) (μ i) := by
    refine Integrable.const_mul (integrable_finsetSum _ fun a _ ↦ ?_) _
    have hmem := ((isIsotropicColLaw_def (μ i)).mp (hIso i)).2.1 a
    simpa [sq, Pi.mul_def] using hmem.norm.integrable_mul hmem.norm
  refine (hv_int.comp_fst _).mono
    ((measurable_looTerm A i).comp e.symm.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨v, Y'⟩ ↦ ?_)
  simp only [Function.comp_apply, looTerm_symm_eq A i v Y',
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact (sum_normSq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
    (matrixFrobNorm_sub_randomizedQB_sq_le_self A _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Leave-one-out error estimation for independent (not necessarily identically distributed)
isotropic columns: `𝔼[looErrorEstSq R]` equals `(1 / (p + 1)) ∑ i, 𝔼[‖A - QB(A, removeCol Ω i)‖_F²]`
and dominates `𝔼[‖A - QB(A, Ω)‖_F²]`. -/
theorem loo_error_est_unbiased_of_indep {ΩSpace : Type*} [MeasurableSpace ΩSpace]
    {P : Measure ΩSpace} {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Fin (p + 1) → Measure (Fin N → ℂ)}
    (hIso : ∀ c : Fin (p + 1), IsIsotropicColLaw (μ c))
    {Ω : ΩSpace → Matrix (Fin N) (Fin (p + 1)) ℂ}
    (hIndep : iIndepFun (fun c ω r ↦ Ω ω r c) P)
    (hLaw : ∀ c : Fin (p + 1), HasLaw (fun ω r ↦ Ω ω r c) (μ c) P)
    {Q : ΩSpace → Matrix (Fin M) (Fin (p + 1)) ℂ}
    {R : ΩSpace → Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ}
    (hQR : ∀ᵐ ω ∂P, (Q ω)ᴴ * (Q ω) = 1 ∧ IsUnit (R ω).det ∧ A * Ω ω = Q ω * R ω) :
    (∫ ω, looErrorEstSq (R ω) ∂P = (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1),
      ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P) ∧
    (∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2 ∂P ≤
      ∫ ω, looErrorEstSq (R ω) ∂P) := by
  have : ∀ c, IsProbabilityMeasure (μ c) := fun c ↦ ((isIsotropicColLaw_def (μ c)).mp (hIso c)).1
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hPi : HasLaw (fun ω c r ↦ Ω ω r c) (Measure.pi μ) P := hIndep.hasLaw_pi hLaw
  have hrem_eq : ∀ i : Fin (p + 1),
      ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P =
        ∫ X : Fin (p + 1) → Fin N → ℂ,
          Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (colMat X) i)) ^ 2
          ∂(Measure.pi μ) := fun i ↦
    hPi.integral_comp
      (measurable_frob_sub_qb_of A (continuous_removeCol_colMat i).measurable).aestronglyMeasurable
  have heval : ∀ i : Fin (p + 1),
      ∫ X : Fin (p + 1) → Fin N → ℂ, looTerm A i X ∂(Measure.pi μ) =
        ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P := fun i ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin N → ℂ) i
    have hmp := measurePreserving_piFinSuccAbove μ i
    have hint_prod :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_looTerm A hIso i)
    have hinner : ∀ Y' : Fin p → Fin N → ℂ,
        (∫ v : Fin N → ℂ, looTerm A i (e.symm (v, Y')) ∂(μ i)) =
          Matrix.matrixFrobNorm (A - randomizedQB A (colMat Y')) ^ 2 := fun Y' ↦ by
      dsimp only [e]; simp_rw [looTerm_symm_eq]
      exact integral_normSq_mulVec_of_isIsotropicColLaw (hIso i) (A - randomizedQB A (colMat Y'))
    calc ∫ X, looTerm A i X ∂(Measure.pi μ)
        = ∫ X, (looTerm A i ∘ e.symm) (e X) ∂(Measure.pi μ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by simp [e])
      _ = ∫ z, looTerm A i (e.symm z) ∂((μ i).prod (Measure.pi fun j ↦ μ (i.succAbove j))) :=
          hmp.integral_comp' (looTerm A i ∘ e.symm)
      _ = ∫ Y', ∫ v, looTerm A i (e.symm (v, Y')) ∂(μ i)
          ∂(Measure.pi fun j ↦ μ (i.succAbove j)) := MeasureTheory.integral_prod_symm _ hint_prod
      _ = ∫ Y', Matrix.matrixFrobNorm (A - randomizedQB A (colMat Y')) ^ 2
          ∂(Measure.pi fun j ↦ μ (i.succAbove j)) := by simp_rw [hinner]
      _ = ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P := by
          rw [← pi_integral_removeCol_eq A μ i, hrem_eq i]
  have hae_eq : (fun ω ↦ looErrorEstSq (R ω)) =ᵐ[P]
      fun ω ↦ (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1), looTerm A i (fun c r ↦ Ω ω r c) := by
    filter_upwards [hQR] with ω ⟨hQω, hRω, hQRω⟩
    have hmat_eq : colMat (fun c r ↦ Ω ω r c) = Ω ω := by ext r c; simp [colMat]
    simpa [looTerm, hmat_eq] using looErrorEstSq_eq_of_qr (A * Ω ω) (Q ω) (R ω) hQω hRω hQRω
  have havg_meas : Measurable (fun X : Fin (p + 1) → Fin N → ℂ ↦
      (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1), looTerm A i X) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_looTerm A i)
  have hLHS : ∫ ω, looErrorEstSq (R ω) ∂P = (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1),
      ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P := by
    calc ∫ ω, looErrorEstSq (R ω) ∂P
        = ∫ ω, ((fun X : Fin (p + 1) → Fin N → ℂ ↦
            (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1), looTerm A i X)
            (fun c r ↦ Ω ω r c)) ∂P := integral_congr_ae hae_eq
      _ = ∫ X, (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1), looTerm A i X ∂(Measure.pi μ) :=
          hPi.integral_comp havg_meas.aestronglyMeasurable
      _ = (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1), ∫ X, looTerm A i X ∂(Measure.pi μ) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_looTerm A hIso i]
      _ = (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1),
            ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P := by
          simp_rw [heval]
  refine ⟨hLHS, ?_⟩
  rw [hLHS]
  have hfull_eq : ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2 ∂P =
      ∫ X, Matrix.matrixFrobNorm (A - randomizedQB A (colMat X)) ^ 2 ∂(Measure.pi μ) :=
    hPi.integral_comp
      (measurable_frob_sub_qb_of A continuous_colMat.measurable).aestronglyMeasurable
  have hle_i : ∀ i : Fin (p + 1),
      ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2 ∂P ≤
        ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P := fun i ↦ by
    rw [hfull_eq, hrem_eq i]
    refine integral_mono (integrable_frob_sub_qb_of A continuous_colMat.measurable)
      (integrable_frob_sub_qb_of A (continuous_removeCol_colMat i).measurable) fun X ↦ ?_
    simp only [randomizedQB_def, mul_removeCol]
    exact matrixFrobNorm_sub_colProj_sq_mono
      (by rw [← mul_removeCol]; exact range_mul_removeCol_le A (colMat X) i) A
  have hp0 : (p + 1 : ℝ) ≠ 0 := by positivity
  calc ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2 ∂P
      = (1 / (p + 1 : ℝ)) * ∑ _i : Fin (p + 1),
          ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (Ω ω)) ^ 2 ∂P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp
    _ ≤ (1 / (p + 1 : ℝ)) * ∑ i : Fin (p + 1),
          ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle_i i) (by positivity)

/-- Theorem 4 (`thm:loo`, `report.tex:1209-1219`): for i.i.d. isotropic columns `~ μ` and a.e.
QR factorization `A * Ω = Q * R`, `𝔼[looErrorEstSq R] = randomizedQBMSE A μ p` and
`randomizedQBMSE A μ (p + 1) ≤ randomizedQBMSE A μ p`. -/
theorem loo_error_est_unbiased_and_ge {ΩSpace : Type*} [MeasurableSpace ΩSpace]
    {P : Measure ΩSpace} {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Measure (Fin N → ℂ)} (hIso : IsIsotropicColLaw μ)
    {Ω : ΩSpace → Matrix (Fin N) (Fin (p + 1)) ℂ}
    (hIndep : iIndepFun (fun c ω r ↦ Ω ω r c) P)
    (hLaw : ∀ c : Fin (p + 1), HasLaw (fun ω r ↦ Ω ω r c) μ P)
    {Q : ΩSpace → Matrix (Fin M) (Fin (p + 1)) ℂ}
    {R : ΩSpace → Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ}
    (hQR : ∀ᵐ ω ∂P, (Q ω)ᴴ * (Q ω) = 1 ∧ IsUnit (R ω).det ∧ A * Ω ω = Q ω * R ω) :
    (∫ ω, looErrorEstSq (R ω) ∂P = randomizedQBMSE A μ p) ∧
    (randomizedQBMSE A μ (p + 1) ≤ randomizedQBMSE A μ p) := by
  have : IsProbabilityMeasure μ := ((isIsotropicColLaw_def μ).mp hIso).1
  have hPi := hIndep.hasLaw_pi hLaw
  obtain ⟨hLHS, _⟩ := loo_error_est_unbiased_of_indep A (fun _ ↦ hIso) hIndep hLaw hQR
  have hterm : ∀ i : Fin (p + 1),
      ∫ ω, Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2 ∂P =
        randomizedQBMSE A μ p := fun i ↦ by
    have hcomp : (fun ω ↦ Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (Ω ω) i)) ^ 2) =
        (fun X : Fin (p + 1) → Fin N → ℂ ↦
          Matrix.matrixFrobNorm (A - randomizedQB A (removeCol (colMat X) i)) ^ 2) ∘
          fun ω c r ↦ Ω ω r c := rfl
    rw [hcomp, hPi.integral_comp (measurable_frob_sub_qb_of A
        (continuous_removeCol_colMat i).measurable).aestronglyMeasurable,
      pi_integral_removeCol_eq A (fun _ ↦ μ) i]; rfl
  rw [hLHS]; simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0 : (p + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨by push_cast; field_simp, randomizedQBMSE_succ_le A⟩

/-- Theorem 4 (`thm:loo`) formulated directly from `∀ᵐ ω ∂P, (A * Ω ω).rank = p + 1`. -/
theorem loo_error_est_unbiased_and_ge_of_rank_eq {ΩSpace : Type*} [MeasurableSpace ΩSpace]
    {P : Measure ΩSpace} {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Measure (Fin N → ℂ)} (hIso : IsIsotropicColLaw μ)
    {Ω : ΩSpace → Matrix (Fin N) (Fin (p + 1)) ℂ}
    (hIndep : iIndepFun (fun c ω r ↦ Ω ω r c) P)
    (hLaw : ∀ c : Fin (p + 1), HasLaw (fun ω r ↦ Ω ω r c) μ P)
    (hRank : ∀ᵐ ω ∂P, (A * Ω ω).rank = p + 1) :
    ∃ (Q : ΩSpace → Matrix (Fin M) (Fin (p + 1)) ℂ)
      (R : ΩSpace → Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ),
      (∀ᵐ ω ∂P, (Q ω)ᴴ * (Q ω) = 1 ∧ (R ω).IsUpperTriangular ∧ IsUnit (R ω).det ∧
        A * Ω ω = Q ω * R ω) ∧
      (∫ ω, looErrorEstSq (R ω) ∂P = randomizedQBMSE A μ p) ∧
      (randomizedQBMSE A μ (p + 1) ≤ randomizedQBMSE A μ p) := by
  classical
  let Q : ΩSpace → Matrix (Fin M) (Fin (p + 1)) ℂ := fun ω ↦
    if h : (A * Ω ω).rank = p + 1 then (exists_thin_qr_of_rank_eq h).choose else 0
  let R : ΩSpace → Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := fun ω ↦
    if h : (A * Ω ω).rank = p + 1 then (exists_thin_qr_of_rank_eq h).choose_spec.choose else 0
  have hQR_full : ∀ᵐ ω ∂P, (Q ω)ᴴ * (Q ω) = 1 ∧ (R ω).IsUpperTriangular ∧ IsUnit (R ω).det ∧
      A * Ω ω = Q ω * R ω := by
    filter_upwards [hRank] with ω hω
    simpa [Q, R, hω] using (exists_thin_qr_of_rank_eq hω).choose_spec.choose_spec
  obtain ⟨hE, hmono⟩ := loo_error_est_unbiased_and_ge A hIso hIndep hLaw
    (hQR_full.mono fun _ ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩)
  exact ⟨Q, R, hQR_full, hE, hmono⟩

end Theorem4LOO

/-! ### 4. Proposition 5: Girard–Hutchinson Norm Estimation -/

section Proposition5NormEst

/-- Identity `eq:norm_est` (`report.tex:1249`): if `Y = Q * R` and `Qᴴ * Q = 1`, then
`normEst Y = (1 / √p) * matrixFrobNorm R`. -/
theorem normEst_eq_of_qr {M k p : ℕ} (Y : Matrix (Fin M) (Fin p) ℂ)
    (Q : Matrix (Fin M) (Fin k) ℂ) (R : Matrix (Fin k) (Fin p) ℂ)
    (hQ : Qᴴ * Q = 1) (hQR : Y = Q * R) :
    normEst Y = (1 / Real.sqrt (p : ℝ)) * Matrix.matrixFrobNorm R := by
  rw [normEst_def, hQR, matrixFrobNorm_mul_left_isometry hQ R]

/-- Squared version of `normEst_eq_of_qr`: `normEstSq Y = (1 / p) * matrixFrobNorm R ^ 2`. -/
theorem normEstSq_eq_of_qr {M k p : ℕ} (Y : Matrix (Fin M) (Fin p) ℂ)
    (Q : Matrix (Fin M) (Fin k) ℂ) (R : Matrix (Fin k) (Fin p) ℂ)
    (hQ : Qᴴ * Q = 1) (hQR : Y = Q * R) :
    normEstSq Y = (1 / (p : ℝ)) * Matrix.matrixFrobNorm R ^ 2 := by
  rw [normEstSq_def, hQR, matrixFrobNorm_mul_left_isometry hQ R]

private lemma normEstSq_mul_eq_avg {M N p : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Ω : Matrix (Fin N) (Fin p) ℂ) :
    normEstSq (A * Ω) =
      (1 / (p : ℝ)) * ∑ c : Fin p, ∑ r : Fin M, ‖(A *ᵥ (fun k ↦ Ω k c)) r‖ ^ 2 := by
  rw [normEstSq_def, Matrix.matrixFrobNorm_sq, Finset.sum_comm]; rfl

private lemma measurable_normSq_mulVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    Measurable (fun v : Fin N → ℂ ↦ ∑ r : Fin M, ‖(A *ᵥ v) r‖ ^ 2) := by
  refine Finset.measurable_sum _ fun r _ ↦ Measurable.pow_const (Measurable.norm ?_) 2
  change Measurable (fun v : Fin N → ℂ ↦ ∑ a : Fin N, A r a * v a)
  exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)

/-- Proposition 5 (`report.tex:1255-1264`, unbiasedness): for `1 ≤ p` and independent-law isotropic
columns `μ c`, `𝔼[normEstSq (A * Ω)] = matrixFrobNorm A ^ 2`. -/
theorem normEstSq_unbiased {ΩSpace : Type*} [MeasurableSpace ΩSpace] {P : Measure ΩSpace}
    {M N p : ℕ} (hp : 1 ≤ p) (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Fin p → Measure (Fin N → ℂ)} (hIso : ∀ c : Fin p, IsIsotropicColLaw (μ c))
    {Ω : ΩSpace → Matrix (Fin N) (Fin p) ℂ}
    (hLaw : ∀ c : Fin p, HasLaw (fun ω r ↦ Ω ω r c) (μ c) P) :
    ∫ ω, normEstSq (A * Ω ω) ∂P = Matrix.matrixFrobNorm A ^ 2 := by
  let f : (Fin N → ℂ) → ℝ := fun v ↦ ∑ r : Fin M, ‖(A *ᵥ v) r‖ ^ 2
  have hint_c : ∀ c : Fin p, Integrable (fun ω ↦ f (fun k ↦ Ω ω k c)) P := fun c ↦
    (hLaw c).integrable_comp (integrable_normSq_mulVec_of_isIsotropicColLaw (hIso c) A)
  rw [show (fun ω ↦ normEstSq (A * Ω ω)) = fun ω ↦ (1 / (p : ℝ)) * ∑ c : Fin p, f (fun k ↦ Ω ω k c)
      from funext fun ω ↦ normEstSq_mul_eq_avg A (Ω ω),
    integral_const_mul, integral_finsetSum _ fun c _ ↦ hint_c c]
  have hterm : ∀ c : Fin p, ∫ ω, f (fun k ↦ Ω ω k c) ∂P = Matrix.matrixFrobNorm A ^ 2 := fun c ↦ by
    rw [show (fun ω ↦ f (fun k ↦ Ω ω k c)) = f ∘ (fun ω k ↦ Ω ω k c) from rfl,
      (hLaw c).integral_comp (measurable_normSq_mulVec A).aestronglyMeasurable]
    exact integral_normSq_mulVec_of_isIsotropicColLaw (hIso c) A
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Proposition 5 (`report.tex:1255-1264`, `O(1/p)` variance decay): for `1 ≤ p` and i.i.d.
columns with law `μ` and finite fourth-moment norm,
`Var[normEstSq (A * Ω); P] = Var[∑ r, ‖(A *ᵥ v) r‖ ^ 2; μ] / p`. -/
theorem variance_normEstSq_eq_div {ΩSpace : Type*} [MeasurableSpace ΩSpace] {P : Measure ΩSpace}
    {M N p : ℕ} (hp : 1 ≤ p) (A : Matrix (Fin M) (Fin N) ℂ)
    {μ : Measure (Fin N → ℂ)}
    {Ω : ΩSpace → Matrix (Fin N) (Fin p) ℂ}
    (hIndep : iIndepFun (fun c ω r ↦ Ω ω r c) P)
    (hLaw : ∀ c : Fin p, HasLaw (fun ω r ↦ Ω ω r c) μ P)
    (hMem : MemLp (fun v : Fin N → ℂ ↦ ∑ r : Fin M, ‖(A *ᵥ v) r‖ ^ 2) 2 μ) :
    Var[fun ω ↦ normEstSq (A * Ω ω); P] =
      Var[fun v : Fin N → ℂ ↦ ∑ r : Fin M, ‖(A *ᵥ v) r‖ ^ 2; μ] / (p : ℝ) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let f : (Fin N → ℂ) → ℝ := fun v ↦ ∑ r : Fin M, ‖(A *ᵥ v) r‖ ^ 2
  let X : Fin p → ΩSpace → ℝ := fun c ω ↦ f (fun k ↦ Ω ω k c)
  have hX_mem : ∀ c : Fin p, MemLp (X c) 2 P := fun c ↦ (hLaw c).memLp_comp hMem
  have hX_var : ∀ c : Fin p, Var[X c; P] = Var[f; μ] := fun c ↦ by
    rw [← ProbabilityTheory.covariance_self (hX_mem c).aemeasurable,
      ← ProbabilityTheory.covariance_self hMem.aemeasurable]
    exact (hLaw c).covariance_fun_comp (measurable_normSq_mulVec A).aemeasurable
      (measurable_normSq_mulVec A).aemeasurable
  rw [show (fun ω ↦ normEstSq (A * Ω ω)) = fun ω ↦ (1 / (p : ℝ)) * ∑ c : Fin p, X c ω from
      funext fun ω ↦ normEstSq_mul_eq_avg A (Ω ω),
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_sum hX_mem]
  have hcov : ∀ c₁ : Fin p, (∑ c₂ : Fin p, cov[X c₁, X c₂; P]) = Var[f; μ] := fun c₁ ↦ by
    rw [Finset.sum_eq_single c₁]
    · rw [ProbabilityTheory.covariance_self (hX_mem c₁).aemeasurable, hX_var c₁]
    · intro c₂ _ hc
      exact ((hIndep.indepFun hc.symm).comp
        (measurable_normSq_mulVec A) (measurable_normSq_mulVec A)).covariance_eq_zero
        (hX_mem c₁) (hX_mem c₂)
    · exact fun hc ↦ (hc (Finset.mem_univ c₁)).elim
  simp_rw [hcov, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (1 / (p : ℝ)) ^ 2 * ((p : ℝ) * Var[f; μ]) = Var[f; μ] / (p : ℝ)
  field_simp

end Proposition5NormEst

/-! ### 5. Section C.3 (`app:qr-updating`): Block QR and `G'` Updating -/

section QRUpdating

/-- Block Gram–Schmidt QR update (`report.tex:1295-1307`, using `Z := Y' - Q * R'`, correcting
the `Y - Q R'` typo in `report.tex:1299`). -/
theorem block_qr_update_orthonormal_and_eq {M p q : ℕ}
    (Y : Matrix (Fin M) (Fin p) ℂ) (Y' : Matrix (Fin M) (Fin q) ℂ)
    (Q : Matrix (Fin M) (Fin p) ℂ) (R : Matrix (Fin p) (Fin p) ℂ)
    (Q' : Matrix (Fin M) (Fin q) ℂ) (R'' : Matrix (Fin q) (Fin q) ℂ)
    (hY : Y = Q * R) (hQ : Qᴴ * Q = 1)
    (hZ : Y' - Q * (Qᴴ * Y') = Q' * R'') (hQ' : (Q')ᴴ * Q' = 1) (hR'' : IsUnit R''.det) :
    let R' := Qᴴ * Y'
    (Matrix.fromCols Q Q')ᴴ * Matrix.fromCols Q Q' = 1 ∧
      Matrix.fromCols Y Y' = Matrix.fromCols Q Q' * Matrix.fromBlocks R R' 0 R'' := by
  intro R'
  have hQZ : Qᴴ * (Y' - Q * R') = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
  have hQQ' : Qᴴ * Q' = 0 := by
    calc Qᴴ * Q' = (Qᴴ * (Q' * R'')) * R''⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv R'' hR'', Matrix.mul_one]
      _ = 0 := by rw [← hZ, hQZ, Matrix.zero_mul]
  have hQ'Q : (Q')ᴴ * Q = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hQQ'
  constructor
  · rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols,
      hQ, hQQ', hQ'Q, hQ', Matrix.fromBlocks_one]
  · rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, ← hY]
    congr 1; calc Y' = Q * R' + (Y' - Q * R') := by abel
      _ = Q * R' + Q' * R'' := by rw [hZ]

/-- Reindexing `fromBlocks R R' 0 R''` via `finSumFinEquiv` preserves upper triangularity. -/
theorem isUpperTriangular_reindex_fromBlocks {p q : ℕ}
    {R : Matrix (Fin p) (Fin p) ℂ} (R' : Matrix (Fin p) (Fin q) ℂ)
    {R'' : Matrix (Fin q) (Fin q) ℂ}
    (hR : R.IsUpperTriangular) (hR'' : R''.IsUpperTriangular) :
    ((Matrix.fromBlocks R R' 0 R'').reindex finSumFinEquiv finSumFinEquiv).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases hj : finSumFinEquiv.symm j with j₁ | j₂
  · simp only [Fin.lt_def, finSumFinEquiv.symm_apply_eq.mp hi, finSumFinEquiv.symm_apply_eq.mp hj,
      finSumFinEquiv_apply_left, id_eq, Fin.val_castAdd] at hij
    exact hR hij
  · simp only [Fin.lt_def, finSumFinEquiv.symm_apply_eq.mp hi, finSumFinEquiv.symm_apply_eq.mp hj,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, id_eq, Fin.val_castAdd,
      Fin.val_natAdd] at hij
    omega
  · rfl
  · simp only [Fin.lt_def, finSumFinEquiv.symm_apply_eq.mp hi, finSumFinEquiv.symm_apply_eq.mp hj,
      finSumFinEquiv_apply_right, id_eq, Fin.val_natAdd] at hij
    exact hR'' (by simp only [id_eq, Fin.lt_def]; omega)

/-- Block inverse-adjoint update (`report.tex:1317-1324`): given invertible `R` and `R''`,
`((fromBlocks R R' 0 R'')ᴴ)⁻¹ = fromBlocks G 0 (-(R''ᴴ)⁻¹ * (R')ᴴ * G) (R''ᴴ)⁻¹`. -/
theorem block_upper_inv_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (R' : Matrix (Fin p) (Fin q) ℂ)
    (R'' : Matrix (Fin q) (Fin q) ℂ)
    (hR : IsUnit R.det) (hR'' : IsUnit R''.det) :
    let G := (Rᴴ)⁻¹
    IsUnit (Matrix.fromBlocks R R' 0 R'').det ∧
      ((Matrix.fromBlocks R R' 0 R'')ᴴ)⁻¹ =
        Matrix.fromBlocks G 0 (-(R''ᴴ)⁻¹ * (R')ᴴ * G) (R''ᴴ)⁻¹ := by
  intro G
  refine ⟨by rw [Matrix.det_fromBlocks_zero₂₁]; exact hR.mul hR'', ?_⟩
  have hRconj : IsUnit (Rᴴ).det := isUnit_det_conjTranspose hR
  have hR''conj : IsUnit (R''ᴴ).det := isUnit_det_conjTranspose hR''
  have hconj : (Matrix.fromBlocks R R' 0 R'')ᴴ = Matrix.fromBlocks Rᴴ 0 (R')ᴴ (R''ᴴ) := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  rw [hconj]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.fromBlocks_multiply]
  have h11 : Rᴴ * G + (0 : Matrix (Fin p) (Fin q) ℂ) * (-(R''ᴴ)⁻¹ * (R')ᴴ * G) = 1 := by
    rw [Matrix.zero_mul, add_zero]; exact Matrix.mul_nonsing_inv Rᴴ hRconj
  have h12 : Rᴴ * (0 : Matrix (Fin p) (Fin q) ℂ) +
      (0 : Matrix (Fin p) (Fin q) ℂ) * (R''ᴴ)⁻¹ = 0 := by
    rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have h21 : (R')ᴴ * G + R''ᴴ * (-(R''ᴴ)⁻¹ * (R')ᴴ * G) = 0 := by
    calc (R')ᴴ * G + R''ᴴ * (-(R''ᴴ)⁻¹ * (R')ᴴ * G)
        = (R')ᴴ * G - (R''ᴴ * (R''ᴴ)⁻¹) * (R')ᴴ * G := by
            rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
              ← Matrix.mul_assoc, sub_eq_add_neg]
      _ = 0 := by rw [Matrix.mul_nonsing_inv R''ᴴ hR''conj, Matrix.one_mul, sub_self]
  have h22 : (R')ᴴ * (0 : Matrix (Fin p) (Fin q) ℂ) + R''ᴴ * (R''ᴴ)⁻¹ = 1 := by
    rw [Matrix.mul_zero, zero_add]; exact Matrix.mul_nonsing_inv R''ᴴ hR''conj
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- Column norm-squares of `G'` decompose into the original `p` columns (with correction
`-(R''ᴴ)⁻¹ * (R')ᴴ * G`) and the `q` appended columns. -/
theorem looErrorEstSq_block_upper_eq {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (R' : Matrix (Fin p) (Fin q) ℂ)
    (R'' : Matrix (Fin q) (Fin q) ℂ)
    (hR : IsUnit R.det) (hR'' : IsUnit R''.det) :
    let Rfull := (Matrix.fromBlocks R R' 0 R'').reindex finSumFinEquiv finSumFinEquiv
    let G := (Rᴴ)⁻¹
    let K := -(R''ᴴ)⁻¹ * (R')ᴴ * G
    let G'' := (R''ᴴ)⁻¹
    looErrorEstSq Rfull = (1 / ((p + q : ℕ) : ℝ)) *
      ((∑ i : Fin p, (∑ j : Fin p, ‖G j i‖ ^ 2 + ∑ l : Fin q, ‖K l i‖ ^ 2)⁻¹) +
       (∑ j : Fin q, (∑ l : Fin q, ‖G'' l j‖ ^ 2)⁻¹)) := by
  intro Rfull G K G''
  have hconj : Rfullᴴ = (Matrix.fromBlocks R R' 0 R'')ᴴ.reindex finSumFinEquiv finSumFinEquiv := by
    ext i j; simp [Rfull]
  rw [looErrorEstSq_def, hconj, Matrix.inv_reindex,
    (block_upper_inv_conjTranspose R R' R'' hR hR'').2]
  congr 1; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [G, K]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [G'']

end QRUpdating

/-! ### 6. Concrete Non-Vacuity Witnesses on `Fin 2 × Fin 2` -/

section NonVacuityWitnesses

private def rademacher1 : Measure ℂ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)

private instance : IsProbabilityMeasure rademacher1 :=
  ⟨by simp [rademacher1, ENNReal.inv_two_add_inv_two]⟩

private def rademacher2 : Measure (Fin 2 → ℂ) := Measure.pi fun _ : Fin 2 ↦ rademacher1

private instance : IsProbabilityMeasure rademacher2 := by rw [rademacher2]; infer_instance

private lemma integral_rademacher1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℂ → E) :
    ∫ z, f z ∂rademacher1 = (2 : ℝ)⁻¹ • f 1 + (2 : ℝ)⁻¹ • f (-1) := by
  have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℂ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℂ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [rademacher1, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private lemma memLp_rademacher2 (p : ℝ≥0∞) (a : Fin 2) :
    MemLp (fun ω : Fin 2 → ℂ ↦ ω a) p rademacher2 := by
  have h1 : ∀ᵐ z : ℂ ∂rademacher1, z = 1 ∨ z = -1 := by rw [ae_iff]; simp [rademacher1]
  have hmap : rademacher2.map (Function.eval a) = rademacher1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacher1) a).map_eq
  refine (memLp_const (1 : ℝ) (μ := rademacher2)).mono'
    (measurable_pi_apply a).aestronglyMeasurable ?_
  filter_upwards [ae_of_ae_map (measurable_pi_apply a).aemeasurable (hmap.symm ▸ h1)] with ω hω
  rcases hω with h | h <;> simp [h]

private lemma integral_rademacher2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : (Fin 2 → ℂ) → E} (hg : Continuous g) :
    ∫ ω : Fin 2 → ℂ, g ω ∂rademacher2 =
      (4 : ℝ)⁻¹ • (g ![1, 1] + g ![1, -1] + g ![-1, 1] + g ![-1, -1]) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℂ)
  have h1 : ∀ᵐ x : ℂ ∂rademacher1, x = 1 ∨ x = -1 := by rw [ae_iff]; simp [rademacher1]
  have hfst : (rademacher1.prod rademacher1).map Prod.fst = rademacher1 :=
    Measure.fst_prod (μ := rademacher1) (ν := rademacher1)
  have hsnd : (rademacher1.prod rademacher1).map Prod.snd = rademacher1 :=
    Measure.snd_prod (μ := rademacher1) (ν := rademacher1)
  have hae1 : ∀ᵐ z : ℂ × ℂ ∂(rademacher1.prod rademacher1), z.1 = 1 ∨ z.1 = -1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ h1)
  have hae2 : ∀ᵐ z : ℂ × ℂ ∂(rademacher1.prod rademacher1), z.2 = 1 ∨ z.2 = -1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ h1)
  have hcont : Continuous (fun z : ℂ × ℂ ↦ g ![z.1, z.2]) :=
    hg.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  let M : ℝ := max (max ‖g ![1, 1]‖ ‖g ![1, -1]‖) (max ‖g ![-1, 1]‖ ‖g ![-1, -1]‖)
  have hint : Integrable (fun z : ℂ × ℂ ↦ g ![z.1, z.2]) (rademacher1.prod rademacher1) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [hae1, hae2] with ⟨x, y⟩ hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [M, le_max_iff]
  have heq : g = fun ω ↦ (fun z : ℂ × ℂ ↦ g ![z.1, z.2]) (e ω) :=
    funext fun ω ↦ congrArg g (by ext i; fin_cases i <;> rfl)
  calc ∫ ω, g ω ∂rademacher2
      = ∫ ω, (fun z : ℂ × ℂ ↦ g ![z.1, z.2]) (e ω) ∂rademacher2 := by conv_lhs => rw [heq]
    _ = ∫ z, g ![z.1, z.2] ∂(rademacher1.prod rademacher1) := by
        rw [rademacher2]
        exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ rademacher1)).integral_comp'
          (fun z : ℂ × ℂ ↦ g ![z.1, z.2])
    _ = ∫ x, ∫ y, g ![x, y] ∂rademacher1 ∂rademacher1 := integral_prod _ hint
    _ = (4 : ℝ)⁻¹ • (g ![1, 1] + g ![1, -1] + g ![-1, 1] + g ![-1, -1]) := by
        simp_rw [integral_rademacher1, smul_add, smul_smul]; norm_num; abel

private lemma isIsotropicColLaw_rademacher2 : IsIsotropicColLaw rademacher2 := by
  rw [isIsotropicColLaw_def]
  refine ⟨inferInstance, fun a ↦ memLp_rademacher2 2 a, fun a b ↦ ?_⟩
  rw [integral_rademacher2 (by fun_prop : Continuous fun ω : Fin 2 → ℂ ↦ ω a * star (ω b))]
  fin_cases a <;> fin_cases b <;> norm_num

/-- Concrete `Fin 2 × Fin 2` witness for `IsIsotropicColLaw` and Proposition 5 under i.i.d.
Rademacher columns, with `‖A‖_F² = 3`, single-column variance `4`, and `p = 2` variance `2`. -/
theorem exists_isotropic_rademacher_normEst_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (μ : Measure (Fin 2 → ℂ))
      (P : Measure (Fin 2 → Fin 2 → ℂ)) (Ω : (Fin 2 → Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ),
      IsIsotropicColLaw μ ∧ IsProbabilityMeasure P ∧
      iIndepFun (fun c ω r ↦ Ω ω r c) P ∧ (∀ c : Fin 2, HasLaw (fun ω r ↦ Ω ω r c) μ P) ∧
      Matrix.matrixFrobNorm A ^ 2 = 3 ∧ (∫ ω, normEstSq (A * Ω ω) ∂P = 3) ∧
      Var[fun v : Fin 2 → ℂ ↦ ∑ r : Fin 2, ‖(A *ᵥ v) r‖ ^ 2; μ] = 4 ∧
      Var[fun ω ↦ normEstSq (A * Ω ω); P] = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  let P : Measure (Fin 2 → Fin 2 → ℂ) := Measure.pi fun _ : Fin 2 ↦ rademacher2
  have hFrob : Matrix.matrixFrobNorm A ^ 2 = 3 := by
    rw [Matrix.matrixFrobNorm_sq]; simp [A, Fin.sum_univ_two]; norm_num
  have hIndep : iIndepFun (fun c (ω : Fin 2 → Fin 2 → ℂ) r ↦ colMat ω r c) P := by
    simpa [colMat] using ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ rademacher2)
      (X := fun _ (v : Fin 2 → ℂ) ↦ v) fun _ ↦ aemeasurable_id
  have hLaw : ∀ c : Fin 2, HasLaw (fun ω r ↦ colMat ω r c) rademacher2 P := fun c ↦
    ⟨(measurable_pi_apply c).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ rademacher2) c).map_eq⟩
  have hMem : MemLp (fun v : Fin 2 → ℂ ↦ ∑ r : Fin 2, ‖(A *ᵥ v) r‖ ^ 2) 2 rademacher2 :=
    memLp_normSq_mulVec_of_memLp_four (memLp_rademacher2 4) A
  have hVar1 : Var[fun v : Fin 2 → ℂ ↦ ∑ r : Fin 2, ‖(A *ᵥ v) r‖ ^ 2; rademacher2] = 4 := by
    rw [variance_eq_integral hMem.aemeasurable,
      integral_normSq_mulVec_of_isIsotropicColLaw isIsotropicColLaw_rademacher2 A, hFrob,
      integral_rademacher2 (by change Continuous (fun v : Fin 2 → ℂ ↦
        (∑ r : Fin 2, ‖∑ a : Fin 2, A r a * v a‖ ^ 2 - 3) ^ 2); fun_prop)]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨A, rademacher2, P, colMat, isIsotropicColLaw_rademacher2, inferInstance, hIndep, hLaw,
    hFrob, ?_, hVar1, ?_⟩
  · rw [normEstSq_unbiased (by decide) A (fun _ ↦ isIsotropicColLaw_rademacher2) hLaw, hFrob]
  · rw [variance_normEstSq_eq_div (by decide) A hIndep hLaw hMem, hVar1]; norm_num

/-- Concrete `Fin 2 × Fin 2` witness for the deterministic LOO identity and Section C.3 QR / `G'`
block update (`p = 1, q = 1, M = 2`), with `Y = !![1, 1; 0, 1]` and `looErrorEstSq = 3 / 4`. -/
theorem exists_fin_two_loo_and_qr_update_witness :
    ∃ (Y₀ Y' Q₀ : Matrix (Fin 2) (Fin 1) ℂ) (R₀ : Matrix (Fin 1) (Fin 1) ℂ)
      (Q' : Matrix (Fin 2) (Fin 1) ℂ) (R'' : Matrix (Fin 1) (Fin 1) ℂ),
      Y₀ = Q₀ * R₀ ∧ Q₀ᴴ * Q₀ = 1 ∧ IsUnit R₀.det ∧
      Y' - Q₀ * (Q₀ᴴ * Y') = Q' * R'' ∧ (Q')ᴴ * Q' = 1 ∧ IsUnit R''.det ∧
      (Matrix.fromCols Q₀ Q')ᴴ * Matrix.fromCols Q₀ Q' = 1 ∧
      Matrix.fromCols Y₀ Y' = Matrix.fromCols Q₀ Q' * Matrix.fromBlocks R₀ (Q₀ᴴ * Y') 0 R'' ∧
      ((Matrix.fromBlocks R₀ (Q₀ᴴ * Y') 0 R'')ᴴ)⁻¹ =
        Matrix.fromBlocks ((R₀ᴴ)⁻¹) 0 (-(R''ᴴ)⁻¹ * (Q₀ᴴ * Y')ᴴ * (R₀ᴴ)⁻¹) (R''ᴴ)⁻¹ ∧
      looErrorEstSq ((Matrix.fromBlocks R₀ (Q₀ᴴ * Y') 0 R'').reindex
        finSumFinEquiv finSumFinEquiv) = 3 / 4 := by
  let Y₀ : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  let Y' : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]
  let Q₀ : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  let R₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Q' : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]
  let R'' : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hY₀ : Y₀ = Q₀ * R₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y₀, Q₀, R₀]
  have hQ₀ : Q₀ᴴ * Q₀ = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q₀, Matrix.mul_apply]
  have hR₀ : IsUnit R₀.det := by simp [R₀]
  have hR' : Q₀ᴴ * Y' = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q₀, Y', Matrix.mul_apply]
  have hZ : Y' - Q₀ * (Q₀ᴴ * Y') = Q' * R'' := by
    rw [hR', Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y', Q₀, Q', R'']
  have hQ' : (Q')ᴴ * Q' = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q', Matrix.mul_apply]
  have hR'' : IsUnit R''.det := by simp [R'']
  obtain ⟨horth, heq⟩ := block_qr_update_orthonormal_and_eq Y₀ Y' Q₀ R₀ Q' R'' hY₀ hQ₀ hZ hQ' hR''
  have hloo : looErrorEstSq ((Matrix.fromBlocks R₀ (Q₀ᴴ * Y') 0 R'').reindex
      finSumFinEquiv finSumFinEquiv) = 3 / 4 := by
    rw [looErrorEstSq_block_upper_eq R₀ (Q₀ᴴ * Y') R'' hR₀ hR'', hR']; norm_num [R₀, R'']
  exact ⟨Y₀, Y', Q₀, R₀, Q', R'', hY₀, hQ₀, hR₀, hZ, hQ', hR'', horth, heq,
    (block_upper_inv_conjTranspose R₀ (Q₀ᴴ * Y') R'' hR₀ hR'').2, hloo⟩

open scoped ComplexOrder in
/-- Concrete `Fin 2 × Fin 2` witness for Theorem 4 (`thm:loo`) on `stdComplexGaussianMatrix 2 2`
(`p + 1 = 2`, `μ = properComplexGaussianMeasure 0 1`, `A = 1`), showing a.s. QR existence,
`𝔼[looErrorEstSq R] = randomizedQBMSE 1 μ 1`, and
`randomizedQBMSE 1 μ 2 = 0 < randomizedQBMSE 1 μ 1`. -/
theorem exists_fin_two_gaussian_loo_witness :
    ∃ (μ : Measure (Fin 2 → ℂ)) (P : Measure (Matrix (Fin 2) (Fin 2) ℂ))
      (Q R : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsIsotropicColLaw μ ∧ IsProbabilityMeasure P ∧
      iIndepFun (fun c (Ω : Matrix (Fin 2) (Fin 2) ℂ) r ↦ Ω r c) P ∧
      (∀ c : Fin 2, HasLaw (fun (Ω : Matrix (Fin 2) (Fin 2) ℂ) r ↦ Ω r c) μ P) ∧
      (∀ᵐ Ω ∂P, (Q Ω)ᴴ * (Q Ω) = 1 ∧ (R Ω).IsUpperTriangular ∧ IsUnit (R Ω).det ∧
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * Ω = Q Ω * R Ω) ∧
      (∫ Ω, looErrorEstSq (R Ω) ∂P = randomizedQBMSE (1 : Matrix (Fin 2) (Fin 2) ℂ) μ 1) ∧
      randomizedQBMSE (1 : Matrix (Fin 2) (Fin 2) ℂ) μ 2 = 0 ∧
      0 < randomizedQBMSE (1 : Matrix (Fin 2) (Fin 2) ℂ) μ 1 := by
  let μ : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1
  let P : Measure (Matrix (Fin 2) (Fin 2) ℂ) := stdComplexGaussianMatrix 2 2
  have hIso : IsIsotropicColLaw μ := by
    rw [isIsotropicColLaw_def]
    refine ⟨inferInstance,
      fun a ↦ memLp_apply_properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1 a 2 (by simp),
      fun a b ↦ by
        simpa [sub_zero, Matrix.one_apply] using
          integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
            (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)) a b⟩
  let φ₁ : Matrix (Fin 2) (Fin 1) ℂ → (Fin 2 → ℂ) := fun Z₀ r ↦ Z₀ r 0
  have hφ₁_map : (stdComplexGaussianMatrix 2 1).map φ₁ = μ :=
    (hasLaw_lastCol_stdComplexGaussianMatrix 2 0).map_eq
  have hsplit_meas : Measurable (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦
      (Matrix.of fun r (j : Fin 1) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last 1))) :=
    (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hprod : P.map (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦ (fun r ↦ Z r 0, fun r ↦ Z r 1)) =
      μ.prod μ := by
    rw [show (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦ (fun r ↦ Z r 0, fun r ↦ Z r 1)) =
        Prod.map φ₁ id ∘ fun Z ↦ (Matrix.of fun r (j : Fin 1) ↦ Z r j.castSucc,
          fun r ↦ Z r (Fin.last 1)) from rfl,
      ← Measure.map_map ((measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply).prodMap
        measurable_id) hsplit_meas,
      map_splitLastCol_stdComplexGaussianMatrix 2 1,
      ← Measure.map_prod_map _ _ (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
        measurable_id,
      hφ₁_map, Measure.map_id]
  have hLaw : ∀ c : Fin 2, HasLaw (fun (Z : Matrix (Fin 2) (Fin 2) ℂ) r ↦ Z r c) μ P := by
    intro c; fin_cases c
    · refine ⟨(measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply).aemeasurable, ?_⟩
      change P.map (fun Z r ↦ Z r 0) = μ
      rw [show (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦ fun r ↦ Z r 0) =
          Prod.fst ∘ fun Z ↦ (fun r ↦ Z r 0, fun r ↦ Z r 1) from rfl,
        ← Measure.map_map measurable_fst ((measurable_pi_iff.mpr fun _ ↦
          Matrix.measurable_apply).prodMk (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)),
        hprod]
      exact Measure.fst_prod
    · exact hasLaw_lastCol_stdComplexGaussianMatrix 2 1
  have hIndep : iIndepFun (fun c (Z : Matrix (Fin 2) (Fin 2) ℂ) r ↦ Z r c) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun c ↦ (hLaw c).aemeasurable).mpr ?_
    simp_rw [(hLaw _).map_eq]
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Fin 2 → ℂ)
    rw [show (fun Z : Matrix (Fin 2) (Fin 2) ℂ ↦ fun c r ↦ Z r c) =
        e.symm ∘ fun Z ↦ (fun r ↦ Z r 0, fun r ↦ Z r 1) from
        funext fun Z ↦ funext fun c ↦ by fin_cases c <;> rfl,
      ← Measure.map_map e.symm.measurable ((measurable_pi_iff.mpr fun _ ↦
        Matrix.measurable_apply).prodMk (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)),
      hprod, (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).symm.map_eq]
  have hRank : ∀ᵐ Ω ∂P, ((1 : Matrix (Fin 2) (Fin 2) ℂ) * Ω).rank = 1 + 1 := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix (M := 2) (K := 2)
      le_rfl] with Ω hΩ
    have hdet : IsUnit Ω.det := by rw [Matrix.det_mul] at hΩ; exact isUnit_of_mul_isUnit_right hΩ
    have hsurj : Function.Surjective Ω.toEuclideanLin := fun y ↦ ⟨(Ω⁻¹).toEuclideanLin y, by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Ω Ω⁻¹,
        Matrix.mul_nonsing_inv Ω hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩
    rw [Matrix.one_mul, Ω.rank_eq_finrank_range_toEuclideanLin, LinearMap.range_eq_top.mpr hsurj,
      finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨Q, R, hQR, hE, _⟩ := loo_error_est_unbiased_and_ge_of_rank_eq
    (1 : Matrix (Fin 2) (Fin 2) ℂ) hIso hIndep hLaw hRank
  have hMSE2 : randomizedQBMSE (1 : Matrix (Fin 2) (Fin 2) ℂ) μ 2 = 0 := by
    rw [← randomizedQBMSE_eq_integral_of_iIndepFun (1 : Matrix (Fin 2) (Fin 2) ℂ) hIndep hLaw]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hRank] with Ω hΩ
    have hqb : randomizedQB (1 : Matrix (Fin 2) (Fin 2) ℂ) Ω = 1 :=
      (randomizedQB_eq_self_iff_rank_eq (1 : Matrix (Fin 2) (Fin 2) ℂ) Ω).mpr
        (by rw [hΩ, Matrix.rank_one, Fintype.card_fin])
    rw [hqb, sub_self, Matrix.matrixFrobNorm_zero, zero_pow two_ne_zero]; rfl
  have hMSE1 : 0 < randomizedQBMSE (1 : Matrix (Fin 2) (Fin 2) ℂ) μ 1 := by
    rw [randomizedQBMSE_def]
    have hpos : ∀ X : Fin 1 → Fin 2 → ℂ,
        0 < Matrix.matrixFrobNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
          randomizedQB 1 (colMat X)) ^ 2 := fun X ↦ by
      refine sq_pos_of_pos (lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg _) (Ne.symm ?_))
      intro h0
      have hr := (randomizedQB_eq_self_iff_rank_eq (1 : Matrix (Fin 2) (Fin 2) ℂ) (colMat X)).mp
        (sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp h0)).symm
      have hle : ((1 : Matrix (Fin 2) (Fin 2) ℂ) * colMat X).rank ≤ 1 := by
        simpa using ((1 : Matrix (Fin 2) (Fin 2) ℂ) * colMat X).rank_le_card_width
      have hr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
        rw [Matrix.rank_one, Fintype.card_fin]
      omega
    have hsupp : Function.support (fun X : Fin 1 → Fin 2 → ℂ ↦
        Matrix.matrixFrobNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
          randomizedQB 1 (colMat X)) ^ 2) = Set.univ :=
      Set.eq_univ_of_forall fun X ↦ (hpos X).ne'
    change 0 < ∫ X : Fin 1 → Fin 2 → ℂ,
      Matrix.matrixFrobNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
        randomizedQB 1 (colMat X)) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ μ)
    rw [integral_pos_iff_support_of_nonneg (fun X ↦ sq_nonneg _)
      (integrable_frob_sub_qb_of 1 continuous_colMat.measurable), hsupp, measure_univ]
    exact zero_lt_one
  exact ⟨μ, P, Q, R, hIso, inferInstance, hIndep, hLaw, hQR, hE, hMSE2, hMSE1⟩

end NonVacuityWitnesses

end Papers.arxiv_2504_06475

end

end
