module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Euclidean Componentwise Operations, Matrix Quadratic Forms, and Spectral Bounds

Componentwise vector operations (`vecPosPart`, `vecMin`) and symmetric positive-definite matrix
quadratic forms (`matMulVec`, `quadForm`) on `EuclideanSpace ℝ (Fin n)` for Kanzow and Neder,
*An adaptive proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
constraints* (`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI: `10.46298/jnsao-2026-15731`),
formalized under standard Lean axioms inside `namespace Papers.arxiv_2505_15369`.

## Main declarations

* `Papers.arxiv_2505_15369.vecPosPart`, `Papers.arxiv_2505_15369.vecMin` — componentwise
  positive part `max {0, y}` and componentwise minimum `min {y, z}` on `EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2505_15369.matMulVec`, `Papers.arxiv_2505_15369.matMulVecCLM`,
  `Papers.arxiv_2505_15369.quadForm` — matrix-vector product `Q v` and quadratic form `vᵀ Q v`
  on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2505_15369.lamMin_mul_norm_sq_le_quadForm`,
  `Papers.arxiv_2505_15369.quadForm_le_lamMax_mul_norm_sq`,
  `Papers.arxiv_2505_15369.norm_matMulVec_le`,
  `Papers.arxiv_2505_15369.abs_entry_le_of_isHermitian_eigenvalues`,
  `Papers.arxiv_2505_15369.quadForm_eq_zero_iff`,
  `Papers.arxiv_2505_15369.matMulVec_eq_zero_iff` — spectral and operator-norm bounds for
  uniformly positive-definite Hermitian matrices.

## Source correspondence

Anchored to `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`):

* Componentwise operations `max {0, ·}` and `min {·, ·}` (lines 346–347, 366–368, 808–809) —
  `vecPosPart`, `vecMin`, `vecPosPart_eq_sub_smul_vecMin`.
* Uniformly positive-definite symmetric proximal matrices `Q_k` and weighted norms `‖·‖_{Q_k}`
  (`\label{alg: initialisation}`, lines 376, 448, 683, 813, 832–835) — `matMulVec`, `quadForm`,
  `lamMin_mul_norm_sq_le_quadForm`, `quadForm_le_lamMax_mul_norm_sq`, `norm_matMulVec_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2505_15369

/-! ### Componentwise Operations on `EuclideanSpace ℝ (Fin m)` -/

section Componentwise

variable {m : ℕ}

/-- Componentwise positive part `max {0, y}` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecPosPart (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max 0 (y i))

/-- Unfolding lemma for `vecPosPart`. -/
lemma vecPosPart_def (y : EuclideanSpace ℝ (Fin m)) :
    vecPosPart y = WithLp.toLp 2 (fun i ↦ max 0 (y i)) :=
  (rfl)

@[simp, grind =]
lemma vecPosPart_apply (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecPosPart y i = max 0 (y i) :=
  (rfl)

/-- Componentwise minimum `min {y, z}` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecMin (y z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ min (y i) (z i))

/-- Unfolding lemma for `vecMin`. -/
lemma vecMin_def (y z : EuclideanSpace ℝ (Fin m)) :
    vecMin y z = WithLp.toLp 2 (fun i ↦ min (y i) (z i)) :=
  (rfl)

@[simp, grind =]
lemma vecMin_apply (y z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecMin y z i = min (y i) (z i) :=
  (rfl)

/-- Componentwise nonnegativity of `vecPosPart`. -/
lemma vecPosPart_nonneg (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ vecPosPart y i := by
  rw [vecPosPart_apply]; exact le_max_left 0 (y i)

/-- Squared Euclidean norm of `vecPosPart y`. -/
lemma norm_vecPosPart_sq (y : EuclideanSpace ℝ (Fin m)) :
    ‖vecPosPart y‖ ^ 2 = ∑ i, (max 0 (y i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [vecPosPart_apply]

/-- Continuity of `vecPosPart`. -/
lemma continuous_vecPosPart : Continuous (vecPosPart (m := m)) := by
  change Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦
    WithLp.toLp 2 (fun i ↦ max (0 : ℝ) (y i)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_const.max (PiLp.continuous_apply 2 _ i))

/-- Joint continuity of `vecMin`. -/
lemma continuous_vecMin :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ vecMin p.1 p.2) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
    WithLp.toLp 2 (fun i ↦ min (p.1 i) (p.2 i)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst).min
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd))

/-- Algebraic identity `max {0, u + ρ • y} = u - ρ • min {-y, ρ⁻¹ • u}` for `ρ > 0`. -/
lemma vecPosPart_eq_sub_smul_vecMin {ρ : ℝ} (hρ : 0 < ρ) (u y : EuclideanSpace ℝ (Fin m)) :
    vecPosPart (u + ρ • y) = u - ρ • vecMin (-y) (ρ⁻¹ • u) := by
  ext i
  simp only [vecPosPart_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.neg_apply, vecMin_apply, smul_eq_mul]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  rcases le_or_gt (u i + ρ * y i) 0 with h | h
  · have hmin : min (-y i) (ρ⁻¹ * u i) = ρ⁻¹ * u i := by
      apply min_eq_right
      rw [inv_mul_eq_div, div_le_iff₀ hρ]
      linarith
    rw [max_eq_left h, hmin]; field_simp [hρ_ne]; ring
  · have hmin : min (-y i) (ρ⁻¹ * u i) = -y i := by
      apply min_eq_left
      rw [inv_mul_eq_div, le_div_iff₀ hρ]
      linarith
    rw [max_eq_right (le_of_lt h), hmin]; ring

end Componentwise

/-! ### Matrix-Vector Products, Quadratic Forms, and Spectral Bounds -/

section MatrixForms

variable {n : ℕ}

/-- Matrix-vector product `Q v` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matMulVec (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Q.mulVec v.ofLp)

/-- Unfolding lemma for `matMulVec`. -/
lemma matMulVec_def (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q v = WithLp.toLp 2 (Q.mulVec v.ofLp) :=
  (rfl)

@[simp, grind =]
lemma matMulVec_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matMulVec Q v i = Q.mulVec v.ofLp i :=
  (rfl)

@[simp]
lemma matMulVec_zero (Q : Matrix (Fin n) (Fin n) ℝ) : matMulVec Q 0 = 0 := by
  ext i; simp [matMulVec_apply]

lemma matMulVec_add (Q : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q (u + v) = matMulVec Q u + matMulVec Q v := by
  ext i; simp [matMulVec_apply, Matrix.mulVec_add]

lemma matMulVec_sub (Q : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q (u - v) = matMulVec Q u - matMulVec Q v := by
  ext i; simp [matMulVec_apply, Matrix.mulVec_sub]

lemma matMulVec_smul (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q (r • v) = r • matMulVec Q v := by
  ext i; simp [matMulVec_apply, Matrix.mulVec_smul]

lemma matMulVec_neg (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q (-v) = -matMulVec Q v := by
  ext i; simp [matMulVec_apply, Matrix.mulVec_neg]

/-- Bundled continuous linear map `v ↦ matMulVec Q v` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matMulVecCLM (Q : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin Q).toContinuousLinearMap

@[simp]
lemma matMulVecCLM_apply (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulVecCLM Q v = matMulVec Q v :=
  (rfl)

/-- Symmetry of `matMulVec Q` with respect to the Euclidean inner product for Hermitian `Q`. -/
lemma inner_matMulVec_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matMulVec Q v⟫_ℝ = ⟪matMulVec Q u, v⟫_ℝ := by
  have hQt : Qᵀ = Q := hQ
  rw [matMulVec_def, matMulVec_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change (Q *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hQt, Matrix.vecMul_transpose, dotProduct_comm,
    hQt]

/-- Joint continuity of `(Q, v) ↦ matMulVec Q v`. -/
lemma continuous_matMulVec_uncurry :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      matMulVec p.1 p.2) := by
  change Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
    WithLp.toLp 2 (fun i ↦ ∑ j, p.1 i j * p.2 j))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)

/-- Quadratic form `vᵀ Q v` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadForm (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v, matMulVec Q v⟫_ℝ

/-- Unfolding lemma for `quadForm`. -/
lemma quadForm_def (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q v = ⟪v, matMulVec Q v⟫_ℝ :=
  (rfl)

@[simp]
lemma quadForm_zero (Q : Matrix (Fin n) (Fin n) ℝ) : quadForm Q 0 = 0 := by
  simp [quadForm_def]

/-- Joint continuity of `(Q, v) ↦ quadForm Q v`. -/
lemma continuous_quadForm_uncurry :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      quadForm p.1 p.2) :=
  continuous_snd.inner continuous_matMulVec_uncurry

private lemma matMulVec_eq_sum_eigenvalues {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q v =
      ∑ i, (hQ.eigenvalues i * ⟪hQ.eigenvectorBasis i, v⟫_ℝ) • hQ.eigenvectorBasis i := by
  let b := hQ.eigenvectorBasis
  have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hlin : matMulVec Q v = Matrix.toEuclideanLin Q v := rfl
  rw [hlin]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  have heig : Matrix.toEuclideanLin Q (b i) = hQ.eigenvalues i • b i := by
    ext j
    simpa [Matrix.toLpLin_apply] using congr_fun (hQ.mulVec_eigenvectorBasis i) j
  rw [heig, smul_smul, mul_comm]

private lemma quadForm_eq_sum_eigenvalues {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q v = ∑ i, hQ.eigenvalues i * ⟪hQ.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  rw [quadForm_def, matMulVec_eq_sum_eigenvalues hQ v, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm v (hQ.eigenvectorBasis i)]; ring

private lemma norm_sq_eq_sum_eigenvectorBasis {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i, ⟪hQ.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (hQ.eigenvectorBasis.sum_sq_inner_right v).symm

/-- Lower spectral bound `lamMin * ‖v‖ ^ 2 ≤ quadForm Q v`. -/
lemma lamMin_mul_norm_sq_le_quadForm {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {lamMin lamMax : ℝ}
    (hEig : ∀ i, lamMin ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ lamMax)
    (v : EuclideanSpace ℝ (Fin n)) :
    lamMin * ‖v‖ ^ 2 ≤ quadForm Q v := by
  rw [norm_sq_eq_sum_eigenvectorBasis hQ v, quadForm_eq_sum_eigenvalues hQ v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hEig i).1 (sq_nonneg _)

/-- Upper spectral bound `quadForm Q v ≤ lamMax * ‖v‖ ^ 2`. -/
lemma quadForm_le_lamMax_mul_norm_sq {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {lamMin lamMax : ℝ}
    (hEig : ∀ i, lamMin ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ lamMax)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q v ≤ lamMax * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_eigenvectorBasis hQ v, quadForm_eq_sum_eigenvalues hQ v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hEig i).2 (sq_nonneg _)

/-- Operator-norm bound `‖matMulVec Q v‖ ≤ lamMax * ‖v‖` for positive definite Hermitian `Q`. -/
lemma norm_matMulVec_le {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hEig : ∀ i, lamMin ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ lamMax)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec Q v‖ ≤ lamMax * ‖v‖ := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i0⟩ := hn
    have hlamMax_nonneg : 0 ≤ lamMax := by linarith [(hEig i0).1, (hEig i0).2]
    have hsq : ‖matMulVec Q v‖ ^ 2 ≤ (lamMax * ‖v‖) ^ 2 := by
      rw [norm_sq_eq_sum_eigenvectorBasis hQ (matMulVec Q v), mul_pow,
        norm_sq_eq_sum_eigenvectorBasis hQ v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ⟪hQ.eigenvectorBasis i, matMulVec Q v⟫_ℝ =
          hQ.eigenvalues i * ⟪hQ.eigenvectorBasis i, v⟫_ℝ := by
        rw [matMulVec_eq_sum_eigenvalues hQ v, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq,
            hQ.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
        · intro j _ hji
          rw [inner_smul_right, hQ.eigenvectorBasis.orthonormal.2 hji.symm, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hcoord, mul_pow]
      have hlo : 0 ≤ hQ.eigenvalues i := le_trans (le_of_lt hlamMin) (hEig i).1
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo (hEig i).2 2) (sq_nonneg _)
    have hmul_nonneg : 0 ≤ lamMax * ‖v‖ := mul_nonneg hlamMax_nonneg (norm_nonneg v)
    nlinarith [norm_nonneg (matMulVec Q v)]
  · have hv : v = 0 := by ext i; exact (hn ⟨i⟩).elim
    subst hv; simp

/-- Entrywise bound `|Q i j| ≤ lamMax` for positive definite Hermitian `Q`. -/
lemma abs_entry_le_of_isHermitian_eigenvalues {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hEig : ∀ k, lamMin ≤ hQ.eigenvalues k ∧ hQ.eigenvalues k ≤ lamMax) (i j : Fin n) :
    |Q i j| ≤ lamMax := by
  have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hinner : Q i j = ⟪EuclideanSpace.single i (1 : ℝ),
      matMulVec Q (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left, matMulVec_apply, Matrix.mulVec, dotProduct]
  rw [hinner]
  calc |⟪EuclideanSpace.single i (1 : ℝ), matMulVec Q (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|
      ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖matMulVec Q (EuclideanSpace.single j (1 : ℝ))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ 1 * (lamMax * ‖EuclideanSpace.single j (1 : ℝ)‖) := by
        rw [hei]; exact mul_le_mul_of_nonneg_left (norm_matMulVec_le hQ hlamMin hEig _) zero_le_one
    _ = lamMax := by rw [hej, mul_one, one_mul]

/-- For positive definite Hermitian `Q`, `quadForm Q v = 0 ↔ v = 0`. -/
lemma quadForm_eq_zero_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hEig : ∀ i, lamMin ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ lamMax)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ hv ▸ quadForm_zero Q⟩
  have hle := lamMin_mul_norm_sq_le_quadForm hQ hEig v
  rw [h0] at hle
  have hnorm_sq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hlamMin
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

/-- For positive definite Hermitian `Q`, `matMulVec Q v = 0 ↔ v = 0`. -/
lemma matMulVec_eq_zero_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hEig : ∀ i, lamMin ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ lamMax)
    (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec Q v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ hv ▸ matMulVec_zero Q⟩
  refine (quadForm_eq_zero_iff hQ hlamMin hEig v).mp ?_
  rw [quadForm_def, h0, inner_zero_right]

end MatrixForms

end Papers.arxiv_2505_15369

end
