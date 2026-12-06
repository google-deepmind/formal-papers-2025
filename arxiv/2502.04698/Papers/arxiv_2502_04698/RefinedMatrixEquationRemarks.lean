module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04698.RefinedMatrixEquation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Remarks 2.2–2.3, Section 2.2 Remark 2.5 `(2.33)`–`(2.35)`, and Section 2.1 Errata

This module formalizes the remaining remarks of Section 2.1 and Section 2.2 of
`arXiv:2502.04698v1` (`paper_2.tex`, lines 422–438 and 537–564)
under standard Lean axioms, together with counterexamples for the three printed source
discrepancies in Section 2.1:

## Main declarations

- **Remark `2.2` (`(2.16)`–`(2.17)`, `paper_2.tex`, L422–430)**:
  - `repairedRemark216Bound`, `remark217Bound`, `thm21RelBound`: repaired relative bound `(2.16)`
    (with `spectralNorm A` in place of `frobNorm A` in the first numerator denominator), bound
    `(2.17)`, and the relative form of `(2.2)`.
  - `frobNorm_deltaX_div_spectralNorm_le_remark216` and
    `frobNorm_deltaX_div_spectralNorm_le_remark217`: rigorous relative perturbation bounds `(2.16)`
    and `(2.17)` under `kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1`.
  - `frobNorm_deltaX_div_spectralNorm_le_remark216_of_sq` and
    `frobNorm_deltaX_div_spectralNorm_le_remark217_of_sq`: square-matrix (`m = n`) specializations
    expressed directly in terms of `A.l2CondNumber` and `frobNorm ΔA / spectralNorm A`.
  - `repairedRemark216Bound_le_remark217Bound` and `remark217Bound_le_thm21RelBound`: hierarchy
    showing `(2.16)` is at least as sharp as `(2.17)` and `(2.17)` is at least as sharp as
    `(2.2)`.
- **Remark `2.3` (`(2.18)`, `paper_2.tex`, L432–438)**:
  - `remark218_first_order_const_comparison` and `remark218_first_order_bound_le_thm21`: comparison
    between the first-order Lv–Li–Liu bound `(2.18)` and the rigorous bound `(2.2)` with
    constant `Real.sqrt 6 + Real.sqrt 3`.
- **Section 2.2 Remark `2.5` (`(2.33)`–`(2.35)`, `paper_2.tex`, L537–564)**:
  - `qx_perturbed_deltaA_expansion`, `qx_perturbed_deltaQ_expanded_eq`,
    `vec_deltaQ_eq_remark235`: perturbed matrix equations `(2.33)`–`(2.34)` and vectorized
    equation `(2.35)` (with `I_m` for rectangular `m × n`).
  - `qxGQPaper_sub_qxGQ` and `qxGQPaper_mulVec_vec_eq`: exact relation between the literally
    printed `qxGQPaper` (using `Xᵀ ⊗ I_m`) and the true linear `Q`-factor derivative `qxGQ`.
  - `frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le` and
    `frobNorm_deltaQ_le_of_modified_perturbation`: rigorous `Q`-factor Frobenius perturbation
    bounds derived from `(2.34)` and Theorem 2.4 under
    `spectralNorm X⁻¹ * frobNorm ΔX ≤ 1 / Real.sqrt 2`.
- **Source discrepancy counterexamples**:
  - `erratum_thm21_square_assumption_counterexample`: on `Fin 8 × Fin 4` (`m > n`), `(2.4)` and
    `‖ΔA A†‖_2 = 19 / 20 < 1` hold with `Qᵀ ΔA = 0`, yet `1 / Real.sqrt 2 < frobNorm (ΔX * X⁻¹)`.
  - `erratum_remark216_frob_denom_counterexample`: on `Fin 4 × Fin 4` (`A = Q = X = 1`,
    `ΔA = (1 / 100) • 1`), dividing `frobNorm (Qᵀ * ΔA)` by `frobNorm A = 2` instead of
    `spectralNorm A = 1` in `(2.16)` underestimates `frobNorm ΔX / spectralNorm X`.
  - `erratum_remark217_discriminant_counterexample`: on `Fin 4 × Fin 2` (`m > n`), both
    `‖ΔA A†‖_2 = 1 / 2 < 1` and `(2.4)` hold while the discriminant under the square root in
    `(2.17)` is strictly negative (`-2 * Real.sqrt 2 < 0`).

## Source correspondence

- `arXiv:2502.04698v1`, Section 2.1, Remark 2.2 (`paper_2.tex`, L422–430, Equations
  `(2.16)`–`(2.17)`): `repairedRemark216Bound`, `remark217Bound`, `thm21RelBound`,
  `frobNorm_deltaX_div_spectralNorm_le_remark216`, `frobNorm_deltaX_div_spectralNorm_le_remark217`,
  `frobNorm_deltaX_div_spectralNorm_le_remark216_of_sq`,
  `frobNorm_deltaX_div_spectralNorm_le_remark217_of_sq`, `repairedRemark216Bound_le_remark217Bound`,
  `remark217Bound_le_thm21RelBound`.
- `arXiv:2502.04698v1`, Section 2.1, Remark 2.3 (`paper_2.tex`, L432–438, Equation `(2.18)`):
  `remark218_first_order_const_comparison`, `remark218_first_order_bound_le_thm21`.
- `arXiv:2502.04698v1`, Section 2.2, Remark 2.5 (`paper_2.tex`, L537–564, `(2.33)`–`(2.35)`):
  `qx_perturbed_deltaA_expansion`, `qx_perturbed_deltaQ_expanded_eq`, `vec_deltaQ_eq_remark235`,
  `qxGQPaper_sub_qxGQ`, `qxGQPaper_mulVec_vec_eq`,
  `frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le`,
  `frobNorm_deltaQ_le_of_modified_perturbation`.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 1. Remarks 2.2–2.3: Sharp relative bounds `(2.16)`–`(2.17)` and `(2.18)` -/

section Remarks216To218

private lemma zero_lt_sqrt_three_halves_sub_one' : 0 < Real.sqrt (3 / 2) - 1 := by
  have h1 : (1 : ℝ) < Real.sqrt (3 / 2) := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  linarith

private lemma two_mul_add_sq_sqrt_three_halves_sub_one' :
    2 * (Real.sqrt (3 / 2) - 1) + (Real.sqrt (3 / 2) - 1) ^ 2 = 1 / 2 := by
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqrt_two_mul_sqrt_three_halves' : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
  refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  ring

private lemma sqrt_three_div_sqrt_two_sub_one' :
    Real.sqrt 3 / (Real.sqrt 2 - 1) = Real.sqrt 6 + Real.sqrt 3 := by
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    ring
  field_simp [(show 0 < Real.sqrt 2 - 1 by linarith).ne']
  calc Real.sqrt 3 = (Real.sqrt 2 ^ 2 - 1) * Real.sqrt 3 := by rw [hsq2]; ring
    _ = (Real.sqrt 2 - 1) * (Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 3) := by ring
    _ = (Real.sqrt 2 - 1) * (Real.sqrt 6 + Real.sqrt 3) := by rw [h23]

private lemma one_div_one_sub_inv_sqrt_two' : 1 / (1 - 1 / Real.sqrt 2) = 2 + Real.sqrt 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr h1_lt; linarith
  field_simp [hsqrt2_pos.ne', hden.ne']; linarith

private lemma le_mul_ciInf_of_forall' {α : Type*} [Nonempty α] (a c : ℝ) (hc : 0 ≤ c)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ∀ x, a ≤ f x * c) : a ≤ (⨅ x, f x) * c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [mul_zero] at h ⊢; exact h (Classical.arbitrary α)
  · have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    exact (div_le_iff₀ hc_pos).mp (le_ciInf fun x ↦ (div_le_iff₀ hc_pos).mpr (h x))

private lemma spectralNorm_pos_of_isUnit {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit X) : 0 < spectralNorm X := by
  have hne : X ≠ 0 := by
    rintro rfl
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hdet := (0 : Matrix (Fin n) (Fin n) ℝ).isUnit_iff_isUnit_det.mp hX
    simp at hdet
  exact (spectralNorm_nonneg X).lt_of_ne' (fun h ↦ hne ((spectralNorm_eq_zero_iff).mp h))

/-- Repaired right-hand side of **Equation `(2.16)`** in Remark `2.2` (`paper_2.tex`, L425),
replacing the printed first denominator `‖A‖_F` with `‖A‖_2 = spectralNorm A`. -/
noncomputable def repairedRemark216Bound {m n : ℕ} (A Q ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.sqrt 2 *
    (⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
    (frobNorm (Qᵀ * ΔA) / spectralNorm A +
      kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))) /
  (Real.sqrt 2 - 1 +
    Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
      2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2))

/-- Definitional expansion of `repairedRemark216Bound`. -/
theorem repairedRemark216Bound_def {m n : ℕ} (A Q ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    repairedRemark216Bound A Q ΔA X =
      (Real.sqrt 2 *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm (Qᵀ * ΔA) / spectralNorm A +
          kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))) /
      (Real.sqrt 2 - 1 +
        Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
          2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2)) := by
  rfl

/-- Right-hand side of **Equation `(2.17)`** in Remark `2.2` (`paper_2.tex`, L426). -/
noncomputable def remark217Bound {m n : ℕ} (A ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.sqrt 3 *
    (⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
    (frobNorm ΔA / spectralNorm A)) /
  (Real.sqrt 2 - 1 +
    Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
      2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2))

/-- Definitional expansion of `remark217Bound`. -/
theorem remark217Bound_def {m n : ℕ} (A ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    remark217Bound A ΔA X =
      (Real.sqrt 3 *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm ΔA / spectralNorm A)) /
      (Real.sqrt 2 - 1 +
        Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
          2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2)) := by
  rfl

/-- Relative form of the Theorem 2.1 bound `(2.2)` divided by `spectralNorm X`. -/
noncomputable def thm21RelBound {m n : ℕ} (Q ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Real.sqrt 6 + Real.sqrt 3) *
    (⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
    spectralNorm Q * frobNorm ΔA) / spectralNorm X

/-- Definitional expansion of `thm21RelBound`. -/
theorem thm21RelBound_def {m n : ℕ} (Q ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    thm21RelBound Q ΔA X =
      ((Real.sqrt 6 + Real.sqrt 3) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q * frobNorm ΔA) / spectralNorm X := by
  rfl

private lemma frobNorm_mul_inv_le_kappa2_mul_div {m n : ℕ} (hn : 0 < n)
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) :
    frobNorm (ΔA * X⁻¹) ≤ kappa2 A * (frobNorm ΔA / spectralNorm A) := by
  have hX_pos : 0 < spectralNorm X := spectralNorm_pos_of_isUnit hn hQX.isUnit_right
  have hA_eq : spectralNorm A = spectralNorm X := hQX.spectralNorm_eq
  have hA_pos : 0 < spectralNorm A := hA_eq ▸ hX_pos
  have hkap : kappa2 A = spectralNorm A * spectralNorm X⁻¹ := by
    rw [kappa2_def, hQX.spectralNorm_pinv_eq]
  calc frobNorm (ΔA * X⁻¹)
      ≤ frobNorm ΔA * spectralNorm X⁻¹ := frobNorm_mul_le_frobNorm_mul_spectralNorm ΔA X⁻¹
    _ = (spectralNorm A * spectralNorm X⁻¹) * (frobNorm ΔA / spectralNorm A) := by
        field_simp [hA_pos.ne']
    _ = kappa2 A * (frobNorm ΔA / spectralNorm A) := by rw [hkap]

/-- **Repaired Equation `(2.16)`** in Remark `2.2` (`paper_2.tex`, L425): under
`kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1` and `0 < n`,
`frobNorm ΔX / spectralNorm X ≤ repairedRemark216Bound A Q ΔA X`. -/
theorem frobNorm_deltaX_div_spectralNorm_le_remark216 {m n : ℕ} (hn : 0 < n)
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ} (hQX : IsQXFactorization A Q X)
    (hΔA : IsCentrosymmetric ΔA) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔX / spectralNorm X ≤ repairedRemark216Bound A Q ΔA X := by
  have hX_pos : 0 < spectralNorm X := spectralNorm_pos_of_isUnit hn hQX.isUnit_right
  have hA_eq : spectralNorm A = spectralNorm X := hQX.spectralNorm_eq
  have hA_pos : 0 < spectralNorm A := hA_eq ▸ hX_pos
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hf_le_r : frobNorm (ΔA * X⁻¹) ≤ kappa2 A * (frobNorm ΔA / spectralNorm A) :=
    frobNorm_mul_inv_le_kappa2_mul_div hn hQX
  have hcond_f : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 := hf_le_r.trans hcond
  obtain ⟨h28, _⟩ := frobNorm_deltaX_mul_inv_le hQX hΔA hQX' hcond_f
  let r : ℝ := kappa2 A * (frobNorm ΔA / spectralNorm A)
  let disc : ℝ := 1 - 4 * r - 2 * r ^ 2
  have hkap_nn : 0 ≤ kappa2 A := by
    rw [kappa2_def]; exact mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)
  have hr_nn : 0 ≤ r :=
    mul_nonneg hkap_nn (div_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _))
  have hdisc_nn : 0 ≤ disc := by
    have h1 := two_mul_add_sq_sqrt_three_halves_sub_one'
    dsimp only [disc, r]; nlinarith
  have hq_le_r : frobNorm (Qᵀ * ΔA * X⁻¹) ≤ r :=
    (frobNorm_transpose_mul_mul_inv_le hQX).trans hf_le_r
  have hdisc_le : disc ≤
      1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2 := by
    dsimp only [disc]
    nlinarith [frobNorm_nonneg (Qᵀ * ΔA * X⁻¹), frobNorm_nonneg (ΔA * X⁻¹)]
  have hsqrt_le : Real.sqrt disc ≤
      Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2) :=
    Real.sqrt_le_sqrt hdisc_le
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden_pos : 0 < Real.sqrt 2 - 1 + Real.sqrt disc := by
    have := Real.sqrt_nonneg disc; linarith
  have h1_sub_ge : (Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2 ≤
      1 - frobNorm (ΔX * X⁻¹) := by
    have hrew : (Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2 =
        1 - (1 / Real.sqrt 2) * (1 - Real.sqrt disc) := by
      field_simp [hsqrt2_pos.ne']; ring
    rw [hrew]
    have hmul : (1 / Real.sqrt 2) *
        (1 - Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2)) ≤
        (1 / Real.sqrt 2) * (1 - Real.sqrt disc) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h1_sub_pos : 0 < (Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2 := by positivity
  let numTerm : ℝ :=
    frobNorm (Qᵀ * ΔA) / spectralNorm A + kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2)
  have hnum_nn : 0 ≤ numTerm :=
    add_nonneg (div_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _))
      (mul_nonneg hkap_nn (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hD_step : ∀ D : CentroPosDiag n,
      frobNorm ΔX / spectralNorm X ≤
        (Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          (Real.sqrt 2 * numTerm / (Real.sqrt 2 - 1 + Real.sqrt disc)) := by
    intro D
    let Xhat : Matrix (Fin n) (Fin n) ℝ := D.toMatrix⁻¹ * X
    have hdetD : IsUnit D.toMatrix.det :=
      D.toMatrix.isUnit_iff_isUnit_det.mp D.isUnit_toMatrix
    have hdetXhat : IsUnit Xhat.det := by
      dsimp only [Xhat]; rw [Matrix.det_mul]
      exact IsUnit.mul (Matrix.isUnit_nonsing_inv_det D.toMatrix hdetD) hdetX
    have hl2 : Xhat.l2CondNumber = spectralNorm Xhat * spectralNorm Xhat⁻¹ := by
      rw [l2CondNumber_def, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
    have hspr_ge1 : 1 ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg D.centroDiagSpread])
    have hcore := frobNorm_deltaX_mul_scaled_inv_le hQX hQX' D
    have hleft : ((Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2) * frobNorm (ΔX * Xhat⁻¹) ≤
        (1 - frobNorm (ΔX * X⁻¹)) * frobNorm (ΔX * Xhat⁻¹) :=
      mul_le_mul_of_nonneg_right h1_sub_ge (frobNorm_nonneg _)
    have ht1 : frobNorm (Qᵀ * ΔA * Xhat⁻¹) * spectralNorm Xhat ≤
        Xhat.l2CondNumber * frobNorm (Qᵀ * ΔA) := by
      calc frobNorm (Qᵀ * ΔA * Xhat⁻¹) * spectralNorm Xhat
          ≤ (frobNorm (Qᵀ * ΔA) * spectralNorm Xhat⁻¹) * spectralNorm Xhat :=
            mul_le_mul_of_nonneg_right (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
              (spectralNorm_nonneg _)
        _ = Xhat.l2CondNumber * frobNorm (Qᵀ * ΔA) := by rw [hl2]; ring
    have ht2 : frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) * spectralNorm Xhat ≤
        Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A)) := by
      have hkap : kappa2 A = spectralNorm A * spectralNorm X⁻¹ := by
        rw [kappa2_def, hQX.spectralNorm_pinv_eq]
      have h1 : frobNorm (ΔA * X⁻¹) ≤ frobNorm ΔA * spectralNorm X⁻¹ :=
        frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      have h2 : frobNorm (ΔA * Xhat⁻¹) ≤ frobNorm ΔA * spectralNorm Xhat⁻¹ :=
        frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      calc frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) * spectralNorm Xhat
          ≤ (frobNorm ΔA * spectralNorm X⁻¹) * (frobNorm ΔA * spectralNorm Xhat⁻¹) *
              spectralNorm Xhat :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (frobNorm_nonneg _)
                (mul_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _)))
              (spectralNorm_nonneg _)
        _ = (spectralNorm Xhat * spectralNorm Xhat⁻¹) *
              ((spectralNorm A * spectralNorm X⁻¹) * (frobNorm ΔA ^ 2 / spectralNorm A)) := by
            field_simp [hA_pos.ne']
        _ = Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A)) := by
            rw [hl2, hkap]
    have hXeq : ΔX = (ΔX * Xhat⁻¹) * Xhat := by
      rw [Matrix.mul_assoc, Xhat.nonsing_inv_mul hdetXhat, Matrix.mul_one]
    have hX_le : frobNorm ΔX ≤ frobNorm (ΔX * Xhat⁻¹) * spectralNorm Xhat := by
      conv_lhs => rw [hXeq]
      exact frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
    have hmul_ineq :
        ((Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2) * frobNorm ΔX ≤
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * Xhat.l2CondNumber *
            (frobNorm (Qᵀ * ΔA) + kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A)) := by
      have hA_term :
          Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            (frobNorm (Qᵀ * ΔA * Xhat⁻¹) * spectralNorm Xhat) ≤
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (Xhat.l2CondNumber * frobNorm (Qᵀ * ΔA)) :=
        mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg _)
      have hB_term :
          frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) * spectralNorm Xhat ≤
            Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              (Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A))) := by
        calc frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) * spectralNorm Xhat
            ≤ Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A)) := ht2
          _ = 1 * (Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A))) := by
              ring
          _ ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) *
                (Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A))) := by
              refine mul_le_mul_of_nonneg_right hspr_ge1 ?_
              exact mul_nonneg (l2CondNumber_nonneg _)
                (mul_nonneg hkap_nn (div_nonneg (sq_nonneg _) (spectralNorm_nonneg _)))
      calc ((Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2) * frobNorm ΔX
          ≤ ((Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2) *
              (frobNorm (ΔX * Xhat⁻¹) * spectralNorm Xhat) :=
            mul_le_mul_of_nonneg_left hX_le h1_sub_pos.le
        _ = (((Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2) * frobNorm (ΔX * Xhat⁻¹)) *
              spectralNorm Xhat := by ring
        _ ≤ (Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm (Qᵀ * ΔA * Xhat⁻¹) +
              frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹)) * spectralNorm Xhat :=
            mul_le_mul_of_nonneg_right (hleft.trans hcore) (spectralNorm_nonneg _)
        _ = Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              (frobNorm (Qᵀ * ΔA * Xhat⁻¹) * spectralNorm Xhat) +
              frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) * spectralNorm Xhat := by ring
        _ ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) * (Xhat.l2CondNumber * frobNorm (Qᵀ * ΔA)) +
              Real.sqrt (1 + D.centroDiagSpread ^ 2) *
                (Xhat.l2CondNumber * (kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A))) :=
            add_le_add hA_term hB_term
        _ = Real.sqrt (1 + D.centroDiagSpread ^ 2) * Xhat.l2CondNumber *
              (frobNorm (Qᵀ * ΔA) + kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A)) := by ring
    have hdiv1 :
        frobNorm ΔX ≤
          (Real.sqrt (1 + D.centroDiagSpread ^ 2) * Xhat.l2CondNumber *
            (frobNorm (Qᵀ * ΔA) + kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A))) /
          ((Real.sqrt 2 - 1 + Real.sqrt disc) / Real.sqrt 2) :=
      (le_div_iff₀' h1_sub_pos).mpr hmul_ineq
    have hdiv2 := div_le_div_of_nonneg_right hdiv1 hX_pos.le
    refine hdiv2.trans_eq ?_
    dsimp only [numTerm, Xhat]
    rw [← hA_eq]
    field_simp [hA_pos.ne', hden_pos.ne', hsqrt2_pos.ne']
  have hinf := le_mul_ciInf_of_forall' (frobNorm ΔX / spectralNorm X)
    (Real.sqrt 2 * numTerm / (Real.sqrt 2 - 1 + Real.sqrt disc))
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnum_nn) hden_pos.le)
    (fun D : CentroPosDiag n ↦
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber)
    (fun D ↦ mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _))
    hD_step
  refine hinf.trans_eq ?_
  rw [repairedRemark216Bound_def]
  dsimp only [numTerm, disc, r]
  field_simp [hden_pos.ne', hsqrt2_pos.ne']

/-- Comparison between **Equation `(2.16)`** and **Equation `(2.17)`** (`paper_2.tex`, L425–428):
`(2.16)` is at least as sharp as `(2.17)` (`repairedRemark216Bound ≤ remark217Bound`, matching
the display `(2.16) ≤ (2.17)` at `paper_2.tex`, L425–426 despite the reversed prose at L428). -/
theorem repairedRemark216Bound_le_remark217Bound {m n : ℕ} (hn : 0 < n)
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X)
    (hcond : kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1) :
    repairedRemark216Bound A Q ΔA X ≤ remark217Bound A ΔA X := by
  have hX_pos : 0 < spectralNorm X := spectralNorm_pos_of_isUnit hn hQX.isUnit_right
  have hA_pos : 0 < spectralNorm A := hQX.spectralNorm_eq ▸ hX_pos
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hQt_le : frobNorm (Qᵀ * ΔA) ≤ frobNorm ΔA := by
    calc frobNorm (Qᵀ * ΔA) ≤ spectralNorm Qᵀ * frobNorm ΔA :=
          frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm ΔA :=
          mul_le_mul_of_nonneg_right
            (by rw [spectralNorm_transpose]; exact hQP.spectralNorm_le_one) (frobNorm_nonneg _)
      _ = frobNorm ΔA := one_mul _
  have hnum_le :
      Real.sqrt 2 * (frobNorm (Qᵀ * ΔA) / spectralNorm A +
        kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2)) ≤
        Real.sqrt 3 * (frobNorm ΔA / spectralNorm A) := by
    have h1 : frobNorm (Qᵀ * ΔA) / spectralNorm A ≤ frobNorm ΔA / spectralNorm A :=
      div_le_div_of_nonneg_right hQt_le hA_pos.le
    have h2 : kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2) ≤
        (Real.sqrt (3 / 2) - 1) * (frobNorm ΔA / spectralNorm A) := by
      have heq : kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2) =
          (kappa2 A * (frobNorm ΔA / spectralNorm A)) * (frobNorm ΔA / spectralNorm A) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcond
        (div_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _))
    calc Real.sqrt 2 * (frobNorm (Qᵀ * ΔA) / spectralNorm A +
            kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))
        ≤ Real.sqrt 2 * (frobNorm ΔA / spectralNorm A +
            (Real.sqrt (3 / 2) - 1) * (frobNorm ΔA / spectralNorm A)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * Real.sqrt (3 / 2)) * (frobNorm ΔA / spectralNorm A) := by ring
      _ = Real.sqrt 3 * (frobNorm ΔA / spectralNorm A) := by
          rw [sqrt_two_mul_sqrt_three_halves']
  have hinf_nn : 0 ≤ ⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber :=
    Real.iInf_nonneg fun D ↦ mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _)
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden_pos : 0 < Real.sqrt 2 - 1 +
      Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
        2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2) := by
    have := Real.sqrt_nonneg (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
      2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2)
    linarith
  rw [repairedRemark216Bound_def, remark217Bound_def]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  calc Real.sqrt 2 *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm (Qᵀ * ΔA) / spectralNorm A +
          kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))
      = (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (Real.sqrt 2 * (frobNorm (Qᵀ * ΔA) / spectralNorm A +
          kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))) := by ring
    _ ≤ (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (Real.sqrt 3 * (frobNorm ΔA / spectralNorm A)) :=
        mul_le_mul_of_nonneg_left hnum_le hinf_nn
    _ = Real.sqrt 3 *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm ΔA / spectralNorm A) := by ring

/-- **Equation `(2.17)`** in Remark `2.2` (`paper_2.tex`, L426): under
`kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1` and `0 < n`,
`frobNorm ΔX / spectralNorm X ≤ remark217Bound A ΔA X`. -/
theorem frobNorm_deltaX_div_spectralNorm_le_remark217 {m n : ℕ} (hn : 0 < n)
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ} (hQX : IsQXFactorization A Q X)
    (hΔA : IsCentrosymmetric ΔA) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔX / spectralNorm X ≤ remark217Bound A ΔA X :=
  (frobNorm_deltaX_div_spectralNorm_le_remark216 hn hQX hΔA hQX' hcond).trans
    (repairedRemark216Bound_le_remark217Bound hn hQX hcond)

/-- Comparison between **Equation `(2.17)`** and Theorem 2.1's bound **`(2.2)`** (`paper_2.tex`,
L428): `remark217Bound A ΔA X ≤ thm21RelBound Q ΔA X`. -/
theorem remark217Bound_le_thm21RelBound {m n : ℕ} (hn : 0 < n)
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) :
    remark217Bound A ΔA X ≤ thm21RelBound Q ΔA X := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hQ_eq : spectralNorm Q = 1 := hQP.spectralNorm_eq_one hn
  have hA_eq : spectralNorm A = spectralNorm X := hQX.spectralNorm_eq
  have hX_pos : 0 < spectralNorm X := spectralNorm_pos_of_isUnit hn hQX.isUnit_right
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden_ge : Real.sqrt 2 - 1 ≤ Real.sqrt 2 - 1 +
      Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
        2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hinf_nn : 0 ≤ ⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber :=
    Real.iInf_nonneg fun D ↦ mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _)
  have hnum_nn : 0 ≤ Real.sqrt 3 *
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
      (frobNorm ΔA / spectralNorm A) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hinf_nn)
      (div_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _))
  rw [remark217Bound_def, thm21RelBound_def]
  calc (Real.sqrt 3 *
          (⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          (frobNorm ΔA / spectralNorm A)) /
        (Real.sqrt 2 - 1 +
          Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
            2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2))
      ≤ (Real.sqrt 3 *
          (⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          (frobNorm ΔA / spectralNorm A)) / (Real.sqrt 2 - 1) :=
        div_le_div_of_nonneg_left hnum_nn (by linarith) hden_ge
    _ = (Real.sqrt 3 / (Real.sqrt 2 - 1)) *
          (⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          (frobNorm ΔA / spectralNorm A) := by ring
    _ = ((Real.sqrt 6 + Real.sqrt 3) *
          (⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          spectralNorm Q * frobNorm ΔA) / spectralNorm X := by
        rw [sqrt_three_div_sqrt_two_sub_one', hQ_eq, hA_eq]; ring

private lemma kappa2_eq_l2CondNumber_of_isQX_sq {n : ℕ} {A Q X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) : kappa2 A = A.l2CondNumber := by
  obtain ⟨hQP, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hinv : A⁻¹ = X⁻¹ * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (X⁻¹ * Qᵀ) = (Q * X) * (X⁻¹ * Qᵀ) := by rw [hAX]
      _ = Q * (X * X⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [X.mul_nonsing_inv hdetX, Matrix.mul_one, hQP.mul_transpose_eq_one]
  rw [kappa2_def, hQX.pinv_eq, ← hinv, l2CondNumber_def, spectralNorm_eq_l2_opNorm,
    spectralNorm_eq_l2_opNorm]

/-- Square-matrix (`m = n`) specialization of **Equation `(2.16)`** expressed directly with
`A.l2CondNumber` and `frobNorm (Qᵀ * ΔA) = frobNorm ΔA`. -/
theorem frobNorm_deltaX_div_spectralNorm_le_remark216_of_sq {n : ℕ} (hn : 0 < n)
    {A Q ΔA X ΔX ΔQ : Matrix (Fin n) (Fin n) ℝ} (hQX : IsQXFactorization A Q X)
    (hΔA : IsCentrosymmetric ΔA) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : A.l2CondNumber * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔX / spectralNorm X ≤
      (Real.sqrt 2 *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm ΔA / spectralNorm A +
          A.l2CondNumber * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))) /
      (Real.sqrt 2 - 1 +
        Real.sqrt (1 - 4 * A.l2CondNumber * (frobNorm ΔA / spectralNorm A) -
          2 * A.l2CondNumber ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2)) := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hQ_frob : frobNorm (Qᵀ * ΔA) = frobNorm ΔA := by
    calc frobNorm (Qᵀ * ΔA) = frobNorm (Q * (Qᵀ * ΔA)) :=
          (frobNorm_mul_of_transpose_mul_self hQP.transpose_mul_self _).symm
      _ = frobNorm ΔA := by rw [← Matrix.mul_assoc, hQP.mul_transpose_eq_one, Matrix.one_mul]
  have hkap : kappa2 A = A.l2CondNumber := kappa2_eq_l2CondNumber_of_isQX_sq hQX
  have hcond' : kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1 := by
    rwa [hkap]
  have h := frobNorm_deltaX_div_spectralNorm_le_remark216 hn hQX hΔA hQX' hcond'
  rwa [repairedRemark216Bound_def, hQ_frob, hkap] at h

/-- Square-matrix (`m = n`) specialization of **Equation `(2.17)`** expressed directly with
`A.l2CondNumber`. -/
theorem frobNorm_deltaX_div_spectralNorm_le_remark217_of_sq {n : ℕ} (hn : 0 < n)
    {A Q ΔA X ΔX ΔQ : Matrix (Fin n) (Fin n) ℝ} (hQX : IsQXFactorization A Q X)
    (hΔA : IsCentrosymmetric ΔA) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : A.l2CondNumber * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔX / spectralNorm X ≤
      (Real.sqrt 3 *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm ΔA / spectralNorm A)) /
      (Real.sqrt 2 - 1 +
        Real.sqrt (1 - 4 * A.l2CondNumber * (frobNorm ΔA / spectralNorm A) -
          2 * A.l2CondNumber ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2)) := by
  have hkap : kappa2 A = A.l2CondNumber := kappa2_eq_l2CondNumber_of_isQX_sq hQX
  have hcond' : kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1 := by
    rwa [hkap]
  have h := frobNorm_deltaX_div_spectralNorm_le_remark217 hn hQX hΔA hQX' hcond'
  rwa [remark217Bound_def, hkap] at h

/-- **Remark `2.3` (`paper_2.tex`, L432–438)**: comparison between the first-order constant `1` in
`(2.18)` and the rigorous constant `Real.sqrt 6 + Real.sqrt 3` in `(2.2)`. -/
theorem remark218_first_order_const_comparison :
    (1 : ℝ) ≤ Real.sqrt 6 + Real.sqrt 3 ∧ (1 : ℝ) < Real.sqrt 6 + Real.sqrt 3 := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have h6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  exact ⟨by linarith, by linarith⟩

/-- **Remark `2.3` (`paper_2.tex`, L432–438)**: the first-order perturbation bound `(2.18)` is
bounded above by the rigorous bound `(2.2)` up to the constant factor `Real.sqrt 6 + Real.sqrt 3`.
-/
theorem remark218_first_order_bound_le_thm21 {m n : ℕ} (Q ΔA : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
      spectralNorm Q * frobNorm ΔA ≤
    (Real.sqrt 6 + Real.sqrt 3) *
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
      spectralNorm Q * frobNorm ΔA := by
  have hinf_nn : 0 ≤ ⨅ D : CentroPosDiag n,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber :=
    Real.iInf_nonneg fun D ↦ mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _)
  have hterm_nn : 0 ≤
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
      spectralNorm Q * frobNorm ΔA :=
    mul_nonneg (mul_nonneg hinf_nn (spectralNorm_nonneg Q)) (frobNorm_nonneg ΔA)
  calc (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q * frobNorm ΔA
      = 1 * ((⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q * frobNorm ΔA) := (one_mul _).symm
    _ ≤ (Real.sqrt 6 + Real.sqrt 3) *
          ((⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          spectralNorm Q * frobNorm ΔA) :=
        mul_le_mul_of_nonneg_right remark218_first_order_const_comparison.1 hterm_nn
    _ = (Real.sqrt 6 + Real.sqrt 3) *
          (⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
          spectralNorm Q * frobNorm ΔA := by ring

end Remarks216To218

/-! ### 2. Section 2.2 Remark `(2.33)`–`(2.35)`: Matrix/vector equations and `Q`-factor bound -/

section Section22Remark233To235

/-- **Equation `(2.33)`** (`paper_2.tex`, L539): expanded perturbation identity
`ΔA = Q * ΔX + ΔQ * X + ΔQ * ΔX`. -/
theorem qx_perturbed_deltaA_expansion {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} (hAX : A = Q * X)
    (hAX' : A + ΔA = (Q + ΔQ) * (X + ΔX)) :
    ΔA = Q * ΔX + ΔQ * X + ΔQ * ΔX := by
  have h1 : A + ΔA = Q * X + (Q * ΔX + ΔQ * X + ΔQ * ΔX) := by
    rw [hAX']; simp only [Matrix.add_mul, Matrix.mul_add]; abel
  rw [hAX] at h1
  exact add_left_cancel h1

/-- **Equation `(2.34)`** (`paper_2.tex`, L543): post-multiplying `(2.33)` by `X⁻¹` yields
`ΔQ = ΔA * X⁻¹ - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹`. -/
theorem qx_perturbed_deltaQ_expanded_eq {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} (hUX : IsUnit X) (hAX : A = Q * X)
    (hAX' : A + ΔA = (Q + ΔQ) * (X + ΔX)) :
    ΔQ = ΔA * X⁻¹ - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹ := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hUX
  have h233 := qx_perturbed_deltaA_expansion hAX hAX'
  have hmul := congrArg (fun M ↦ M * X⁻¹) h233
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc ΔQ X X⁻¹, X.mul_nonsing_inv hdetX,
    Matrix.mul_one] at hmul
  calc ΔQ = (Q * ΔX * X⁻¹ + ΔQ + ΔQ * ΔX * X⁻¹) - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹ := by abel
    _ = ΔA * X⁻¹ - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹ := by rw [← hmul]

/-- **Equation `(2.35)`** (`paper_2.tex`, L547, with `I_m` for rectangular `m × n`): vectorized
perturbation equation for `ΔQ.vec`. -/
theorem vec_deltaQ_eq_remark235 {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} (hUX : IsUnit X) (hAX : A = Q * X)
    (hAX' : A + ΔA = (Q + ΔQ) * (X + ΔX)) :
    ΔQ.vec =
      (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ΔA.vec -
        (X⁻¹ᵀ ⊗ₖ Q) *ᵥ ΔX.vec -
        (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (ΔQ * ΔX).vec := by
  have h234 := qx_perturbed_deltaQ_expanded_eq hUX hAX hAX'
  have h1 : (ΔA * X⁻¹).vec = (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ΔA.vec := by
    simpa only [Matrix.one_mul] using vec_mul_mul_eq_kronecker (1 : Matrix (Fin m) (Fin m) ℝ) ΔA X⁻¹
  have h2 : (Q * ΔX * X⁻¹).vec = (X⁻¹ᵀ ⊗ₖ Q) *ᵥ ΔX.vec :=
    vec_mul_mul_eq_kronecker Q ΔX X⁻¹
  have h3 : (ΔQ * ΔX * X⁻¹).vec =
      (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (ΔQ * ΔX).vec := by
    simpa only [Matrix.one_mul] using
      vec_mul_mul_eq_kronecker (1 : Matrix (Fin m) (Fin m) ℝ) (ΔQ * ΔX) X⁻¹
  calc ΔQ.vec = (ΔA * X⁻¹ - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹).vec := by rw [← h234]
    _ = (ΔA * X⁻¹).vec - (Q * ΔX * X⁻¹).vec - (ΔQ * ΔX * X⁻¹).vec := by rw [vec_sub, vec_sub]
    _ = (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ΔA.vec -
          (X⁻¹ᵀ ⊗ₖ Q) *ᵥ ΔX.vec -
          (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (ΔQ * ΔX).vec := by rw [h1, h2, h3]

/-- Exact difference between the literally printed `qxGQPaper` (`paper_2.tex`, L556, `Xᵀ ⊗ I_m`)
and the true linear `Q`-factor derivative `qxGQ` (`(X⁻ᵀ ⊗ I_m) - ...`). -/
theorem qxGQPaper_sub_qxGQ {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    qxGQPaper Q X - qxGQ Q X = (Xᵀ - X⁻¹ᵀ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [qxGQPaper_def, qxGQ_def, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  ring

/-- Action of `qxGQPaper Q X` on `ΔA.vec` expressed in terms of `qxGQ Q X *ᵥ ΔA.vec`. -/
theorem qxGQPaper_mulVec_vec_eq {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ) :
    qxGQPaper Q X *ᵥ ΔA.vec = qxGQ Q X *ᵥ ΔA.vec + (ΔA * (X - X⁻¹)).vec := by
  have hdiff := congrArg (fun M ↦ M *ᵥ ΔA.vec) (qxGQPaper_sub_qxGQ Q X)
  rw [sub_mulVec, ← transpose_sub,
    ← vec_mul_mul_eq_kronecker (1 : Matrix (Fin m) (Fin m) ℝ) ΔA (X - X⁻¹),
    Matrix.one_mul] at hdiff
  exact (sub_eq_iff_eq_add.mp hdiff).trans (add_comm _ _)

/-- **Rigorous `Q`-factor Frobenius perturbation bound** in Section 2.2 (`paper_2.tex`, L550–562):
whenever `spectralNorm X⁻¹ * frobNorm ΔX ≤ 1 / Real.sqrt 2`, equation `(2.34)` implies
`frobNorm ΔQ ≤ (2 + Real.sqrt 2) * spectralNorm X⁻¹ * (frobNorm ΔA + frobNorm ΔX)`. -/
theorem frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le {m n : ℕ}
    {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hsmall : spectralNorm X⁻¹ * frobNorm ΔX ≤ 1 / Real.sqrt 2) :
    frobNorm ΔQ ≤ (2 + Real.sqrt 2) * spectralNorm X⁻¹ * (frobNorm ΔA + frobNorm ΔX) := by
  obtain ⟨hQP, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, _, _, hAX'⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX'
  have h234 := qx_perturbed_deltaQ_expanded_eq hQX.isUnit_right hAX hAX'
  have ht1 : frobNorm (ΔA * X⁻¹) ≤ frobNorm ΔA * spectralNorm X⁻¹ :=
    frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
  have ht2 : frobNorm (Q * ΔX * X⁻¹) ≤ frobNorm ΔX * spectralNorm X⁻¹ := by
    calc frobNorm (Q * ΔX * X⁻¹)
        ≤ frobNorm (Q * ΔX) * spectralNorm X⁻¹ := frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ (spectralNorm Q * frobNorm ΔX) * spectralNorm X⁻¹ :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
            (spectralNorm_nonneg _)
      _ ≤ (1 * frobNorm ΔX) * spectralNorm X⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hQP.spectralNorm_le_one (frobNorm_nonneg _))
            (spectralNorm_nonneg _)
      _ = frobNorm ΔX * spectralNorm X⁻¹ := by ring
  have ht3 : frobNorm (ΔQ * ΔX * X⁻¹) ≤ (1 / Real.sqrt 2) * frobNorm ΔQ := by
    calc frobNorm (ΔQ * ΔX * X⁻¹) = frobNorm (ΔQ * (ΔX * X⁻¹)) := by simp only [Matrix.mul_assoc]
      _ ≤ frobNorm ΔQ * frobNorm (ΔX * X⁻¹) := frobNorm_mul_le _ _
      _ ≤ frobNorm ΔQ * (frobNorm ΔX * spectralNorm X⁻¹) :=
          mul_le_mul_of_nonneg_left (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
            (frobNorm_nonneg _)
      _ = (spectralNorm X⁻¹ * frobNorm ΔX) * frobNorm ΔQ := by ring
      _ ≤ (1 / Real.sqrt 2) * frobNorm ΔQ :=
          mul_le_mul_of_nonneg_right hsmall (frobNorm_nonneg _)
  have hsum : frobNorm ΔQ ≤
      spectralNorm X⁻¹ * (frobNorm ΔA + frobNorm ΔX) + (1 / Real.sqrt 2) * frobNorm ΔQ := by
    have htri : frobNorm ΔQ ≤
        frobNorm (ΔA * X⁻¹) + frobNorm (Q * ΔX * X⁻¹) + frobNorm (ΔQ * ΔX * X⁻¹) := by
      conv_lhs => rw [h234]
      exact (frobNorm_sub_le _ _).trans (add_le_add (frobNorm_sub_le _ _) le_rfl)
    linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr h1_lt_sqrt2; linarith
  have hdiv := (le_div_iff₀' hden_pos).mpr (show (1 - 1 / Real.sqrt 2) * frobNorm ΔQ ≤
    spectralNorm X⁻¹ * (frobNorm ΔA + frobNorm ΔX) by linarith)
  rw [div_eq_mul_one_div, mul_comm, one_div_one_sub_inv_sqrt_two'] at hdiv
  exact hdiv.trans_eq (by ring)

/-- Combined `Q`-factor bound in Section 2.2 (`paper_2.tex`, L561) pairing
`frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le` with Theorem 2.4
(`existsUnique_qx_perturbation_modified`). -/
theorem frobNorm_deltaQ_le_of_modified_perturbation {m n : ℕ}
    {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (h219 : spectralNorm (qxHX X) *
      (spectralNorm (qxGX Q X) * frobNorm ΔA + spectralNorm (qxHX X) * frobNorm ΔA ^ 2) < 1 / 4)
    (hsmall : spectralNorm X⁻¹ * ((1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA) ≤
      1 / Real.sqrt 2) :
    frobNorm ΔQ ≤
      2 * (2 + Real.sqrt 2) * spectralNorm X⁻¹ * (1 + spectralNorm (qxGX Q X)) * frobNorm ΔA := by
  obtain ⟨dQX, ⟨hdQX, h222a, h222b, h222c⟩, -⟩ :=
    existsUnique_qx_perturbation_modified hQX hΔA h219
  obtain ⟨_, hXeq⟩ := isQXFactorization_unique hQX' hdQX
  have hdX : ΔX = dQX.2 := add_left_cancel hXeq
  have hdX' : frobNorm ΔX ≤ (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA :=
    hdX ▸ (h222a.trans (h222b.trans h222c))
  have hsmall' : spectralNorm X⁻¹ * frobNorm ΔX ≤ 1 / Real.sqrt 2 :=
    (mul_le_mul_of_nonneg_left hdX' (spectralNorm_nonneg _)).trans hsmall
  have hq := frobNorm_deltaQ_le_of_spectralNorm_inv_mul_frobNorm_le hQX hQX' hsmall'
  have hsqrt_pos : 0 < 2 + Real.sqrt 2 := by positivity
  calc frobNorm ΔQ
      ≤ (2 + Real.sqrt 2) * spectralNorm X⁻¹ * (frobNorm ΔA + frobNorm ΔX) := hq
    _ ≤ (2 + Real.sqrt 2) * spectralNorm X⁻¹ *
          (frobNorm ΔA + (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hdX')
          (mul_nonneg hsqrt_pos.le (spectralNorm_nonneg _))
    _ = 2 * (2 + Real.sqrt 2) * spectralNorm X⁻¹ * (1 + spectralNorm (qxGX Q X)) * frobNorm ΔA := by
        ring

end Section22Remark233To235

/-! ### 3. Section 2.1 source discrepancy counterexamples -/

section SourceErrata

private lemma isXMatrix_one' (n : ℕ) : IsXMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isXMatrix_def]
  refine ⟨?_, ?_⟩
  · rw [isCentrosymmetric_iff_apply]
    intro i j
    simp [Matrix.one_apply]
  · rw [isDoubleCone_def]
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    simp [hne]

private lemma hasPosConeDiag_one' (n : ℕ) : HasPosConeDiag (1 : Matrix (Fin n) (Fin n) ℝ) :=
  (hasPosConeDiag_def _).mpr
    ⟨fun i hi ↦ by simp [hi.ne], fun i _ ↦ by simp⟩

private lemma isPerplecticCols_one' (n : ℕ) : IsPerplecticCols (1 : Matrix (Fin n) (Fin n) ℝ) :=
  isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr
    ⟨((isXMatrix_def _).mp (isXMatrix_one' n)).1, by simp⟩

private lemma isQXFactorization_one' (n : ℕ) :
    IsQXFactorization (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 :=
  (isQXFactorization_def _ _ _).mpr
    ⟨isPerplecticCols_one' n, isXMatrix_one' n, hasPosConeDiag_one' n, by simp⟩

private lemma frobNorm_one_fin4 : frobNorm (1 : Matrix (Fin 4) (Fin 4) ℝ) = 2 := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) zero_le_two).mp ?_
  rw [frobNorm_sq_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul,
    Matrix.trace_one, Fintype.card_fin]
  norm_num

private def erratum1Q : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) ∨ (i.1 = 6 ∧ j.1 = 2) ∨ (i.1 = 7 ∧ j.1 = 3)
    then 1 else 0

private noncomputable def erratum1ΔA : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 1) ∨ (i.1 = 4 ∧ j.1 = 2) ∨ (i.1 = 5 ∧ j.1 = 3)
    then 19 / 20 else 0

private lemma erratum1_isQX :
    IsQXFactorization (erratum1Q * (1 : Matrix (Fin 4) (Fin 4) ℝ)) erratum1Q 1 := by
  have hQC : IsCentrosymmetric erratum1Q := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [erratum1Q, Matrix.of_apply, Fin.rev] <;> norm_num
  have hQO : erratum1Qᵀ * erratum1Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [erratum1Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_eight] <;> norm_num
  exact (isQXFactorization_def _ _ _).mpr
    ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩,
     isXMatrix_one' 4, hasPosConeDiag_one' 4, rfl⟩

private lemma erratum1_props :
    IsCentrosymmetric erratum1ΔA ∧
      (erratum1Q * (1 : Matrix (Fin 4) (Fin 4) ℝ) + erratum1ΔA)ᵀ *
          (erratum1Q * (1 : Matrix (Fin 4) (Fin 4) ℝ) + erratum1ΔA) =
        (761 / 400 : ℝ) • 1 ∧
      erratum1Qᵀ * erratum1ΔA = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [erratum1ΔA, Matrix.of_apply, Fin.rev] <;> norm_num
  · rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [erratum1Q, erratum1ΔA, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_eight, smul_eq_mul] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [erratum1Q, erratum1ΔA, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_eight] <;> norm_num

private lemma erratum1_spectralNorm_lt_one :
    spectralNorm (erratum1ΔA * erratum1Qᵀ) < 1 := by
  have hM : erratum1ΔA * erratum1Qᵀ =
      Matrix.of fun i j : Fin 8 ↦
        if (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 1) ∨ (i.1 = 4 ∧ j.1 = 6) ∨ (i.1 = 5 ∧ j.1 = 7)
        then (19 / 20 : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [erratum1Q, erratum1ΔA, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_four] <;> norm_num
  rw [spectralNorm_eq_l2_opNorm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 19 / 20)
    fun x ↦ ?_).trans_lt (by norm_num)
  have hv : ∀ k : Fin 8,
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) k =
        if k.1 = 2 then (19 / 20 : ℝ) * x.ofLp 0
        else if k.1 = 3 then (19 / 20 : ℝ) * x.ofLp 1
        else if k.1 = 4 then (19 / 20 : ℝ) * x.ofLp 6
        else if k.1 = 5 then (19 / 20 : ℝ) * x.ofLp 7
        else 0 := by
    intro k
    fin_cases k <;> simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_eight]
  change ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 0 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 1 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 2 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 3 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 4 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 5 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 6 ^ 2 +
      ((erratum1ΔA * erratum1Qᵀ) *ᵥ x.ofLp) 7 ^ 2 ≤ _
  rw [hv 0, hv 1, hv 2, hv 3, hv 4, hv 5, hv 6, hv 7]
  norm_num
  nlinarith [sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 3), sq_nonneg (x.ofLp 4), sq_nonneg (x.ofLp 5)]

/-- **Source Erratum 1 (`paper_2.tex`, L307–309, Equation `(2.4)` in Theorem 2.1 for `m > n`)**:
on `Fin 8 × Fin 4` (`m > n`), taking `Q = [e_0, e_1, e_6, e_7]`, `X = 1`, `A = Q * X`, and
centrosymmetric `ΔA` supported in rows `{2, 3, 4, 5}` with entries `19 / 20`, both
`‖ΔA A†‖_2 = 19 / 20 < 1` and printed condition `(2.4)` (`‖Qᵀ ΔA X⁻¹‖_F = 0 ≤ √(3/2) - 1`) hold,
yet `1 / √2 < 3 / 4 ≤ ‖ΔX X⁻¹‖_F`. -/
theorem erratum_thm21_square_assumption_counterexample :
    let Q : Matrix (Fin 8) (Fin 4) ℝ :=
      Matrix.of fun i j ↦
        if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) ∨ (i.1 = 6 ∧ j.1 = 2) ∨ (i.1 = 7 ∧ j.1 = 3)
        then 1 else 0
    let X : Matrix (Fin 4) (Fin 4) ℝ := 1
    let A : Matrix (Fin 8) (Fin 4) ℝ := Q * X
    let ΔA : Matrix (Fin 8) (Fin 4) ℝ :=
      Matrix.of fun i j ↦
        if (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 1) ∨ (i.1 = 4 ∧ j.1 = 2) ∨ (i.1 = 5 ∧ j.1 = 3)
        then 19 / 20 else 0
    let ΔQ : Matrix (Fin 8) (Fin 4) ℝ := (20 / Real.sqrt 761) • (A + ΔA) - Q
    let ΔX : Matrix (Fin 4) (Fin 4) ℝ := (Real.sqrt 761 / 20 - 1) • 1
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX) ∧
      spectralNorm (ΔA * A.pinv) < 1 ∧
      frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 ∧
      1 / Real.sqrt 2 < frobNorm (ΔX * X⁻¹) := by
  intro Q X A ΔA ΔQ ΔX
  have hQ_def : Q = erratum1Q := rfl
  have hΔA_def : ΔA = erratum1ΔA := rfl
  have hQX : IsQXFactorization A Q X := erratum1_isQX
  obtain ⟨hΔAC, hAA_gram, hQtΔA⟩ := erratum1_props
  have hsqrt761_pos : 0 < Real.sqrt 761 := Real.sqrt_pos.mpr (by norm_num)
  have hsq761 : Real.sqrt 761 ^ 2 = 761 := Real.sq_sqrt (by norm_num)
  have hQ'eq : Q + ΔQ = (20 / Real.sqrt 761) • (A + ΔA) := add_sub_cancel Q _
  have hX'eq : X + ΔX = (Real.sqrt 761 / 20) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; simp [X, ΔX]; ring
  have hQ'C : IsCentrosymmetric (Q + ΔQ) := by
    rw [hQ'eq]
    exact (hQX.isCentrosymmetric.add hΔAC).smul (20 / Real.sqrt 761)
  have hQ'O : (Q + ΔQ)ᵀ * (Q + ΔQ) = 1 := by
    rw [hQ'eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      show (A + ΔA)ᵀ * (A + ΔA) = (761 / 400 : ℝ) • 1 from hAA_gram, smul_smul, smul_smul]
    have hcoeff : (20 / Real.sqrt 761) * (20 / Real.sqrt 761) * (761 / 400) = 1 := by
      field_simp [hsqrt761_pos.ne']; linarith
    rw [hcoeff, one_smul]
  have hX'X : IsXMatrix (X + ΔX) := by
    rw [hX'eq]; exact (isXMatrix_one' 4).smul (Real.sqrt 761 / 20)
  have hpos761 : 0 < Real.sqrt 761 / 20 := div_pos hsqrt761_pos (by norm_num)
  have hX'pos : HasPosConeDiag (X + ΔX) := by
    rw [hX'eq]
    exact (hasPosConeDiag_def _).mpr
      ⟨fun i hi ↦ by simp [hi.ne, hpos761], fun i _ ↦ by simp [hpos761]⟩
  have hAX' : A + ΔA = (Q + ΔQ) * (X + ΔX) := by
    rw [hQ'eq, hX'eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have hcoeff : (20 / Real.sqrt 761) * (Real.sqrt 761 / 20) = 1 := by
      field_simp [hsqrt761_pos.ne']
    rw [hcoeff, one_smul]
  have hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX) :=
    (isQXFactorization_def _ _ _).mpr
      ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQ'C, hQ'O⟩, hX'X, hX'pos, hAX'⟩
  have h24 : frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 := by
    rw [hQ_def, hΔA_def, hQtΔA, Matrix.zero_mul, frobNorm_zero]
    exact zero_lt_sqrt_three_halves_sub_one'.le
  have hX1 : X = 1 := rfl
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    rw [hQX.pinv_eq, hX1, inv_one, Matrix.one_mul, hQ_def, hΔA_def]
    exact erratum1_spectralNorm_lt_one
  have hXinv : ΔX * X⁻¹ = (Real.sqrt 761 / 20 - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hX1, inv_one, Matrix.mul_one]
  have h275 : (275 / 10 : ℝ) ≤ Real.sqrt 761 := Real.le_sqrt_of_sq_le (by norm_num)
  have hfrob_dX : frobNorm (ΔX * X⁻¹) = (Real.sqrt 761 / 20 - 1) * 2 := by
    rw [hXinv, frobNorm_smul, abs_of_pos (by linarith), frobNorm_one_fin4]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hgt : 1 / Real.sqrt 2 < frobNorm (ΔX * X⁻¹) := by
    rw [hfrob_dX, div_lt_iff₀ hsqrt2_pos]
    nlinarith
  exact ⟨hQX, hΔAC, hQX', hpert, h24, hgt⟩

/-- **Source Erratum 2 (`paper_2.tex`, L425, printed Equation `(2.16)` in Remark 2.2)**:
on `Fin 4 × Fin 4` with `A = Q = X = 1` and `ΔA = (1 / 100) • 1`, `ΔQ = 0`, `ΔX = (1 / 100) • 1`,
dividing `‖Qᵀ ΔA‖_F` by `‖A‖_F = 2` instead of `‖A‖_2 = 1` produces a value strictly smaller than
the true relative error `‖ΔX‖_F / ‖X‖_2 = 1 / 50`. -/
theorem erratum_remark216_frob_denom_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X : Matrix (Fin 4) (Fin 4) ℝ := 1
    let ΔA : Matrix (Fin 4) (Fin 4) ℝ := (1 / 100 : ℝ) • 1
    let ΔQ : Matrix (Fin 4) (Fin 4) ℝ := 0
    let ΔX : Matrix (Fin 4) (Fin 4) ℝ := (1 / 100 : ℝ) • 1
    let printedRemark216 : ℝ :=
      (Real.sqrt 2 *
        (⨅ D : CentroPosDiag 4,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        (frobNorm (Qᵀ * ΔA) / frobNorm A +
          kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2))) /
      (Real.sqrt 2 - 1 +
        Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
          2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2))
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX) ∧
      kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1 ∧
      printedRemark216 < frobNorm ΔX / spectralNorm X := by
  intro A Q X ΔA ΔQ ΔX printedRemark216
  have hQX : IsQXFactorization A Q X := isQXFactorization_one' 4
  have hΔAC : IsCentrosymmetric ΔA :=
    ((isXMatrix_def _).mp (isXMatrix_one' 4)).1.smul (1 / 100)
  have h101 : (0 : ℝ) < 101 / 100 := by norm_num
  have hAX' : A + ΔA = (101 / 100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; by_cases hij : i = j
    · simp [A, ΔA, hij]; norm_num
    · simp [A, ΔA, hij]
  have hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX) := by
    rw [show Q + ΔQ = 1 by simp [Q, ΔQ], show X + ΔX = A + ΔA from rfl, hAX']
    exact (isQXFactorization_def _ _ _).mpr
      ⟨isPerplecticCols_one' 4, (isXMatrix_one' 4).smul (101 / 100),
       (hasPosConeDiag_def _).mpr
         ⟨fun i hi ↦ by simp [hi.ne, h101], fun i _ ↦ by simp [h101]⟩,
       by simp⟩
  have hspec1 : spectralNorm (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
    (isPerplecticCols_one' 4).spectralNorm_eq_one (by decide)
  have hA1 : A = 1 := rfl
  have hQ1 : Q = 1 := rfl
  have hX1 : X = 1 := rfl
  have hkap1 : kappa2 A = 1 := by
    rw [hQX.kappa2_eq, hX1, l2CondNumber_def, ← spectralNorm_eq_l2_opNorm,
      ← spectralNorm_eq_l2_opNorm, inv_one, hspec1, mul_one]
  have hfrobΔA : frobNorm ΔA = 1 / 50 := by
    dsimp only [ΔA]
    rw [frobNorm_smul, abs_of_pos (by norm_num), frobNorm_one_fin4]
    norm_num
  have hcond : kappa2 A * (frobNorm ΔA / spectralNorm A) ≤ Real.sqrt (3 / 2) - 1 := by
    rw [hkap1, hA1, hspec1, hfrobΔA]
    have hlt : (51 / 50 : ℝ) ≤ Real.sqrt (3 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hbdd : BddBelow (Set.range fun D : CentroPosDiag 4 ↦
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; exact mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _)⟩
  have hinf_le : (⨅ D : CentroPosDiag 4,
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) ≤ Real.sqrt 2 := by
    refine (ciInf_le hbdd (CentroPosDiag.one 4)).trans_eq ?_
    rw [CentroPosDiag.centroDiagSpread_one_eq_one (by decide), CentroPosDiag.toMatrix_one,
      inv_one, Matrix.one_mul, hX1]
    have hl2 : (1 : Matrix (Fin 4) (Fin 4) ℝ).l2CondNumber = 1 := by
      rw [Matrix.l2CondNumber_def, ← spectralNorm_eq_l2_opNorm, ← spectralNorm_eq_l2_opNorm,
        inv_one, hspec1, mul_one]
    rw [hl2, mul_one]
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h75 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hdisc_ge : (9 / 10 : ℝ) ≤
      Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
        2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2) := by
    rw [hkap1, hA1, hspec1, hfrobΔA]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hden_ge : (13 / 10 : ℝ) ≤
      Real.sqrt 2 - 1 +
        Real.sqrt (1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
          2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2) := by
    linarith
  have hnum_le : Real.sqrt 2 *
      (⨅ D : CentroPosDiag 4,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
      (frobNorm (Qᵀ * ΔA) / frobNorm A +
        kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2)) ≤ 208 / 10000 := by
    have hqt : frobNorm (Qᵀ * ΔA) = 1 / 50 := by
      rw [hQ1, Matrix.transpose_one, Matrix.one_mul, hfrobΔA]
    have hrat : frobNorm (Qᵀ * ΔA) / frobNorm A +
        kappa2 A * (frobNorm ΔA ^ 2 / spectralNorm A ^ 2) = 104 / 10000 := by
      rw [hqt, hA1, frobNorm_one_fin4, hkap1, hspec1, hfrobΔA]
      norm_num
    rw [hrat]
    have hmul : Real.sqrt 2 *
        (⨅ D : CentroPosDiag 4,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hinf_le hsqrt2_pos.le]
    nlinarith
  have hrel : frobNorm ΔX / spectralNorm X = 1 / 50 := by
    rw [show ΔX = ΔA from rfl, hfrobΔA, hX1, hspec1, div_one]
  have hlt_bound : printedRemark216 < frobNorm ΔX / spectralNorm X := by
    dsimp only [printedRemark216]
    rw [hfrobΔA, hA1, hspec1] at hden_ge hnum_le
    rw [hrel, hfrobΔA, hA1, hspec1, div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨hQX, hΔAC, hQX', hcond, hlt_bound⟩

/-- **Source Erratum 3 (`paper_2.tex`, L426, Equation `(2.17)` in Remark 2.2 for `m > n`)**:
on `Fin 4 × Fin 2` (`m > n`), taking `Q = [e_0, e_3]`, `X = 1`, `A = Q * X`, and centrosymmetric
`ΔA` supported in rows `{1, 2}` with entries `1 / 2` (`ΔA 1 0 = 1 / 2`, `ΔA 2 1 = 1 / 2`),
both `‖ΔA A†‖_2 = 1 / 2 < 1` and printed condition `(2.4)` (`‖Qᵀ ΔA X⁻¹‖_F = 0 ≤ √(3/2) - 1`)
hold, while the discriminant under the square root in `(2.17)` is strictly negative
(`-2 * Real.sqrt 2 < 0`). -/
theorem erratum_remark217_discriminant_counterexample :
    let Q : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![(1 : ℝ), 0], ![0, 0], ![0, 0], ![0, 1]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 4) (Fin 2) ℝ := Q * X
    let ΔA : Matrix (Fin 4) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • Matrix.of ![![(0 : ℝ), 0], ![1, 0], ![0, 1], ![0, 0]]
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      spectralNorm (ΔA * A.pinv) < 1 ∧
      frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 ∧
      1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
        2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2 < 0 := by
  intro Q X A ΔA
  have hQC : IsCentrosymmetric Q := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Fin.rev]
  have hQO : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def _ _ _).mpr
      ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩,
       isXMatrix_one' 2, hasPosConeDiag_one' 2, rfl⟩
  have hΔAC : IsCentrosymmetric ΔA := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [ΔA, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.rev] <;> norm_num
  have hX1 : X = 1 := rfl
  have hΔAQ : ΔA * A.pinv =
      Matrix.of fun i j : Fin 4 ↦
        if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 3) then (1 / 2 : ℝ) else 0 := by
    rw [hQX.pinv_eq, hX1, inv_one, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ΔA, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul] <;> norm_num
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    rw [spectralNorm_eq_l2_opNorm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      fun x ↦ ?_).trans_lt (by norm_num)
    have hv : ∀ k : Fin 4,
        ((ΔA * A.pinv) *ᵥ x.ofLp) k =
          if k.1 = 1 then (1 / 2 : ℝ) * x.ofLp 0
          else if k.1 = 2 then (1 / 2 : ℝ) * x.ofLp 3
          else 0 := by
      intro k
      fin_cases k <;> simp [hΔAQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
    change ((ΔA * A.pinv) *ᵥ x.ofLp) 0 ^ 2 +
        ((ΔA * A.pinv) *ᵥ x.ofLp) 1 ^ 2 +
        ((ΔA * A.pinv) *ᵥ x.ofLp) 2 ^ 2 +
        ((ΔA * A.pinv) *ᵥ x.ofLp) 3 ^ 2 ≤ _
    rw [hv 0, hv 1, hv 2, hv 3]
    norm_num
    nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
  have hQtΔA : Qᵀ * ΔA = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, ΔA, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_four, smul_eq_mul] <;> norm_num
  have h24 : frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 := by
    rw [hQtΔA, Matrix.zero_mul, frobNorm_zero]
    exact zero_lt_sqrt_three_halves_sub_one'.le
  have hspec1 : spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (isPerplecticCols_one' 2).spectralNorm_eq_one (by decide)
  have hspecA : spectralNorm A = 1 := by
    rw [hQX.spectralNorm_eq, hX1, hspec1]
  have hkapA : kappa2 A = 1 := by
    rw [hQX.kappa2_eq, hX1, l2CondNumber_def, ← spectralNorm_eq_l2_opNorm,
      ← spectralNorm_eq_l2_opNorm, inv_one, hspec1, mul_one]
  have hfrobΔA : frobNorm ΔA = Real.sqrt 2 / 2 := by
    refine (sq_eq_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
    rw [frobNorm_sq_eq_sum, div_pow, Real.sq_sqrt zero_le_two]
    simp only [ΔA, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hdisc_neg : 1 - 4 * kappa2 A * (frobNorm ΔA / spectralNorm A) -
      2 * kappa2 A ^ 2 * (frobNorm ΔA / spectralNorm A) ^ 2 < 0 := by
    rw [hkapA, hspecA, hfrobΔA]
    nlinarith
  exact ⟨hQX, hΔAC, hpert, h24, hdisc_neg⟩

end SourceErrata

end Papers.arxiv_2502_04698
