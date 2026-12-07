module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Ge, Juan Zhang, "Three-precision
   iterative refinement with parameter regularization and prediction for solving large sparse
   linear systems", arXiv:2501.04229v5, https://arxiv.org/abs/2501.04229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation

/-!
# Matrix Inverse Perturbation Bounds and Regularized Condition Factor (`arXiv:2501.04229v5`)

Formalization of the matrix inverse perturbation bounds and regularized condition factor
$\hat{\kappa}(HS)$ from Sections 2.2–2.3 of Jifeng Ge and Juan Zhang,
*Three-Precision Iterative Refinement with Parameter Regularization and Prediction for Solving
Large Sparse Linear Systems* (`arXiv:2501.04229v5`, `docsiamart.tex`,
lines 516–596 and 807–845).

## Main declarations

- `Papers.arxiv_2501_04229.gadiPerturbBound`,
  `Papers.arxiv_2501_04229.gadiPerturbBound_def`,
  `Papers.arxiv_2501_04229.gadiPerturbBound_nonneg`,
  `Papers.arxiv_2501_04229.gadiPerturbBound_lt_one_of_lt_half`.
- `Papers.arxiv_2501_04229.gadiHatKappa`,
  `Papers.arxiv_2501_04229.gadiHatKappa_def`,
  `Papers.arxiv_2501_04229.gadiHatKappa_nonneg`,
  `Papers.arxiv_2501_04229.l2_opNorm_pos_of_isUnit`,
  `Papers.arxiv_2501_04229.gadiHatKappa_pos_of_pos`,
  `Papers.arxiv_2501_04229.mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa`,
  `Papers.arxiv_2501_04229.mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa_of_splitting`.
- `Papers.arxiv_2501_04229.leftPerturbFactor`,
  `Papers.arxiv_2501_04229.leftPerturbFactor_def`,
  `Papers.arxiv_2501_04229.one_add_leftPerturbFactor`,
  `Papers.arxiv_2501_04229.leftPerturbFactor_zero`,
  `Papers.arxiv_2501_04229.leftPerturbFactor_eq_neg_inv_mul`,
  `Papers.arxiv_2501_04229.leftPerturbFactor_eq_inv_add_mul_sub_one`.
- `Papers.arxiv_2501_04229.rightPerturbFactor`,
  `Papers.arxiv_2501_04229.rightPerturbFactor_def`,
  `Papers.arxiv_2501_04229.one_add_rightPerturbFactor`,
  `Papers.arxiv_2501_04229.rightPerturbFactor_zero`,
  `Papers.arxiv_2501_04229.rightPerturbFactor_eq_neg_inv_mul`,
  `Papers.arxiv_2501_04229.rightPerturbFactor_eq_mul_inv_add_sub_one`.
- `Papers.arxiv_2501_04229.isUnit_add_and_inv_eq_one_add_mul_inv`,
  `Papers.arxiv_2501_04229.exists_inv_add_eq_one_add_mul_inv`,
  `Papers.arxiv_2501_04229.isUnit_add_and_inv_eq_inv_mul_one_add`,
  `Papers.arxiv_2501_04229.exists_inv_add_eq_inv_mul_one_add`.
- `Papers.arxiv_2501_04229.exists_singular_add_of_norm_le_N`,
  `Papers.arxiv_2501_04229.exists_inv_add_J_norm_ge_one_of_mismatch`.

## Source correspondence

- `docsiamart.tex`:
  - Section 2.2, Lemma 2.2 (lines 566–575):
    `leftPerturbFactor`, `isUnit_add_and_inv_eq_one_add_mul_inv`,
    `exists_inv_add_eq_one_add_mul_inv`, `gadiPerturbBound`.
  - Section 2.2–2.3, Theorem 2.3 & Theorem 2.6 (lines 593, 664–673, 842):
    `gadiHatKappa`, `gadiHatKappa_nonneg`, `gadiHatKappa_pos_of_pos`,
    `mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa`,
    `mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa_of_splitting`.
  - Section 2.3, Lemma 2.5 (lines 808–823):
    `rightPerturbFactor`, `isUnit_add_and_inv_eq_inv_mul_one_add`,
    `exists_inv_add_eq_inv_mul_one_add`.

## Formalization Notes

- **Section 2.2 (`docsiamart.tex`, lines 528 and 566–575)**:
  1. Line 528 bounds the step-3 backward error by $\|F_k\| \le \varphi(n) u_r \|N\|$ in terms of
     the splitting matrix $N$ rather than $S = \alpha I + N$, while line 567 assumes
     $\phi(n)\kappa(S)u_r < 1/2$. Because $\|N\|$ can exceed $\|S\|$, the matrix $S + F_k$ can fail
     to be nonsingular under these hypotheses (`exists_singular_add_of_norm_le_N`).
  2. Line 567 and the denominator of line 572 use $\phi(n)$ while the numerator of line 571 uses
     $\varphi(n)$. When $\phi(n) < \varphi(n)$ and $\|F_k\| \le \varphi(n) u_r \|S\|$, the
     condition $\phi(n)\kappa(S)u_r < 1/2$ guarantees neither $\|J_k\| < 1$ nor the bound
     $\|J_k\| \le \frac{\varphi(n)\kappa(S)u_r}{1 - \phi(n)\kappa(S)u_r}$
     (`exists_inv_add_J_norm_ge_one_of_mismatch`).
  Using a single bound constant `c` satisfying $\|F\| \le c \|S\|$ and $c\,\kappa(S) < 1/2$ yields
  the sound conclusions formalized in `isUnit_add_and_inv_eq_one_add_mul_inv` and
  `exists_inv_add_eq_one_add_mul_inv`.
- **Section 2.3 (`docsiamart.tex`, line 809)**:
  Line 809 prints $(H + F_k)$ in place of $(S + F_k)$ (cf. line 813, $(S + F_k)^{-1} =
  S^{-1}(I + P_k)$, and the condition $\mu(n)\kappa(S)u_r < 1/2$); line 819 states $\le 1$ whereas
  line 880 invokes $\|P_k\| < 1$, which holds strictly under $\mu(n)\kappa(S)u_r < 1/2$.
-/

public section

namespace Papers.arxiv_2501_04229

open Matrix

section PerturbScalar

/-- Scalar perturbation amplification factor `(c * κ * u_r) / (1 - c * κ * u_r)`. -/
noncomputable def gadiPerturbBound (c κ u_r : ℝ) : ℝ :=
  (c * κ * u_r) / (1 - c * κ * u_r)

/-- Definitional expansion of `gadiPerturbBound`. -/
theorem gadiPerturbBound_def (c κ u_r : ℝ) :
    gadiPerturbBound c κ u_r = (c * κ * u_r) / (1 - c * κ * u_r) := by rfl

/-- When `0 ≤ c * κ * u_r` and `c * κ * u_r < 1`, `gadiPerturbBound c κ u_r` is nonnegative. -/
theorem gadiPerturbBound_nonneg {c κ u_r : ℝ} (h0 : 0 ≤ c * κ * u_r) (h1 : c * κ * u_r < 1) :
    0 ≤ gadiPerturbBound c κ u_r := by
  rw [gadiPerturbBound_def]
  exact div_nonneg h0 (sub_pos.mpr h1).le

/-- Whenever `c * κ * u_r < 1 / 2`, `gadiPerturbBound c κ u_r < 1`. -/
theorem gadiPerturbBound_lt_one_of_lt_half {c κ u_r : ℝ} (hlt : c * κ * u_r < 1 / 2) :
    gadiPerturbBound c κ u_r < 1 := by
  rw [gadiPerturbBound_def]
  exact (div_lt_one (by linarith)).mpr (by linarith)

end PerturbScalar

section Helpers
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_one_le {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι 𝕜)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

end Helpers

section GadiHatKappa
open scoped Matrix.Norms.L2Operator

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Regularized condition factor
`H.l2CondNumber * S.l2CondNumber * ((α * ‖H‖ + α * ‖S‖ + 2 * α ^ 2) / (‖H‖ * ‖S‖))`. -/
noncomputable def gadiHatKappa (H S : Matrix ι ι 𝕜) (α : ℝ) : ℝ :=
  H.l2CondNumber * S.l2CondNumber * ((α * ‖H‖ + α * ‖S‖ + 2 * α ^ 2) / (‖H‖ * ‖S‖))

/-- Definitional expansion of `gadiHatKappa`. -/
theorem gadiHatKappa_def (H S : Matrix ι ι 𝕜) (α : ℝ) :
    gadiHatKappa H S α =
      H.l2CondNumber * S.l2CondNumber * ((α * ‖H‖ + α * ‖S‖ + 2 * α ^ 2) / (‖H‖ * ‖S‖)) := by
  rfl

/-- For any `0 ≤ α`, `gadiHatKappa H S α` is nonnegative. -/
theorem gadiHatKappa_nonneg (H S : Matrix ι ι 𝕜) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ gadiHatKappa H S α := by
  rw [gadiHatKappa_def]
  refine mul_nonneg (mul_nonneg H.l2CondNumber_nonneg S.l2CondNumber_nonneg)
    (div_nonneg ?_ (mul_nonneg (norm_nonneg H) (norm_nonneg S)))
  have h1 : 0 ≤ α * ‖H‖ := mul_nonneg hα (norm_nonneg H)
  have h2 : 0 ≤ α * ‖S‖ := mul_nonneg hα (norm_nonneg S)
  have h3 : 0 ≤ 2 * α ^ 2 := mul_nonneg (by norm_num) (sq_nonneg α)
  linarith

/-- On a nonempty finite index type, every nonsingular square matrix has positive `L2Operator`
norm. -/
theorem l2_opNorm_pos_of_isUnit [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : IsUnit A) : 0 < ‖A‖ := by
  have h1 : 1 ≤ ‖A‖ * ‖A⁻¹‖ := by simpa only [l2CondNumber_def] using one_le_l2CondNumber hA
  by_contra hle
  rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1
  linarith

/-- On a nonempty index type, if `H` and `S` are nonsingular and `0 < α`, then
`0 < gadiHatKappa H S α`. -/
theorem gadiHatKappa_pos_of_pos [Nonempty ι] {H S : Matrix ι ι 𝕜} {α : ℝ}
    (hH : IsUnit H) (hS : IsUnit S) (hα : 0 < α) : 0 < gadiHatKappa H S α := by
  have hH_pos : 0 < ‖H‖ := l2_opNorm_pos_of_isUnit hH
  have hS_pos : 0 < ‖S‖ := l2_opNorm_pos_of_isUnit hS
  have hκH : 0 < H.l2CondNumber := lt_of_lt_of_le zero_lt_one (one_le_l2CondNumber hH)
  have hκS : 0 < S.l2CondNumber := lt_of_lt_of_le zero_lt_one (one_le_l2CondNumber hS)
  rw [gadiHatKappa_def]
  refine mul_pos (mul_pos hκH hκS) (div_pos ?_ (mul_pos hH_pos hS_pos))
  nlinarith

/-- Regularized condition-factor inequality: if `H` and `S` are nonsingular, `0 ≤ α`, and
`A = H + S - (2 * (α : 𝕜)) • 1`, then `α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ gadiHatKappa H S α`. -/
theorem mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa {H S A : Matrix ι ι 𝕜} {α : ℝ}
    (hH : IsUnit H) (hS : IsUnit S) (hα : 0 ≤ α) (hA : A = H + S - (2 * (α : 𝕜)) • 1) :
    α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ gadiHatKappa H S α := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hHinv0 : H⁻¹ = 0 := Subsingleton.elim _ _
    have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hHinv0, hA0, norm_zero, mul_zero]
    exact gadiHatKappa_nonneg H S hα
  · have hH_pos : 0 < ‖H‖ := l2_opNorm_pos_of_isUnit hH
    have hS_pos : 0 < ‖S‖ := l2_opNorm_pos_of_isUnit hS
    have h2α : ‖(2 * (α : 𝕜)) • (1 : Matrix ι ι 𝕜)‖ ≤ 2 * α := by
      rw [norm_smul, show (2 * (α : 𝕜)) = ((2 * α : ℝ) : 𝕜) by push_cast; rfl,
        RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) l2_opNorm_one_le
    have hAnorm : ‖A‖ ≤ ‖H‖ + ‖S‖ + 2 * α := by
      calc
        ‖A‖ = ‖(H + S) - (2 * (α : 𝕜)) • (1 : Matrix ι ι 𝕜)‖ := by rw [hA]
        _ ≤ ‖H + S‖ + ‖(2 * (α : 𝕜)) • (1 : Matrix ι ι 𝕜)‖ := norm_sub_le _ _
        _ ≤ (‖H‖ + ‖S‖) + 2 * α := add_le_add (norm_add_le H S) h2α
        _ = ‖H‖ + ‖S‖ + 2 * α := by ring
    have hmul : α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ ‖H⁻¹‖ * ‖S⁻¹‖ * (α * ‖H‖ + α * ‖S‖ + 2 * α ^ 2) := by
      have h1 : α * ‖A‖ ≤ α * (‖H‖ + ‖S‖ + 2 * α) := mul_le_mul_of_nonneg_left hAnorm hα
      have h2 : ‖H⁻¹‖ * ‖S⁻¹‖ * (α * ‖A‖) ≤ ‖H⁻¹‖ * ‖S⁻¹‖ * (α * (‖H‖ + ‖S‖ + 2 * α)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg H⁻¹) (norm_nonneg S⁻¹))
      linarith
    have hrhs : gadiHatKappa H S α = ‖H⁻¹‖ * ‖S⁻¹‖ * (α * ‖H‖ + α * ‖S‖ + 2 * α ^ 2) := by
      rw [gadiHatKappa_def, l2CondNumber_def, l2CondNumber_def]
      field_simp [hH_pos.ne', hS_pos.ne']
    exact hrhs ▸ hmul

/-- Splitting variant of `mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa`: if `H` and `S` are
nonsingular, `0 ≤ α`, `A = M + N`, `H = (α : 𝕜) • 1 + M`, and `S = (α : 𝕜) • 1 + N`, then
`α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ gadiHatKappa H S α`. -/
theorem mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa_of_splitting
    {A M N H S : Matrix ι ι 𝕜} {α : ℝ} (hH : IsUnit H) (hS : IsUnit S) (hα : 0 ≤ α)
    (hA : A = M + N) (hHM : H = (α : 𝕜) • 1 + M) (hSN : S = (α : 𝕜) • 1 + N) :
    α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ gadiHatKappa H S α := by
  have hEq : A = H + S - (2 * (α : 𝕜)) • 1 := by
    rw [hA, hHM, hSN, two_mul, add_smul]
    abel
  exact mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa hH hS hα hEq

end GadiHatKappa

section PerturbFactors
open scoped Matrix.Norms.L2Operator

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Left inverse perturbation factor `(1 + S⁻¹ * F)⁻¹ - 1` appearing in
`(S + F)⁻¹ = (1 + leftPerturbFactor S F) * S⁻¹`. -/
noncomputable def leftPerturbFactor (S F : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  (1 + S⁻¹ * F)⁻¹ - 1

/-- Definitional expansion of `leftPerturbFactor`. -/
theorem leftPerturbFactor_def (S F : Matrix ι ι 𝕜) :
    leftPerturbFactor S F = (1 + S⁻¹ * F)⁻¹ - 1 := by rfl

/-- Adding `1` on the left recovers `(1 + S⁻¹ * F)⁻¹` from `leftPerturbFactor`. -/
@[simp, grind =] theorem one_add_leftPerturbFactor (S F : Matrix ι ι 𝕜) :
    (1 : Matrix ι ι 𝕜) + leftPerturbFactor S F = (1 + S⁻¹ * F)⁻¹ := by
  rw [leftPerturbFactor_def, add_sub_cancel]

/-- Zero perturbation gives `leftPerturbFactor S 0 = 0`. -/
@[simp, grind =] theorem leftPerturbFactor_zero (S : Matrix ι ι 𝕜) :
    leftPerturbFactor S 0 = 0 := by
  simp [leftPerturbFactor_def]

/-- Factorization of `leftPerturbFactor S F` when `1 + S⁻¹ * F` is nonsingular. -/
theorem leftPerturbFactor_eq_neg_inv_mul {S F : Matrix ι ι 𝕜} (hK : IsUnit (1 + S⁻¹ * F)) :
    leftPerturbFactor S F = -((1 + S⁻¹ * F)⁻¹ * (S⁻¹ * F)) := by
  have hdet : IsUnit (1 + S⁻¹ * F).det := (1 + S⁻¹ * F).isUnit_iff_isUnit_det.mp hK
  have hmul := nonsing_inv_mul (1 + S⁻¹ * F) hdet
  rw [Matrix.mul_add, Matrix.mul_one] at hmul
  rw [leftPerturbFactor_def]
  refine eq_neg_of_add_eq_zero_left ?_
  calc
    (1 + S⁻¹ * F)⁻¹ - 1 + (1 + S⁻¹ * F)⁻¹ * (S⁻¹ * F) =
        (1 + S⁻¹ * F)⁻¹ + (1 + S⁻¹ * F)⁻¹ * (S⁻¹ * F) - 1 := by abel
    _ = 1 - 1 := by rw [hmul]
    _ = 0 := sub_self 1

/-- When `S` is nonsingular, `leftPerturbFactor S F = (S + F)⁻¹ * S - 1`. -/
theorem leftPerturbFactor_eq_inv_add_mul_sub_one {S F : Matrix ι ι 𝕜} (hS : IsUnit S) :
    leftPerturbFactor S F = (S + F)⁻¹ * S - 1 := by
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hfac : S * (1 + S⁻¹ * F) = S + F := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv S hdetS,
      Matrix.one_mul]
  rw [leftPerturbFactor_def, ← hfac, Matrix.mul_inv_rev, Matrix.mul_assoc,
    nonsing_inv_mul S hdetS, Matrix.mul_one]

/-- Right inverse perturbation factor `(1 + F * S⁻¹)⁻¹ - 1` appearing in
`(S + F)⁻¹ = S⁻¹ * (1 + rightPerturbFactor S F)`. -/
noncomputable def rightPerturbFactor (S F : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  (1 + F * S⁻¹)⁻¹ - 1

/-- Definitional expansion of `rightPerturbFactor`. -/
theorem rightPerturbFactor_def (S F : Matrix ι ι 𝕜) :
    rightPerturbFactor S F = (1 + F * S⁻¹)⁻¹ - 1 := by rfl

/-- Adding `1` on the left recovers `(1 + F * S⁻¹)⁻¹` from `rightPerturbFactor`. -/
@[simp, grind =] theorem one_add_rightPerturbFactor (S F : Matrix ι ι 𝕜) :
    (1 : Matrix ι ι 𝕜) + rightPerturbFactor S F = (1 + F * S⁻¹)⁻¹ := by
  rw [rightPerturbFactor_def, add_sub_cancel]

/-- Zero perturbation gives `rightPerturbFactor S 0 = 0`. -/
@[simp, grind =] theorem rightPerturbFactor_zero (S : Matrix ι ι 𝕜) :
    rightPerturbFactor S 0 = 0 := by
  simp [rightPerturbFactor_def]

/-- Factorization of `rightPerturbFactor S F` when `1 + F * S⁻¹` is nonsingular. -/
theorem rightPerturbFactor_eq_neg_inv_mul {S F : Matrix ι ι 𝕜} (hK : IsUnit (1 + F * S⁻¹)) :
    rightPerturbFactor S F = -((1 + F * S⁻¹)⁻¹ * (F * S⁻¹)) := by
  have hdet : IsUnit (1 + F * S⁻¹).det := (1 + F * S⁻¹).isUnit_iff_isUnit_det.mp hK
  have hmul := nonsing_inv_mul (1 + F * S⁻¹) hdet
  rw [Matrix.mul_add, Matrix.mul_one] at hmul
  rw [rightPerturbFactor_def]
  refine eq_neg_of_add_eq_zero_left ?_
  calc
    (1 + F * S⁻¹)⁻¹ - 1 + (1 + F * S⁻¹)⁻¹ * (F * S⁻¹) =
        (1 + F * S⁻¹)⁻¹ + (1 + F * S⁻¹)⁻¹ * (F * S⁻¹) - 1 := by abel
    _ = 1 - 1 := by rw [hmul]
    _ = 0 := sub_self 1

/-- When `S` is nonsingular, `rightPerturbFactor S F = S * (S + F)⁻¹ - 1`. -/
theorem rightPerturbFactor_eq_mul_inv_add_sub_one {S F : Matrix ι ι 𝕜} (hS : IsUnit S) :
    rightPerturbFactor S F = S * (S + F)⁻¹ - 1 := by
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hfac : (1 + F * S⁻¹) * S = S + F := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul S hdetS, Matrix.mul_one]
  rw [rightPerturbFactor_def, ← hfac, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    mul_nonsing_inv S hdetS, Matrix.one_mul]

private lemma isUnit_one_add_and_norm_inv_sub_one_le {M : Matrix ι ι 𝕜} {b : ℝ}
    (hM : ‖M‖ ≤ b) (hb : b < 1 / 2) :
    IsUnit (1 + M) ∧
      ‖(1 + M)⁻¹ - 1‖ ≤ b / (1 - b) ∧
      ‖(1 + M)⁻¹ - 1‖ < 1 ∧
      ‖(1 + M)⁻¹‖ ≤ 2 := by
  have h1M_lt : ‖(1 : Matrix ι ι 𝕜)⁻¹‖ * ‖M‖ < 1 := by
    rw [inv_one]
    calc
      ‖(1 : Matrix ι ι 𝕜)‖ * ‖M‖ ≤ 1 * ‖M‖ :=
        mul_le_mul_of_nonneg_right l2_opNorm_one_le (norm_nonneg M)
      _ = ‖M‖ := one_mul _
      _ ≤ b := hM
      _ < 1 := hb.trans (by norm_num)
  obtain ⟨hK_unit, hK_norm⟩ := isUnit_add_and_l2_opNorm_inv_le isUnit_one h1M_lt
  have h1_inv_le : ‖(1 : Matrix ι ι 𝕜)⁻¹‖ ≤ 1 := by rw [inv_one]; exact l2_opNorm_one_le
  have hden_pos : 0 < 1 - b := by linarith
  have hden_le : 1 - b ≤ 1 - ‖(1 : Matrix ι ι 𝕜)⁻¹‖ * ‖M‖ := by
    have hprod_le : ‖(1 : Matrix ι ι 𝕜)⁻¹‖ * ‖M‖ ≤ b := by
      calc
        ‖(1 : Matrix ι ι 𝕜)⁻¹‖ * ‖M‖ ≤ 1 * ‖M‖ :=
          mul_le_mul_of_nonneg_right h1_inv_le (norm_nonneg M)
        _ = ‖M‖ := one_mul _
        _ ≤ b := hM
    linarith
  have hK_inv_le : ‖(1 + M)⁻¹‖ ≤ 1 / (1 - b) := by
    refine hK_norm.trans ?_
    exact div_le_div₀ zero_le_one h1_inv_le hden_pos hden_le
  have hdetK : IsUnit (1 + M).det := (1 + M).isUnit_iff_isUnit_det.mp hK_unit
  have hsub : (1 + M)⁻¹ - 1 = -((1 + M)⁻¹ * M) := by
    have hmul := nonsing_inv_mul (1 + M) hdetK
    rw [Matrix.mul_add, Matrix.mul_one] at hmul
    refine eq_neg_of_add_eq_zero_left ?_
    calc
      (1 + M)⁻¹ - 1 + (1 + M)⁻¹ * M = (1 + M)⁻¹ + (1 + M)⁻¹ * M - 1 := by abel
      _ = 1 - 1 := by rw [hmul]
      _ = 0 := sub_self 1
  have hsub_le : ‖(1 + M)⁻¹ - 1‖ ≤ b / (1 - b) := by
    rw [hsub, norm_neg]
    calc
      ‖(1 + M)⁻¹ * M‖ ≤ ‖(1 + M)⁻¹‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ (1 / (1 - b)) * b :=
        mul_le_mul hK_inv_le hM (norm_nonneg M) (div_nonneg zero_le_one hden_pos.le)
      _ = b / (1 - b) := by ring
  have hsub_lt : ‖(1 + M)⁻¹ - 1‖ < 1 :=
    hsub_le.trans_lt ((div_lt_one hden_pos).mpr (by linarith))
  have hK_le_two : ‖(1 + M)⁻¹‖ ≤ 2 := by
    calc
      ‖(1 + M)⁻¹‖ = ‖(1 : Matrix ι ι 𝕜) + ((1 + M)⁻¹ - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix ι ι 𝕜)‖ + ‖(1 + M)⁻¹ - 1‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add l2_opNorm_one_le hsub_lt.le
      _ = 2 := by norm_num
  exact ⟨hK_unit, hsub_le, hsub_lt, hK_le_two⟩

/-- Left inverse perturbation bound: if `S` is nonsingular, `‖F‖ ≤ c * ‖S‖`, and
`c * S.l2CondNumber < 1 / 2`, then `S + F` is nonsingular with
`(S + F)⁻¹ = (1 + leftPerturbFactor S F) * S⁻¹`,
`‖leftPerturbFactor S F‖ ≤ (c * S.l2CondNumber) / (1 - c * S.l2CondNumber) < 1`, and
`‖1 + leftPerturbFactor S F‖ ≤ 2`. -/
theorem isUnit_add_and_inv_eq_one_add_mul_inv {S F : Matrix ι ι 𝕜} {c : ℝ}
    (hS : IsUnit S) (hF : ‖F‖ ≤ c * ‖S‖) (hcS : c * S.l2CondNumber < 1 / 2) :
    IsUnit (S + F) ∧
      (S + F)⁻¹ = (1 + leftPerturbFactor S F) * S⁻¹ ∧
      ‖leftPerturbFactor S F‖ ≤ (c * S.l2CondNumber) / (1 - c * S.l2CondNumber) ∧
      ‖leftPerturbFactor S F‖ < 1 ∧
      ‖(1 : Matrix ι ι 𝕜) + leftPerturbFactor S F‖ ≤ 2 := by
  have hM_le : ‖S⁻¹ * F‖ ≤ c * S.l2CondNumber := by
    calc
      ‖S⁻¹ * F‖ ≤ ‖S⁻¹‖ * ‖F‖ := norm_mul_le S⁻¹ F
      _ ≤ ‖S⁻¹‖ * (c * ‖S‖) := mul_le_mul_of_nonneg_left hF (norm_nonneg S⁻¹)
      _ = c * S.l2CondNumber := by rw [l2CondNumber_def]; ring
  obtain ⟨hK_unit, hsub_le, hsub_lt, hK_le_two⟩ :=
    isUnit_one_add_and_norm_inv_sub_one_le hM_le hcS
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hfac : S * (1 + S⁻¹ * F) = S + F := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv S hdetS,
      Matrix.one_mul]
  have hSF_unit : IsUnit (S + F) := hfac ▸ hS.mul hK_unit
  have hSF_inv : (S + F)⁻¹ = (1 + leftPerturbFactor S F) * S⁻¹ := by
    rw [← hfac, Matrix.mul_inv_rev, one_add_leftPerturbFactor]
  refine ⟨hSF_unit, hSF_inv, ?_, ?_, ?_⟩
  · simpa only [leftPerturbFactor_def] using hsub_le
  · simpa only [leftPerturbFactor_def] using hsub_lt
  · simpa only [one_add_leftPerturbFactor] using hK_le_two

/-- Existential form of `isUnit_add_and_inv_eq_one_add_mul_inv`. -/
theorem exists_inv_add_eq_one_add_mul_inv {S F : Matrix ι ι 𝕜} {c : ℝ}
    (hS : IsUnit S) (hF : ‖F‖ ≤ c * ‖S‖) (hcS : c * S.l2CondNumber < 1 / 2) :
    IsUnit (S + F) ∧
      ∃ J : Matrix ι ι 𝕜, (S + F)⁻¹ = (1 + J) * S⁻¹ ∧
        ‖J‖ ≤ (c * S.l2CondNumber) / (1 - c * S.l2CondNumber) ∧ ‖J‖ < 1 := by
  obtain ⟨hunit, hinv, hle, hlt, -⟩ := isUnit_add_and_inv_eq_one_add_mul_inv hS hF hcS
  exact ⟨hunit, leftPerturbFactor S F, hinv, hle, hlt⟩

/-- Right inverse perturbation bound: if `S` is nonsingular, `‖F‖ ≤ c * ‖S‖`, and
`c * S.l2CondNumber < 1 / 2`, then `S + F` is nonsingular with
`(S + F)⁻¹ = S⁻¹ * (1 + rightPerturbFactor S F)`,
`‖rightPerturbFactor S F‖ ≤ (c * S.l2CondNumber) / (1 - c * S.l2CondNumber) < 1`, and
`‖1 + rightPerturbFactor S F‖ ≤ 2`. -/
theorem isUnit_add_and_inv_eq_inv_mul_one_add {S F : Matrix ι ι 𝕜} {c : ℝ}
    (hS : IsUnit S) (hF : ‖F‖ ≤ c * ‖S‖) (hcS : c * S.l2CondNumber < 1 / 2) :
    IsUnit (S + F) ∧
      (S + F)⁻¹ = S⁻¹ * (1 + rightPerturbFactor S F) ∧
      ‖rightPerturbFactor S F‖ ≤ (c * S.l2CondNumber) / (1 - c * S.l2CondNumber) ∧
      ‖rightPerturbFactor S F‖ < 1 ∧
      ‖(1 : Matrix ι ι 𝕜) + rightPerturbFactor S F‖ ≤ 2 := by
  have hM_le : ‖F * S⁻¹‖ ≤ c * S.l2CondNumber := by
    calc
      ‖F * S⁻¹‖ ≤ ‖F‖ * ‖S⁻¹‖ := norm_mul_le F S⁻¹
      _ ≤ (c * ‖S‖) * ‖S⁻¹‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg S⁻¹)
      _ = c * S.l2CondNumber := by rw [l2CondNumber_def]; ring
  obtain ⟨hK_unit, hsub_le, hsub_lt, hK_le_two⟩ :=
    isUnit_one_add_and_norm_inv_sub_one_le hM_le hcS
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hfac : (1 + F * S⁻¹) * S = S + F := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul S hdetS, Matrix.mul_one]
  have hSF_unit : IsUnit (S + F) := hfac ▸ hK_unit.mul hS
  have hSF_inv : (S + F)⁻¹ = S⁻¹ * (1 + rightPerturbFactor S F) := by
    rw [← hfac, Matrix.mul_inv_rev, one_add_rightPerturbFactor]
  refine ⟨hSF_unit, hSF_inv, ?_, ?_, ?_⟩
  · simpa only [rightPerturbFactor_def] using hsub_le
  · simpa only [rightPerturbFactor_def] using hsub_lt
  · simpa only [one_add_rightPerturbFactor] using hK_le_two

/-- Existential form of `isUnit_add_and_inv_eq_inv_mul_one_add`. -/
theorem exists_inv_add_eq_inv_mul_one_add {S F : Matrix ι ι 𝕜} {c : ℝ}
    (hS : IsUnit S) (hF : ‖F‖ ≤ c * ‖S‖) (hcS : c * S.l2CondNumber < 1 / 2) :
    IsUnit (S + F) ∧
      ∃ P : Matrix ι ι 𝕜, (S + F)⁻¹ = S⁻¹ * (1 + P) ∧
        ‖P‖ ≤ (c * S.l2CondNumber) / (1 - c * S.l2CondNumber) ∧ ‖P‖ < 1 := by
  obtain ⟨hunit, hinv, hle, hlt, -⟩ := isUnit_add_and_inv_eq_inv_mul_one_add hS hF hcS
  exact ⟨hunit, rightPerturbFactor S F, hinv, hle, hlt⟩

end PerturbFactors

section Note2Counterexamples
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_smul_one_fin_two (a : ℝ) :
    ‖a • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |a| := by
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs]

private lemma isUnit_smul_one_fin_two {a : ℝ} (ha : a ≠ 0) :
    IsUnit (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  isUnit_iff_exists_inv.mpr ⟨a⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_mul,
    one_smul]⟩

/-- Counterexample showing that bounding `‖F‖ ≤ φ * u_r * ‖N‖` (against `N` rather than
`S = α • 1 + N`) together with `φ * S.l2CondNumber * u_r < 1 / 2` does not imply
`IsUnit (S + F)`. -/
theorem exists_singular_add_of_norm_le_N :
    ∃ (α : ℝ) (N S F : Matrix (Fin 2) (Fin 2) ℝ) (φ u_r : ℝ),
      0 < α ∧ 0 < φ ∧ 0 < u_r ∧ S = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N ∧
        IsUnit S ∧ ‖F‖ ≤ φ * u_r * ‖N‖ ∧ φ * S.l2CondNumber * u_r < 1 / 2 ∧
        ¬ IsUnit (S + F) := by
  let α : ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := -(9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let F : Matrix (Fin 2) (Fin 2) ℝ := -(1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let φ : ℝ := 1
  let u_r : ℝ := 1 / 4
  have hS_eq : S = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
    dsimp [α, N, S]
    rw [← add_smul]
    norm_num
  have hS_unit : IsUnit S := isUnit_smul_one_fin_two (by norm_num)
  have hN_norm : ‖N‖ = 9 / 10 := by
    dsimp [N]
    rw [l2_opNorm_smul_one_fin_two]
    norm_num
  have hF_norm : ‖F‖ = 1 / 10 := by
    dsimp [F]
    rw [l2_opNorm_smul_one_fin_two]
    norm_num
  have hκS : S.l2CondNumber = 1 := by
    dsimp [S]
    rw [l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have hSF0 : S + F = 0 := by
    dsimp [S, F]
    rw [← add_smul, add_neg_cancel, zero_smul]
  refine ⟨α, N, S, F, φ, u_r, by norm_num, by norm_num, by norm_num, hS_eq, hS_unit, ?_, ?_, ?_⟩
  · rw [hF_norm, hN_norm]; dsimp [φ, u_r]; norm_num
  · rw [hκS]; dsimp [φ, u_r]; norm_num
  · rw [hSF0]; exact not_isUnit_zero

/-- Counterexample showing that if `φ_ctrl < φ_num`, then `φ_ctrl * S.l2CondNumber * u_r < 1 / 2`
and `‖F‖ ≤ φ_num * u_r * ‖S‖` do not ensure `‖J‖ < 1` or
`‖J‖ ≤ (φ_num * S.l2CondNumber * u_r) / (1 - φ_ctrl * S.l2CondNumber * u_r)` for `(S + F)⁻¹ =
(1 + J) * S⁻¹`. -/
theorem exists_inv_add_J_norm_ge_one_of_mismatch :
    ∃ (S F : Matrix (Fin 2) (Fin 2) ℝ) (φ_ctrl φ_num u_r : ℝ),
      0 < φ_ctrl ∧ 0 < φ_num ∧ 0 < u_r ∧ IsUnit S ∧ IsUnit (S + F) ∧
        φ_ctrl * S.l2CondNumber * u_r < 1 / 2 ∧
        ‖F‖ ≤ φ_num * u_r * ‖S‖ ∧
        (S + F)⁻¹ = (1 + leftPerturbFactor S F) * S⁻¹ ∧
        ‖leftPerturbFactor S F‖ = 3 ∧
        (∀ J : Matrix (Fin 2) (Fin 2) ℝ, (S + F)⁻¹ = (1 + J) * S⁻¹ →
          ‖J‖ = 3 ∧ ¬ ‖J‖ < 1 ∧
            ¬ ‖J‖ ≤ (φ_num * S.l2CondNumber * u_r) / (1 - φ_ctrl * S.l2CondNumber * u_r)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let F : Matrix (Fin 2) (Fin 2) ℝ := -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let φ_ctrl : ℝ := 1
  let φ_num : ℝ := 3
  let u_r : ℝ := 1 / 4
  have hSF_eq : S + F = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [S, F]
    rw [show (1 / 4 : ℝ) = 1 + -(3 / 4) by norm_num, add_smul, one_smul]
  have hSF_unit : IsUnit (S + F) := by rw [hSF_eq]; exact isUnit_smul_one_fin_two (by norm_num)
  have hSF_inv : (S + F)⁻¹ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSF_eq, smul_mul_smul_comm]
    norm_num
  have hS_norm : ‖S‖ = 1 := by
    dsimp [S]
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  have hF_norm : ‖F‖ = 3 / 4 := by
    dsimp [F]
    rw [l2_opNorm_smul_one_fin_two]
    norm_num
  have hκS : S.l2CondNumber = 1 := by dsimp [S]; exact l2CondNumber_one
  have hleft_eq : leftPerturbFactor S F = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [leftPerturbFactor_def, show S⁻¹ = 1 by dsimp [S]; exact inv_one, Matrix.one_mul,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) + F = S + F from rfl, hSF_inv,
      show (3 : ℝ) = 4 - 1 by norm_num, sub_smul, one_smul]
  have hleft_norm : ‖leftPerturbFactor S F‖ = 3 := by
    rw [hleft_eq, l2_opNorm_smul_one_fin_two]
    norm_num
  refine ⟨S, F, φ_ctrl, φ_num, u_r, by norm_num, by norm_num, by norm_num, isUnit_one, hSF_unit,
    ?_, ?_, ?_, hleft_norm, ?_⟩
  · rw [hκS]; dsimp [φ_ctrl, u_r]; norm_num
  · rw [hF_norm, hS_norm]; dsimp [φ_num, u_r]; norm_num
  · rw [hSF_inv, show S⁻¹ = 1 by dsimp [S]; exact inv_one, Matrix.mul_one, hleft_eq,
      show (4 : ℝ) = 1 + 3 by norm_num, add_smul, one_smul]
  · intro J hJ
    rw [hSF_inv, show S⁻¹ = 1 by dsimp [S]; exact inv_one, Matrix.mul_one] at hJ
    have hJ_eq : J = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc
        J = (1 + J) - 1 := (add_sub_cancel_left 1 J).symm
        _ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 := by rw [← hJ]
        _ = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [show (3 : ℝ) = 4 - 1 by norm_num, sub_smul, one_smul]
    have hJ_norm : ‖J‖ = 3 := by rw [hJ_eq, l2_opNorm_smul_one_fin_two]; norm_num
    refine ⟨hJ_norm, ?_, ?_⟩
    · rw [hJ_norm]; norm_num
    · rw [hJ_norm, hκS]; dsimp [φ_ctrl, φ_num, u_r]; norm_num

end Note2Counterexamples

end Papers.arxiv_2501_04229
