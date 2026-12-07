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

public import Papers.arxiv_2501_04229.GadiConvergence
public import Papers.arxiv_2501_04229.PerturbationBounds

/-!
# Backward Error Analysis for the GADI-IR Framework (`arXiv:2501.04229v5`)

Formalizes Section 2.3 of Jifeng Ge and Juan Zhang, *Three-Precision Iterative Refinement with
Parameter Regularization and Prediction for Solving Large Sparse Linear Systems*
(`arXiv:2501.04229v5`, `docsiamart.tex`, lines 807–959): the
residual-space GADI similarity identity, the update norm bound, the mixed-precision backward-error
contraction inequality, and a `2 × 2` counterexample documenting the noncommuting left residual
operator discrepancy.

## Main declarations

* `Papers.arxiv_2501_04229.gadiAlphaB`, `Papers.arxiv_2501_04229.gadiAlphaB_def`,
  `Papers.arxiv_2501_04229.gadiAlphaB_nonneg`, `Papers.arxiv_2501_04229.gadiBetaB`,
  `Papers.arxiv_2501_04229.gadiBetaB_def`, `Papers.arxiv_2501_04229.gadiBetaB_nonneg`,
  `Papers.arxiv_2501_04229.gadiEta`, `Papers.arxiv_2501_04229.gadiEta_def`,
  `Papers.arxiv_2501_04229.gadiEta_nonneg`,
  `Papers.arxiv_2501_04229.gadiEta_rightPerturbFactor_le`: backward-error contraction
  coefficients, combined perturbation factor `η`, and deterministic perturbation upper bound.
* `Papers.arxiv_2501_04229.one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj`: exact
  residual-space GADI identity
  `1 - ((2 - ω) * α) • (A * (gadiS N α)⁻¹ * (gadiH M α)⁻¹) = A * gadiIterMatrix M N α ω * A⁻¹`.
* `Papers.arxiv_2501_04229.l2_opNorm_yk_le_of_dxk_bound`: bound on `‖yk‖` in terms of `‖xk1‖`
  and `‖xk‖` under the step-4 update error inequality.
* `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le_of_bound`,
  `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le`: relative residual bound
  `‖b - A x_{k+1}‖ / (‖A‖ * ‖x_{k+1}‖) ≤ α_B * (‖b - A x_k‖ / (‖A‖ * ‖x_k‖)) + β_B` for one
  mixed-precision GADI-IR iteration.
* `Papers.arxiv_2501_04229.exists_noncommuting_left_residual_op_ne_gadiIterMatrix`: `2 × 2`
  real accretive-splitting witness where `1 - A * S⁻¹ * H⁻¹ = A * T * A⁻¹ ≠ T` and
  `‖T‖ < ‖A * T * A⁻¹‖`.

## Source correspondence

* `docsiamart.tex`, Section 2.3 (`lines 807–959`):
  - Eq. (2.25) (`line 922`): `l2_opNorm_yk_le_of_dxk_bound`.
  - Theorem 2.6 (`lines 825–953`): `gadiAlphaB`, `gadiBetaB`, `gadiEta`,
    `one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj`, `div_norm_residual_gadiIR_le_of_bound`,
    `div_norm_residual_gadiIR_le`.

## Formalization Notes

* **Note 5** (`docsiamart.tex`, Section 2.3, `lines 874–878` and `line 890`):
  - Multiplying the error update on the left by `A` produces the residual-space unperturbed
    operator `I - p A S⁻¹ H⁻¹` (`p = (2 - ω) α`), which equals `A T(α, ω) A⁻¹` rather than
    `T(α, ω) = I - p S⁻¹ H⁻¹ A`. Lines 874–877 identify `I - p A S⁻¹ H⁻¹` with `T(α, ω)` and
    commute `A` past `S⁻¹`, `H⁻¹`, `P_k`, and `Q_k`. Even for accretive splittings `A = M + N` with
    `M` strictly accretive and `N` accretive, `A` need not commute with `S⁻¹ H⁻¹`, so
    `I - p A S⁻¹ H⁻¹ = A T(α, ω) A⁻¹ ≠ T(α, ω)` and `‖T(α, ω)‖ < ‖A T(α, ω) A⁻¹‖` can hold
    (`exists_noncommuting_left_residual_op_ne_gadiIterMatrix`). While the factor reordering in
    lines 875–877 preserves the submultiplicative norm bound `‖A‖ ‖S⁻¹‖ ‖H⁻¹‖` in lines 884–892,
    the leading residual contraction constant `λ` must bound `‖A T(α, ω) A⁻¹‖`.
  - Line 890 omits `‖A‖` in the `p η ‖H⁻¹‖ ‖S⁻¹‖ ‖b - A x̂^(k)‖` term (restored in line 900).
  - The formalization also makes explicit the standing assumptions `A = M + N`, invertibility of
    `A`, `H = α I + M`, and `S = α I + N`, `0 < α`, `ω ≤ 2`, `0 ≤ φ₂, u, u_r, u_f`, `φ₂ u < 1`,
    `x̂^(k) ≠ 0`, `x̂^(k+1) ≠ 0`, `‖x̂^(k)‖ ≤ γ ‖x̂^(k+1)‖`, and the backward-stability bounds on
    `G_k` and `F_k` normalized by `‖H‖` and `‖S‖`.
-/

public section

namespace Papers.arxiv_2501_04229

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Backward-Error Coefficients and Perturbation Factor `η` -/

section ScalarCoeffs

/-- Backward-error contraction factor
`γ * (lam + (2 - ω) * η * hatK + 4 * (2 - ω) * hatK * u_r + 4 * (2 - ω) * hatK * (1 + u_r) * u_f)`.
-/
def gadiAlphaB (γ lam η hatK u_r u_f ω : ℝ) : ℝ :=
  γ * (lam + (2 - ω) * η * hatK + 4 * (2 - ω) * hatK * u_r +
    4 * (2 - ω) * hatK * (1 + u_r) * u_f)

/-- Definitional expansion of `gadiAlphaB`. -/
theorem gadiAlphaB_def (γ lam η hatK u_r u_f ω : ℝ) :
    gadiAlphaB γ lam η hatK u_r u_f ω =
      γ * (lam + (2 - ω) * η * hatK + 4 * (2 - ω) * hatK * u_r +
        4 * (2 - ω) * hatK * (1 + u_r) * u_f) := by
  rfl

/-- Nonnegativity of `gadiAlphaB` under nonnegative parameters and `ω ≤ 2`. -/
theorem gadiAlphaB_nonneg {γ lam η hatK u_r u_f ω : ℝ}
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hhatK : 0 ≤ hatK)
    (hur : 0 ≤ u_r) (huf : 0 ≤ u_f) (hω : ω ≤ 2) :
    0 ≤ gadiAlphaB γ lam η hatK u_r u_f ω := by
  rw [gadiAlphaB_def]
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have h1ur : 0 ≤ 1 + u_r := by linarith
  positivity

/-- Backward-error limiting-accuracy term
`8 * (2 - ω) * γ * hatK * (1 + u_r) * u_f + φ₂ * γ * u +
φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * γ)`. -/
noncomputable def gadiBetaB (γ hatK φ₂ u u_r u_f ω : ℝ) : ℝ :=
  8 * (2 - ω) * γ * hatK * (1 + u_r) * u_f + φ₂ * γ * u +
    φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * γ)

/-- Definitional expansion of `gadiBetaB`. -/
theorem gadiBetaB_def (γ hatK φ₂ u u_r u_f ω : ℝ) :
    gadiBetaB γ hatK φ₂ u u_r u_f ω =
      8 * (2 - ω) * γ * hatK * (1 + u_r) * u_f + φ₂ * γ * u +
        φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * γ) := by
  rfl

/-- Nonnegativity of `gadiBetaB` under nonnegative parameters, `φ₂ * u ≤ 1`, and `ω ≤ 2`. -/
theorem gadiBetaB_nonneg {γ hatK φ₂ u u_r u_f ω : ℝ}
    (hγ : 0 ≤ γ) (hhatK : 0 ≤ hatK) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u)
    (hφ₂u : φ₂ * u ≤ 1) (hur : 0 ≤ u_r) (huf : 0 ≤ u_f) (hω : ω ≤ 2) :
    0 ≤ gadiBetaB γ hatK φ₂ u u_r u_f ω := by
  rw [gadiBetaB_def]
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have h1ur : 0 ≤ 1 + u_r := by linarith
  have hden : 0 ≤ 1 - φ₂ * u := sub_nonneg.mpr hφ₂u
  have hφ₂u_nn : 0 ≤ φ₂ * u := mul_nonneg hφ₂ hu
  positivity

end ScalarCoeffs

section GadiEtaDef

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Combined perturbation norm factor `‖P‖ + ‖Q‖ + ‖P‖ * ‖Q‖` in the `L2Operator` norm. -/
noncomputable def gadiEta (P Q : Matrix ι ι 𝕜) : ℝ := ‖P‖ + ‖Q‖ + ‖P‖ * ‖Q‖

/-- Definitional expansion of `gadiEta`. -/
theorem gadiEta_def (P Q : Matrix ι ι 𝕜) : gadiEta P Q = ‖P‖ + ‖Q‖ + ‖P‖ * ‖Q‖ := by rfl

/-- `gadiEta` is always nonnegative. -/
theorem gadiEta_nonneg (P Q : Matrix ι ι 𝕜) : 0 ≤ gadiEta P Q := by
  rw [gadiEta_def]
  positivity

/-- When the first perturbation factor vanishes, `gadiEta 0 Q = ‖Q‖`. -/
@[simp, grind =]
theorem gadiEta_zero_left (Q : Matrix ι ι 𝕜) : gadiEta (0 : Matrix ι ι 𝕜) Q = ‖Q‖ := by
  simp [gadiEta_def]

/-- When the second perturbation factor vanishes, `gadiEta P 0 = ‖P‖`. -/
@[simp, grind =]
theorem gadiEta_zero_right (P : Matrix ι ι 𝕜) : gadiEta P (0 : Matrix ι ι 𝕜) = ‖P‖ := by
  simp [gadiEta_def]

/-- Deterministic upper bound on `gadiEta` for right perturbation factors `P =
rightPerturbFactor S F` and `Q = rightPerturbFactor H G` in terms of `gadiPerturbBound`. -/
theorem gadiEta_rightPerturbFactor_le {H G S F : Matrix ι ι 𝕜} {φ ψ u_r : ℝ}
    (hH : IsUnit H) (hG : ‖G‖ ≤ φ * u_r * ‖H‖) (hφ : φ * u_r * H.l2CondNumber < 1 / 2)
    (hS : IsUnit S) (hF : ‖F‖ ≤ ψ * u_r * ‖S‖) (hψ : ψ * u_r * S.l2CondNumber < 1 / 2) :
    gadiEta (rightPerturbFactor S F) (rightPerturbFactor H G) ≤
      gadiPerturbBound ψ S.l2CondNumber u_r + gadiPerturbBound φ H.l2CondNumber u_r +
        gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r := by
  obtain ⟨-, -, hQ_le, -, -⟩ := isUnit_add_and_inv_eq_inv_mul_one_add hH hG hφ
  obtain ⟨-, -, hP_le, -, -⟩ := isUnit_add_and_inv_eq_inv_mul_one_add hS hF hψ
  have hQ_eq : (φ * u_r * H.l2CondNumber) / (1 - φ * u_r * H.l2CondNumber) =
      gadiPerturbBound φ H.l2CondNumber u_r := by
    rw [gadiPerturbBound_def]
    ring_nf
  have hP_eq : (ψ * u_r * S.l2CondNumber) / (1 - ψ * u_r * S.l2CondNumber) =
      gadiPerturbBound ψ S.l2CondNumber u_r := by
    rw [gadiPerturbBound_def]
    ring_nf
  rw [hQ_eq] at hQ_le
  rw [hP_eq] at hP_le
  rw [gadiEta_def]
  have hprod : ‖rightPerturbFactor S F‖ * ‖rightPerturbFactor H G‖ ≤
      gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r :=
    mul_le_mul hP_le hQ_le (norm_nonneg _) ((norm_nonneg _).trans hP_le)
  linarith

end GadiEtaDef

/-! ### Residual-Space GADI Identity and Step-4 Update Norm Bound -/

section ResidualIdentity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Residual-space conjugate identity: whenever `A = M + N` and `A`, `gadiH M α`, and `gadiS N α`
are invertible, `1 - ((2 - ω) * α) • (A * (gadiS N α)⁻¹ * (gadiH M α)⁻¹) =
A * gadiIterMatrix M N α ω * A⁻¹`. -/
theorem one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj
    {A M N : Matrix ι ι R} {α ω : R}
    (hsum : A = M + N) (hA : IsUnit A)
    (hH : IsUnit (gadiH M α)) (hS : IsUnit (gadiS N α)) :
    1 - ((2 - ω) * α) • (A * (gadiS N α)⁻¹ * (gadiH M α)⁻¹) =
      A * gadiIterMatrix M N α ω * A⁻¹ := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [← one_sub_smul_inv_gadiS_mul_inv_gadiH_mul_add hH hS, ← hsum, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv A hdetA, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  calc
    A * (gadiS N α)⁻¹ * (gadiH M α)⁻¹
      = A * (gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (A * A⁻¹) := by rw [mul_nonsing_inv A hdetA,
        Matrix.mul_one]
    _ = A * ((gadiS N α)⁻¹ * (gadiH M α)⁻¹ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]

end ResidualIdentity

section UpdateNormBound

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

/-- Bound on `‖yk‖` in terms of `‖xk1‖` and `‖xk‖` when `xk1 = xk + yk + dxk`,
`‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)`, and `φ₂ * u < 1`. -/
theorem l2_opNorm_yk_le_of_dxk_bound {xk1 xk yk dxk : EuclideanSpace 𝕜 ι} {φ₂ u : ℝ}
    (hxk1 : xk1 = xk + yk + dxk) (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖))
    (hφ₂u : φ₂ * u < 1) :
    ‖yk‖ ≤ (1 - φ₂ * u)⁻¹ * (‖xk1‖ + (1 + φ₂ * u) * ‖xk‖) := by
  have hyk_eq : yk = xk1 - xk - dxk := by
    rw [hxk1]
    abel
  have htri : ‖yk‖ ≤ ‖xk1‖ + ‖xk‖ + ‖dxk‖ := by
    calc
      ‖yk‖ = ‖xk1 - xk - dxk‖ := congr_arg norm hyk_eq
      _ ≤ ‖xk1 - xk‖ + ‖dxk‖ := norm_sub_le _ _
      _ ≤ ‖xk1‖ + ‖xk‖ + ‖dxk‖ := add_le_add_left (norm_sub_le _ _) _
  have hlin : (1 - φ₂ * u) * ‖yk‖ ≤ ‖xk1‖ + (1 + φ₂ * u) * ‖xk‖ := by linarith
  have hpos : 0 < 1 - φ₂ * u := sub_pos.mpr hφ₂u
  calc
    ‖yk‖ = (1 - φ₂ * u)⁻¹ * ((1 - φ₂ * u) * ‖yk‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - φ₂ * u)⁻¹ * (‖xk1‖ + (1 + φ₂ * u) * ‖xk‖) :=
      mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hpos.le)

end UpdateNormBound

/-! ### Backward-Error Contraction Bound -/

section BackwardErrorTheorem

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma norm_toEuclideanLin_le (A : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  change ‖(toEuclideanCLM (n := ι) (𝕜 := 𝕜) A) x‖ ≤ ‖A‖ * ‖x‖
  simpa only [l2_opNorm_toEuclideanCLM] using
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜) A).le_opNorm x

private lemma l2_opNorm_le_of_forall {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 ι, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma toEuclideanLin_inv_mul_eq {X : Matrix ι ι 𝕜} (hX : IsUnit X)
    {v w : EuclideanSpace 𝕜 ι} (h : X.toEuclideanLin v = w) : v = X⁻¹.toEuclideanLin w := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  rw [← h, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul X hdet,
    toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_one_sub_smul (c : 𝕜) (X : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ((1 : Matrix ι ι 𝕜) - c • X).toEuclideanLin x = x - c • X.toEuclideanLin x := by
  simp [toEuclideanLin]

private lemma residual_expansion {A M N H S G_k F_k : Matrix ι ι 𝕜}
    {α ω : ℝ} (hsum : A = M + N) (hA : IsUnit A)
    (hHM : H = gadiH M (α : 𝕜)) (hSN : S = gadiS N (α : 𝕜))
    (hH : IsUnit H) (hS : IsUnit S)
    (hHG_unit : IsUnit (H + G_k)) (hSF_unit : IsUnit (S + F_k))
    (hHG_inv : (H + G_k)⁻¹ = H⁻¹ * (1 + rightPerturbFactor H G_k))
    (hSF_inv : (S + F_k)⁻¹ = S⁻¹ * (1 + rightPerturbFactor S F_k))
    {b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hzk : (H + G_k).toEuclideanLin zk = rk)
    (hyk : (S + F_k).toEuclideanLin yk = (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk) :
    let Q := rightPerturbFactor H G_k
    let P := rightPerturbFactor S F_k
    let p : 𝕜 := (((2 - ω) * α : ℝ) : 𝕜)
    let res0 := b - A.toEuclideanLin xk
    b - A.toEuclideanLin xk1 =
      (A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹).toEuclideanLin res0 -
        p • (A * S⁻¹ * P * H⁻¹).toEuclideanLin res0 -
        p • (A * S⁻¹ * H⁻¹ * Q).toEuclideanLin res0 -
        p • (A * S⁻¹ * P * H⁻¹ * Q).toEuclideanLin res0 -
        p • (A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin drk -
        A.toEuclideanLin dxk := by
  dsimp only
  set Q := rightPerturbFactor H G_k
  set P := rightPerturbFactor S F_k
  set p : 𝕜 := (((2 - ω) * α : ℝ) : 𝕜)
  set res0 := b - A.toEuclideanLin xk
  have hzk_eq : zk = (H⁻¹ * (1 + Q)).toEuclideanLin rk := by
    rw [← hHG_inv]
    exact toEuclideanLin_inv_mul_eq hHG_unit hzk
  have hyk_eq : yk = p • (S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin rk := by
    have hyk0 := toEuclideanLin_inv_mul_eq hSF_unit hyk
    rw [hyk0, hSF_inv, hzk_eq, map_smul, toEuclideanLin_mul_apply]
    simp only [Matrix.mul_assoc]
  have hAyk : A.toEuclideanLin yk =
      p • (A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin res0 +
        p • (A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin drk := by
    rw [hyk_eq, map_smul, toEuclideanLin_mul_apply, hrk, map_add, smul_add]
    simp only [Matrix.mul_assoc]
  have hmat_split : A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q) =
      A * S⁻¹ * H⁻¹ + A * S⁻¹ * P * H⁻¹ + A * S⁻¹ * H⁻¹ * Q + A * S⁻¹ * P * H⁻¹ * Q := by
    noncomm_ring
  have hconj : (1 : Matrix ι ι 𝕜) - p • (A * S⁻¹ * H⁻¹) =
      A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹ := by
    have hp_eq : p = (2 - (ω : 𝕜)) * (α : 𝕜) := by
      dsimp only [p]
      push_cast
      ring
    rw [hp_eq, hHM, hSN]
    exact one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj hsum hA (hHM ▸ hH) (hSN ▸ hS)
  have hres_main : res0 - p • (A * S⁻¹ * H⁻¹).toEuclideanLin res0 =
      (A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹).toEuclideanLin res0 := by
    rw [← hconj, toEuclideanLin_one_sub_smul]
  have hres_expand :
      b - A.toEuclideanLin xk1 = res0 - A.toEuclideanLin yk - A.toEuclideanLin dxk := by
    rw [hxk1, map_add, map_add]
    dsimp only [res0]
    abel
  rw [hres_expand, hAyk, hmat_split]
  simp only [map_add, LinearMap.add_apply, smul_add]
  rw [← hres_main]
  dsimp only [res0]
  abel

private lemma norm_residual_le {A M N H S G_k F_k : Matrix ι ι 𝕜}
    {α ω φ₂ u u_r u_f lam η_bound : ℝ}
    (hsum : A = M + N) (hA : IsUnit A) (hα : 0 < α) (hω : ω ≤ 2)
    (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hφ₂u : φ₂ * u < 1) (hu_r : 0 ≤ u_r) (hu_f : 0 ≤ u_f)
    (hHM : H = gadiH M (α : 𝕜)) (hSN : S = gadiS N (α : 𝕜))
    (hH : IsUnit H) (hS : IsUnit S)
    (hHG_unit : IsUnit (H + G_k)) (hSF_unit : IsUnit (S + F_k))
    (hHG_inv : (H + G_k)⁻¹ = H⁻¹ * (1 + rightPerturbFactor H G_k))
    (hSF_inv : (S + F_k)⁻¹ = S⁻¹ * (1 + rightPerturbFactor S F_k))
    (h1Q_le : ‖(1 : Matrix ι ι 𝕜) + rightPerturbFactor H G_k‖ ≤ 2)
    (h1P_le : ‖(1 : Matrix ι ι 𝕜) + rightPerturbFactor S F_k‖ ≤ 2)
    (hlam : ‖A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹‖ ≤ lam)
    (hη : gadiEta (rightPerturbFactor S F_k) (rightPerturbFactor H G_k) ≤ η_bound)
    {b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖))
    (hzk : (H + G_k).toEuclideanLin zk = rk)
    (hyk : (S + F_k).toEuclideanLin yk = (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk)
    (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)) :
    let hatK := gadiHatKappa H S α
    let res0 := b - A.toEuclideanLin xk
    ‖b - A.toEuclideanLin xk1‖ ≤
      (lam + (2 - ω) * η_bound * hatK + 4 * (2 - ω) * hatK * u_r +
          4 * (2 - ω) * hatK * (1 + u_r) * u_f) * ‖res0‖ +
        (8 * (2 - ω) * hatK * (1 + u_r) * u_f + φ₂ * u) * (‖A‖ * ‖xk‖) +
        φ₂ * (1 - φ₂ * u)⁻¹ * u * ‖A‖ * (‖xk1‖ + (1 + φ₂ * u) * ‖xk‖) := by
  dsimp only
  set Q := rightPerturbFactor H G_k
  set P := rightPerturbFactor S F_k
  set hatK := gadiHatKappa H S α
  set res0 := b - A.toEuclideanLin xk
  set L := A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹
  set p : ℝ := (2 - ω) * α
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have hp_nn : 0 ≤ p := mul_nonneg h2ω hα.le
  have hnorm_p : ‖(p : 𝕜)‖ = p := by rw [RCLike.norm_ofReal, abs_of_nonneg hp_nn]
  have hexp := residual_expansion hsum hA hHM hSN hH hS hHG_unit hSF_unit hHG_inv hSF_inv
    hrk hzk hyk hxk1
  have hhatK_le : α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ hatK :=
    mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa_of_splitting hH hS hα.le hsum
      (by rw [hHM, gadiH_def]) (by rw [hSN, gadiS_def])
  have hL_le : ‖L.toEuclideanLin res0‖ ≤ lam * ‖res0‖ :=
    (norm_toEuclideanLin_le L res0).trans
      (mul_le_mul_of_nonneg_right hlam (norm_nonneg res0))
  have hP_le : ‖(p : 𝕜) • (A * S⁻¹ * P * H⁻¹).toEuclideanLin res0‖ ≤
      p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖res0‖ := by
    rw [norm_smul, hnorm_p]
    calc
      p * ‖(A * S⁻¹ * P * H⁻¹).toEuclideanLin res0‖
        ≤ p * (‖A * S⁻¹ * P * H⁻¹‖ * ‖res0‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ res0) hp_nn
      _ ≤ p * ((‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖) * ‖res0‖) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg P)))
            (norm_nonneg H⁻¹))
      _ = p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖res0‖ := by ring
  have hQ_le : ‖(p : 𝕜) • (A * S⁻¹ * H⁻¹ * Q).toEuclideanLin res0‖ ≤
      p * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ := by
    rw [norm_smul, hnorm_p]
    calc
      p * ‖(A * S⁻¹ * H⁻¹ * Q).toEuclideanLin res0‖
        ≤ p * (‖A * S⁻¹ * H⁻¹ * Q‖ * ‖res0‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ res0) hp_nn
      _ ≤ p * ((‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ * ‖Q‖) * ‖res0‖) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg H⁻¹)))
            (norm_nonneg Q))
      _ = p * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ := by ring
  have hPQ_le : ‖(p : 𝕜) • (A * S⁻¹ * P * H⁻¹ * Q).toEuclideanLin res0‖ ≤
      p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ := by
    rw [norm_smul, hnorm_p]
    calc
      p * ‖(A * S⁻¹ * P * H⁻¹ * Q).toEuclideanLin res0‖
        ≤ p * (‖A * S⁻¹ * P * H⁻¹ * Q‖ * ‖res0‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ res0) hp_nn
      _ ≤ p * ((‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖Q‖) * ‖res0‖) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg P)))
              (norm_nonneg H⁻¹)))
            (norm_nonneg Q))
      _ = p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ := by ring
  have hPQ_sum :
      p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖res0‖ +
        p * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ +
        p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ ≤
      (2 - ω) * η_bound * hatK * ‖res0‖ := by
    have hfac :
        p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖res0‖ +
          p * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ +
          p * ‖A‖ * ‖S⁻¹‖ * ‖P‖ * ‖H⁻¹‖ * ‖Q‖ * ‖res0‖ =
          (2 - ω) * gadiEta P Q * (α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖) * ‖res0‖ := by
      rw [gadiEta_def]
      dsimp only [p]
      ring
    rw [hfac]
    have h1 : (2 - ω) * gadiEta P Q * (α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖) ≤
        (2 - ω) * η_bound * hatK := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hη h2ω) hhatK_le ?_ ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg hα.le (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
      · exact mul_nonneg h2ω ((gadiEta_nonneg P Q).trans hη)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg res0)
  have hdrk_coeff_le : ‖(p : 𝕜) • (A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin drk‖ ≤
      4 * (2 - ω) * hatK * ‖drk‖ := by
    rw [norm_smul, hnorm_p]
    have hmat : ‖A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)‖ ≤ 4 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ := by
      have h1 : ‖A * S⁻¹ * (1 + P)‖ ≤ 2 * ‖A‖ * ‖S⁻¹‖ := by
        calc
          ‖A * S⁻¹ * (1 + P)‖ ≤ ‖A * S⁻¹‖ * ‖(1 : Matrix ι ι 𝕜) + P‖ := norm_mul_le _ _
          _ ≤ (‖A‖ * ‖S⁻¹‖) * 2 :=
            mul_le_mul (norm_mul_le _ _) h1P_le (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = 2 * ‖A‖ * ‖S⁻¹‖ := by ring
      have h2 : ‖A * S⁻¹ * (1 + P) * H⁻¹‖ ≤ 2 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ := by
        calc
          ‖A * S⁻¹ * (1 + P) * H⁻¹‖ ≤ ‖A * S⁻¹ * (1 + P)‖ * ‖H⁻¹‖ := norm_mul_le _ _
          _ ≤ (2 * ‖A‖ * ‖S⁻¹‖) * ‖H⁻¹‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = 2 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ := by ring
      calc
        ‖A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)‖
          ≤ ‖A * S⁻¹ * (1 + P) * H⁻¹‖ * ‖(1 : Matrix ι ι 𝕜) + Q‖ := norm_mul_le _ _
        _ ≤ (2 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖) * 2 :=
          mul_le_mul h2 h1Q_le (norm_nonneg _) (by positivity)
        _ = 4 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖ := by ring
    have hscale : p * (4 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖) ≤ 4 * (2 - ω) * hatK := by
      calc
        p * (4 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖) = 4 * (2 - ω) * (α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖) := by
          dsimp only [p]
          ring
        _ ≤ 4 * (2 - ω) * hatK := mul_le_mul_of_nonneg_left hhatK_le (by positivity)
    calc
      p * ‖(A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin drk‖
        ≤ p * (‖A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)‖ * ‖drk‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ drk) hp_nn
      _ ≤ p * ((4 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖) * ‖drk‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmat (norm_nonneg drk)) hp_nn
      _ = (p * (4 * ‖A‖ * ‖S⁻¹‖ * ‖H⁻¹‖)) * ‖drk‖ := by ring
      _ ≤ (4 * (2 - ω) * hatK) * ‖drk‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg drk)
  have hb_le : ‖b‖ ≤ ‖res0‖ + ‖A‖ * ‖xk‖ := by
    have hbeq : b = res0 + A.toEuclideanLin xk := by
      dsimp only [res0]
      abel
    calc
      ‖b‖ = ‖res0 + A.toEuclideanLin xk‖ := congr_arg norm hbeq
      _ ≤ ‖res0‖ + ‖A.toEuclideanLin xk‖ := norm_add_le _ _
      _ ≤ ‖res0‖ + ‖A‖ * ‖xk‖ := add_le_add_right (norm_toEuclideanLin_le A xk) _
  have hdrk_le : ‖drk‖ ≤ (u_r + (1 + u_r) * u_f) * ‖res0‖ +
      2 * (1 + u_r) * u_f * (‖A‖ * ‖xk‖) := by
    have h1ur : 0 ≤ 1 + u_r := by linarith
    have hcoef : 0 ≤ (1 + u_r) * u_f := mul_nonneg h1ur hu_f
    calc
      ‖drk‖ ≤ u_r * ‖res0‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖) := hdrk
      _ ≤ u_r * ‖res0‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + (‖res0‖ + ‖A‖ * ‖xk‖)) := by
          gcongr
      _ = (u_r + (1 + u_r) * u_f) * ‖res0‖ + 2 * (1 + u_r) * u_f * (‖A‖ * ‖xk‖) := by ring
  have hhatK_nn : 0 ≤ hatK := gadiHatKappa_nonneg H S hα.le
  have hdrk_term_le : ‖(p : 𝕜) • (A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin drk‖ ≤
      (4 * (2 - ω) * hatK * u_r + 4 * (2 - ω) * hatK * (1 + u_r) * u_f) * ‖res0‖ +
        8 * (2 - ω) * hatK * (1 + u_r) * u_f * (‖A‖ * ‖xk‖) := by
    refine hdrk_coeff_le.trans ((mul_le_mul_of_nonneg_left hdrk_le (by positivity)).trans_eq ?_)
    ring
  have hyk_le := l2_opNorm_yk_le_of_dxk_bound hxk1 hdxk hφ₂u
  have hdxk_term_le : ‖A.toEuclideanLin dxk‖ ≤
      φ₂ * u * (‖A‖ * ‖xk‖) +
        φ₂ * (1 - φ₂ * u)⁻¹ * u * ‖A‖ * (‖xk1‖ + (1 + φ₂ * u) * ‖xk‖) := by
    have hφ₂u_nn : 0 ≤ φ₂ * u := mul_nonneg hφ₂ hu
    calc
      ‖A.toEuclideanLin dxk‖ ≤ ‖A‖ * ‖dxk‖ := norm_toEuclideanLin_le A dxk
      _ ≤ ‖A‖ * (φ₂ * u * (‖xk‖ + ‖yk‖)) :=
          mul_le_mul_of_nonneg_left hdxk (norm_nonneg A)
      _ ≤ ‖A‖ * (φ₂ * u * (‖xk‖ + (1 - φ₂ * u)⁻¹ * (‖xk1‖ + (1 + φ₂ * u) * ‖xk‖))) := by
          gcongr
      _ = φ₂ * u * (‖A‖ * ‖xk‖) +
          φ₂ * (1 - φ₂ * u)⁻¹ * u * ‖A‖ * (‖xk1‖ + (1 + φ₂ * u) * ‖xk‖) := by ring
  have htri : ‖b - A.toEuclideanLin xk1‖ ≤
      ‖L.toEuclideanLin res0‖ +
        ‖(p : 𝕜) • (A * S⁻¹ * P * H⁻¹).toEuclideanLin res0‖ +
        ‖(p : 𝕜) • (A * S⁻¹ * H⁻¹ * Q).toEuclideanLin res0‖ +
        ‖(p : 𝕜) • (A * S⁻¹ * P * H⁻¹ * Q).toEuclideanLin res0‖ +
        ‖(p : 𝕜) • (A * S⁻¹ * (1 + P) * H⁻¹ * (1 + Q)).toEuclideanLin drk‖ +
        ‖A.toEuclideanLin dxk‖ := by
    rw [hexp]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact norm_sub_le _ _
  linarith [hL_le, hP_le, hQ_le, hPQ_le, hPQ_sum, hdrk_term_le, hdxk_term_le]

/-- **Backward error bound for GADI-IR (parametric `lam`, `η_bound` form)**: given any upper bound
`lam` on `‖A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹‖` and any upper bound `η_bound` on
`gadiEta (rightPerturbFactor (gadiS N (α : 𝕜)) F_k) (rightPerturbFactor (gadiH M (α : 𝕜)) G_k)`,
one mixed-precision GADI-IR step satisfies `‖P‖ < 1`, `‖Q‖ < 1`, and
`‖b - A x_{k+1}‖ / (‖A‖ * ‖x_{k+1}‖) ≤ gadiAlphaB γ lam η_bound hatK u_r u_f ω *
(‖b - A x_k‖ / (‖A‖ * ‖x_k‖)) + gadiBetaB γ hatK φ₂ u u_r u_f ω`. -/
theorem div_norm_residual_gadiIR_le_of_bound
    {A M N : Matrix ι ι 𝕜} (hsum : A = M + N) (hA : IsUnit A)
    {b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    {α ω φ ψ φ₂ u u_r u_f γ lam η_bound : ℝ}
    (hα : 0 < α) (hω : ω ≤ 2) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hφ₂u : φ₂ * u < 1)
    (hu_r : 0 ≤ u_r) (hu_f : 0 ≤ u_f)
    (hH : IsUnit (gadiH M (α : 𝕜))) (hS : IsUnit (gadiS N (α : 𝕜)))
    {G_k F_k : Matrix ι ι 𝕜}
    (hGk_norm : ‖G_k‖ ≤ φ * u_r * ‖gadiH M (α : 𝕜)‖)
    (hGk_cond : φ * u_r * (gadiH M (α : 𝕜)).l2CondNumber < 1 / 2)
    (hFk_norm : ‖F_k‖ ≤ ψ * u_r * ‖gadiS N (α : 𝕜)‖)
    (hFk_cond : ψ * u_r * (gadiS N (α : 𝕜)).l2CondNumber < 1 / 2)
    (hxk_ne : xk ≠ 0) (hxk1_ne : xk1 ≠ 0) (hγ : ‖xk‖ ≤ γ * ‖xk1‖)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖))
    (hzk : (gadiH M (α : 𝕜) + G_k).toEuclideanLin zk = rk)
    (hyk : (gadiS N (α : 𝕜) + F_k).toEuclideanLin yk = (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk)
    (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖))
    (hlam : ‖A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹‖ ≤ lam)
    (hη : gadiEta (rightPerturbFactor (gadiS N (α : 𝕜)) F_k)
      (rightPerturbFactor (gadiH M (α : 𝕜)) G_k) ≤ η_bound) :
    let Q := rightPerturbFactor (gadiH M (α : 𝕜)) G_k
    let P := rightPerturbFactor (gadiS N (α : 𝕜)) F_k
    let hatK := gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α
    ‖P‖ < 1 ∧ ‖Q‖ < 1 ∧
      ‖b - A.toEuclideanLin xk1‖ / (‖A‖ * ‖xk1‖) ≤
        gadiAlphaB γ lam η_bound hatK u_r u_f ω *
            (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) +
          gadiBetaB γ hatK φ₂ u u_r u_f ω := by
  dsimp only
  set H := gadiH M (α : 𝕜)
  set S := gadiS N (α : 𝕜)
  set Q := rightPerturbFactor H G_k
  set P := rightPerturbFactor S F_k
  set hatK := gadiHatKappa H S α
  obtain ⟨hHG_unit, hHG_inv, -, hQ_lt, h1Q_le⟩ :=
    isUnit_add_and_inv_eq_inv_mul_one_add hH hGk_norm hGk_cond
  obtain ⟨hSF_unit, hSF_inv, -, hP_lt, h1P_le⟩ :=
    isUnit_add_and_inv_eq_inv_mul_one_add hS hFk_norm hFk_cond
  refine ⟨hP_lt, hQ_lt, ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact False.elim (hxk_ne (Subsingleton.elim xk 0))
  have hA_pos : 0 < ‖A‖ := l2_opNorm_pos_of_isUnit hA
  have hxk_pos : 0 < ‖xk‖ := norm_pos_iff.mpr hxk_ne
  have hxk1_pos : 0 < ‖xk1‖ := norm_pos_iff.mpr hxk1_ne
  have hAxk_pos : 0 < ‖A‖ * ‖xk‖ := mul_pos hA_pos hxk_pos
  have hAxk1_pos : 0 < ‖A‖ * ‖xk1‖ := mul_pos hA_pos hxk1_pos
  have hratio : ‖xk‖ / ‖xk1‖ ≤ γ := (div_le_iff₀ hxk1_pos).mpr hγ
  have hres_le := norm_residual_le hsum hA hα hω hφ₂ hu hφ₂u hu_r hu_f rfl rfl hH hS
    hHG_unit hSF_unit hHG_inv hSF_inv h1Q_le h1P_le hlam hη hrk hdrk hzk hyk hxk1 hdxk
  have hdiv_le : ‖b - A.toEuclideanLin xk1‖ / (‖A‖ * ‖xk1‖) ≤
      (lam + (2 - ω) * η_bound * hatK + 4 * (2 - ω) * hatK * u_r +
          4 * (2 - ω) * hatK * (1 + u_r) * u_f) *
          (‖xk‖ / ‖xk1‖) * (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) +
        (8 * (2 - ω) * (‖xk‖ / ‖xk1‖) * hatK * (1 + u_r) * u_f +
          φ₂ * (‖xk‖ / ‖xk1‖) * u +
          φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * (‖xk‖ / ‖xk1‖))) := by
    have hdiv0 := div_le_div_of_nonneg_right hres_le hAxk1_pos.le
    refine hdiv0.trans_eq ?_
    dsimp only [hatK]
    field_simp [hA_pos.ne', hxk_pos.ne', hxk1_pos.ne']
    ring
  set C := lam + (2 - ω) * η_bound * hatK + 4 * (2 - ω) * hatK * u_r +
    4 * (2 - ω) * hatK * (1 + u_r) * u_f
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have hhatK_nn : 0 ≤ hatK := gadiHatKappa_nonneg H S hα.le
  have hlam_nn : 0 ≤ lam := (norm_nonneg _).trans hlam
  have hη_nn : 0 ≤ η_bound := (gadiEta_nonneg P Q).trans hη
  have h1ur : 0 ≤ 1 + u_r := by linarith
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hres0_nn : 0 ≤ ‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖) :=
    div_nonneg (norm_nonneg _) hAxk_pos.le
  have halpha_term : C * (‖xk‖ / ‖xk1‖) * (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) ≤
      gadiAlphaB γ lam η_bound hatK u_r u_f ω *
        (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) := by
    rw [gadiAlphaB_def]
    refine mul_le_mul_of_nonneg_right ?_ hres0_nn
    calc
      C * (‖xk‖ / ‖xk1‖) ≤ C * γ := mul_le_mul_of_nonneg_left hratio hC_nn
      _ = γ * C := mul_comm C γ
  have hden_pos : 0 < 1 - φ₂ * u := sub_pos.mpr hφ₂u
  have h1φ₂u : 0 ≤ 1 + φ₂ * u := by linarith [mul_nonneg hφ₂ hu]
  have hbeta1 : 8 * (2 - ω) * (‖xk‖ / ‖xk1‖) * hatK * (1 + u_r) * u_f ≤
      8 * (2 - ω) * γ * hatK * (1 + u_r) * u_f := by
    have hc : 0 ≤ 8 * (2 - ω) * hatK * (1 + u_r) * u_f := by positivity
    calc
      8 * (2 - ω) * (‖xk‖ / ‖xk1‖) * hatK * (1 + u_r) * u_f
        = (‖xk‖ / ‖xk1‖) * (8 * (2 - ω) * hatK * (1 + u_r) * u_f) := by ring
      _ ≤ γ * (8 * (2 - ω) * hatK * (1 + u_r) * u_f) := mul_le_mul_of_nonneg_right hratio hc
      _ = 8 * (2 - ω) * γ * hatK * (1 + u_r) * u_f := by ring
  have hbeta2 : φ₂ * (‖xk‖ / ‖xk1‖) * u ≤ φ₂ * γ * u := by
    have hc : 0 ≤ φ₂ * u := mul_nonneg hφ₂ hu
    calc
      φ₂ * (‖xk‖ / ‖xk1‖) * u = (‖xk‖ / ‖xk1‖) * (φ₂ * u) := by ring
      _ ≤ γ * (φ₂ * u) := mul_le_mul_of_nonneg_right hratio hc
      _ = φ₂ * γ * u := by ring
  have hbeta3 : φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * (‖xk‖ / ‖xk1‖)) ≤
      φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * γ) := by
    have hc : 0 ≤ φ₂ * (1 - φ₂ * u)⁻¹ * u := by positivity
    gcongr
  have hbeta_term :
      8 * (2 - ω) * (‖xk‖ / ‖xk1‖) * hatK * (1 + u_r) * u_f +
        φ₂ * (‖xk‖ / ‖xk1‖) * u +
        φ₂ * (1 - φ₂ * u)⁻¹ * u * (1 + (1 + φ₂ * u) * (‖xk‖ / ‖xk1‖)) ≤
      gadiBetaB γ hatK φ₂ u u_r u_f ω := by
    rw [gadiBetaB_def]
    exact add_le_add (add_le_add hbeta1 hbeta2) hbeta3
  exact hdiv_le.trans (add_le_add halpha_term hbeta_term)

/-- **Backward error bound for GADI-IR**: for a nonsingular splitting `A = M + N` with invertible
factors `H = gadiH M (α : 𝕜)` and `S = gadiS N (α : 𝕜)`, `0 < α`, `ω ≤ 2`, `0 ≤ φ₂, u, u_r, u_f`,
`φ₂ * u < 1`, backward-stable inner solves `(H + G_k) z_k = r_k` and
`(S + F_k) y_k = (2 - ω) α z_k`, and nonzero iterates satisfying `‖x_k‖ ≤ γ ‖x_{k+1}‖`, we have
`‖P‖ < 1`, `‖Q‖ < 1`, and `‖b - A x_{k+1}‖ / (‖A‖ * ‖x_{k+1}‖) ≤
gadiAlphaB γ lam (gadiEta P Q) hatK u_r u_f ω * (‖b - A x_k‖ / (‖A‖ * ‖x_k‖)) +
gadiBetaB γ hatK φ₂ u u_r u_f ω`, where `lam = ‖A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹‖`,
`P = rightPerturbFactor S F_k`, `Q = rightPerturbFactor H G_k`, and `hatK = gadiHatKappa H S α`. -/
theorem div_norm_residual_gadiIR_le
    {A M N : Matrix ι ι 𝕜} (hsum : A = M + N) (hA : IsUnit A)
    {b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    {α ω φ ψ φ₂ u u_r u_f γ : ℝ}
    (hα : 0 < α) (hω : ω ≤ 2) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hφ₂u : φ₂ * u < 1)
    (hu_r : 0 ≤ u_r) (hu_f : 0 ≤ u_f)
    (hH : IsUnit (gadiH M (α : 𝕜))) (hS : IsUnit (gadiS N (α : 𝕜)))
    {G_k F_k : Matrix ι ι 𝕜}
    (hGk_norm : ‖G_k‖ ≤ φ * u_r * ‖gadiH M (α : 𝕜)‖)
    (hGk_cond : φ * u_r * (gadiH M (α : 𝕜)).l2CondNumber < 1 / 2)
    (hFk_norm : ‖F_k‖ ≤ ψ * u_r * ‖gadiS N (α : 𝕜)‖)
    (hFk_cond : ψ * u_r * (gadiS N (α : 𝕜)).l2CondNumber < 1 / 2)
    (hxk_ne : xk ≠ 0) (hxk1_ne : xk1 ≠ 0) (hγ : ‖xk‖ ≤ γ * ‖xk1‖)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖))
    (hzk : (gadiH M (α : 𝕜) + G_k).toEuclideanLin zk = rk)
    (hyk : (gadiS N (α : 𝕜) + F_k).toEuclideanLin yk = (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk)
    (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)) :
    let Q := rightPerturbFactor (gadiH M (α : 𝕜)) G_k
    let P := rightPerturbFactor (gadiS N (α : 𝕜)) F_k
    let lam := ‖A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹‖
    let hatK := gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α
    ‖P‖ < 1 ∧ ‖Q‖ < 1 ∧
      ‖b - A.toEuclideanLin xk1‖ / (‖A‖ * ‖xk1‖) ≤
        gadiAlphaB γ lam (gadiEta P Q) hatK u_r u_f ω *
            (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) +
          gadiBetaB γ hatK φ₂ u u_r u_f ω :=
  div_norm_residual_gadiIR_le_of_bound hsum hA hα hω hφ₂ hu hφ₂u hu_r hu_f hH hS
    hGk_norm hGk_cond hFk_norm hFk_cond hxk_ne hxk1_ne hγ hrk hdrk hzk hyk hxk1 hdxk
    le_rfl le_rfl

end BackwardErrorTheorem

/-! ### Note 5 Counterexample on `Fin 2` -/

section Note5Counterexample

/-- **Noncommuting left residual operator counterexample on `Fin 2`**: taking
`M = diagonal ![1, 2]` (strictly accretive) and `N = Matrix.of ![![0, 1], ![-1, 0]]` (accretive),
`A = M + N`, `α = 1`, and `ω = 1`, the residual-space GADI operator
`1 - ((2 - 1) * 1 : ℝ) • (A * (gadiS N 1)⁻¹ * (gadiH M 1)⁻¹) = A * gadiIterMatrix M N 1 1 * A⁻¹`
is distinct from `gadiIterMatrix M N 1 1` and strictly larger in `L2Operator` norm. -/
theorem exists_noncommuting_left_residual_op_ne_gadiIterMatrix :
    ∃ A M N : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsStrictlyAccretive ∧ N.IsAccretive ∧ A = M + N ∧ IsUnit A ∧
      IsUnit (gadiH M 1) ∧ IsUnit (gadiS N 1) ∧
      1 - ((2 - 1) * 1 : ℝ) • (A * (gadiS N 1)⁻¹ * (gadiH M 1)⁻¹) ≠
        gadiIterMatrix M N 1 1 ∧
      A * gadiIterMatrix M N 1 1 * A⁻¹ ≠ gadiIterMatrix M N 1 1 ∧
      ‖gadiIterMatrix M N 1 1‖ < ‖A * gadiIterMatrix M N 1 1 * A⁻¹‖ ∧
      ‖A * gadiIterMatrix M N 1 1 * A⁻¹‖ ≠ ‖gadiIterMatrix M N 1 1‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := M + N
  have hM : M.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct]
    intro v hv
    have hdot : RCLike.re (star v ⬝ᵥ M *ᵥ v) = v 0 ^ 2 + 2 * v 1 ^ 2 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hdot]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2])
    rcases hne with h0 | h1
    · have hp : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 1)]
    · have hp : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0)]
  have hN : N.IsAccretive := by
    rw [isAccretive_iff_dotProduct]
    intro v
    have hdot : RCLike.re (star v ⬝ᵥ N *ᵥ v) = 0 := by
      simp [N, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hdot]
  have hA : IsUnit A := isUnit_add_of_accretive_splitting (Or.inl ⟨hM, hN⟩)
  have hH : IsUnit (gadiH M 1) := isUnit_gadiH_of_isStrictlyAccretive hM one_pos
  have hS : IsUnit (gadiS N 1) := isUnit_gadiS_of_isAccretive hN one_pos
  have hH_inv : (gadiH M 1)⁻¹ = diagonal ![1 / 2, 1 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_inv : (gadiS N 1)⁻¹ = Matrix.of ![![1 / 2, -1 / 2], ![1 / 2, 1 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hT_eq : gadiIterMatrix M N 1 1 =
      Matrix.of ![![7 / 12, 1 / 12], ![-1 / 12, 5 / 12]] := by
    rw [← one_sub_smul_inv_gadiS_mul_inv_gadiH_mul_add hH hS, hS_inv, hH_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hL_eq : 1 - ((2 - 1) * 1 : ℝ) • (A * (gadiS N 1)⁻¹ * (gadiH M 1)⁻¹) =
      Matrix.of ![![1 / 2, 0], ![-1 / 4, 1 / 2]] := by
    rw [hS_inv, hH_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, N, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hconj : 1 - ((2 - 1) * 1 : ℝ) • (A * (gadiS N 1)⁻¹ * (gadiH M 1)⁻¹) =
      A * gadiIterMatrix M N 1 1 * A⁻¹ :=
    one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj rfl hA hH hS
  have hL_ne_T : 1 - ((2 - 1) * 1 : ℝ) • (A * (gadiS N 1)⁻¹ * (gadiH M 1)⁻¹) ≠
      gadiIterMatrix M N 1 1 := by
    intro heq
    rw [hL_eq, hT_eq] at heq
    have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) heq
    norm_num at h00
  have hconj_ne_T : A * gadiIterMatrix M N 1 1 * A⁻¹ ≠ gadiIterMatrix M N 1 1 :=
    hconj ▸ hL_ne_T
  have hT_norm_sq : ‖gadiIterMatrix M N 1 1‖ ^ 2 ≤ 3 / 8 := by
    set c : ℝ := Real.sqrt (3 / 8)
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
    have hT_le : ‖gadiIterMatrix M N 1 1‖ ≤ c := by
      refine l2_opNorm_le_of_forall hc_nn fun x ↦ ?_
      have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [sq_abs]
      have hTx_sq : ‖(gadiIterMatrix M N 1 1).toEuclideanLin x‖ ^ 2 =
          ((7 * x 0 + x 1) / 12) ^ 2 + ((-x 0 + 5 * x 1) / 12) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, hT_eq, mulVec, dotProduct,
          Fin.sum_univ_two, WithLp.ofLp_toLp, of_apply, cons_val_zero, cons_val_one,
          cons_val_fin_one]
        ring
      have hsq_le : ‖(gadiIterMatrix M N 1 1).toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
        rw [mul_pow, hc_sq, hx_sq, hTx_sq]
        have hdiff : (3 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) -
            (((7 * x 0 + x 1) / 12) ^ 2 + ((-x 0 + 5 * x 1) / 12) ^ 2) =
            ((2 * x 0 - x 1) ^ 2 + 27 * x 1 ^ 2) / 144 := by ring
        linarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1)]
      nlinarith [norm_nonneg ((gadiIterMatrix M N 1 1).toEuclideanLin x),
        mul_nonneg hc_nn (norm_nonneg x)]
    calc
      ‖gadiIterMatrix M N 1 1‖ ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT_le 2
      _ = 3 / 8 := hc_sq
  have hL_norm_sq : 13 / 32 ≤ ‖A * gadiIterMatrix M N 1 1 * A⁻¹‖ ^ 2 := by
    rw [← hconj]
    set L := 1 - ((2 - 1) * 1 : ℝ) • (A * (gadiS N 1)⁻¹ * (gadiH M 1)⁻¹)
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v]
      norm_num
    have hLv_sq : ‖L.toEuclideanLin v‖ ^ 2 = 13 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, hL_eq, mulVec, dotProduct,
        Fin.sum_univ_two, WithLp.ofLp_toLp, of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one, v]
      norm_num
    have hle := norm_toEuclideanLin_le L v
    have hsq : ‖L.toEuclideanLin v‖ ^ 2 ≤ (‖L‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hLv_sq, mul_pow, hv_sq] at hsq
    linarith
  have hnorm_lt : ‖gadiIterMatrix M N 1 1‖ < ‖A * gadiIterMatrix M N 1 1 * A⁻¹‖ := by
    nlinarith [norm_nonneg (gadiIterMatrix M N 1 1),
      norm_nonneg (A * gadiIterMatrix M N 1 1 * A⁻¹)]
  exact ⟨A, M, N, hM, hN, rfl, hA, hH, hS, hL_ne_T, hconj_ne_T, hnorm_lt, hnorm_lt.ne'⟩

end Note5Counterexample

end Papers.arxiv_2501_04229
