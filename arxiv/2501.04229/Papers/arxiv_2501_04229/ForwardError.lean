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
# Forward Error Analysis of Mixed-Precision GADI-IR

Formalizes the mixed-precision GADI-IR forward rounding error recurrence, deterministic and
asymptotic `Filter.limsup` error bounds, and the counterexamples resolving two statement
discrepancies in the forward error analysis of Jifeng Ge and Juan Zhang, *Three-Precision Iterative
Refinement with Parameter Regularization and Prediction for Solving Large Sparse Linear Systems*
(`arXiv:2501.04229v5`, `docsiamart.tex`, Section 2.2).

## Main declarations

* `Papers.arxiv_2501_04229.gadiAlphaF`, `Papers.arxiv_2501_04229.gadiAlphaF_def`,
  `Papers.arxiv_2501_04229.gadiAlphaF_nonneg`: scalar forward error contraction factor `α_F`.
* `Papers.arxiv_2501_04229.gadiBetaF`, `Papers.arxiv_2501_04229.gadiBetaF_def`,
  `Papers.arxiv_2501_04229.gadiBetaF_nonneg`: scalar forward error limiting-accuracy factor
  `β_F` (with the corrected coefficient `8` in the cross term).
* `Papers.arxiv_2501_04229.gadiTheta`, `Papers.arxiv_2501_04229.gadiTheta_def`,
  `Papers.arxiv_2501_04229.gadiTheta_nonneg`, `Papers.arxiv_2501_04229.gadiTheta_zero_left`,
  `Papers.arxiv_2501_04229.gadiTheta_zero_right`: perturbation combination factor
  `‖J‖ + ‖L‖ + ‖J‖ * ‖L‖`.
* `Papers.arxiv_2501_04229.norm_sub_gadiIR_le`,
  `Papers.arxiv_2501_04229.norm_sub_gadiIR_le_of_bound`: one-step mixed-precision GADI-IR forward
  error recurrence in Euclidean `ℓ₂` norm.
* `Papers.arxiv_2501_04229.norm_sub_iterate_le_of_rec`,
  `Papers.arxiv_2501_04229.gadiIR_forward_error_limsup`: closed-form finite-step bound and
  `Filter.limsup` / eventual asymptotic error bounds for contractive scalar recurrences and
  multi-step GADI-IR sequences.
* `Papers.arxiv_2501_04229.exists_accretive_gadi_spectralRadius_lt_one_and_one_lt_norm`: `2 × 2`
  strictly accretive GADI splitting with `spectralRadius < 1` and `1 < ‖T‖`.
* `Papers.arxiv_2501_04229.not_norm_sub_le_literal_four_betaF`: `2 × 2` concrete strictly
  accretive step counterexample refuting the literal factor `4` in `β_F`.
* `Papers.arxiv_2501_04229.exists_recurrence_oscillating_not_convergent`: non-convergent
  oscillating sequence satisfying `0 ≤ α_F < 1`, `0 ≤ β_F < 1`, and the scalar error recurrence.
* `Papers.arxiv_2501_04229.exists_gadiBetaF_pos_simplified_zero`: witness showing `0 < gadiBetaF`
  while the simplified `u`-only quotient vanishes.

## Source correspondence

* `docsiamart.tex`, Section 2.1–2.2 (`lines 473–486` and
  `lines 511–804`).

## Formalization Notes

* **Note 3** (`docsiamart.tex`, Section 2.2, `lines 712–718`, proof of Theorem 2.3): the
  proof infers `‖T(α, ω)(x - x_k)‖ ≤ λ ‖x - x_k‖` with `λ < 1` from `ρ(T(α, ω)) < 1`. Even for
  a strictly accretive GADI splitting (`M` and `N` strictly accretive, `α = 1`, `ω = 0`), the
  iteration matrix can satisfy `ρ(T) < 1 < ‖T‖₂`
  (`exists_accretive_gadi_spectralRadius_lt_one_and_one_lt_norm`). In the formalized theorem,
  `norm_sub_gadiIR_le` uses `‖T‖₂` directly without assuming `‖T‖₂ < 1`, and
  `gadiIR_forward_error_limsup` assumes `α_F < 1` explicitly via an upper bound `lam ≥ ‖T‖₂`.
* **Note 4** (`docsiamart.tex`, Section 2.2, Theorem 2.3 and Corollary 2.4, `lines 589`,
  `734`, `744`, `758–796`):
  1. Expanding `4(2 - ω)φ₂(n)κ̂(HS)u(1 + u_r)((1 + u_f)‖x - x_k‖ + 2u_f‖x‖)` yields coefficient
     `8(2 - ω)φ₂(n)κ̂(HS)u(1 + u_r)u_f` on `‖x‖`, whereas `lines 589`, `734`, and `744` print `4`
     (`not_norm_sub_le_literal_four_betaF`). `gadiBetaF` uses the corrected factor `8`.
  2. In Corollary 2.4 (`lines 758–796`), `0 ≤ α_F < 1` and `0 ≤ β_F < 1` in the scalar recurrence
     do not imply that `{x_k}` converges (`exists_recurrence_oscillating_not_convergent`);
     the sound asymptotic conclusion is an upper bound on `Filter.limsup ‖x - x_k‖` and eventual
     membership below `(β_F / (1 - α_F)) ‖x‖ + ε` (`norm_sub_iterate_le_of_rec`,
     `gadiIR_forward_error_limsup`).
  3. Line `760` omits the `u_f` and `φ₂` terms in the simplified ratio
     `(φ_F κ̂(HS) u) / (1 - ψ_F κ̂(HS) u_r)`, which vanishes when `u = 0 < u_f` even though
     `β_F > 0` (`exists_gadiBetaF_pos_simplified_zero`).
-/

public section

namespace Papers.arxiv_2501_04229

open Filter Matrix
open scoped Matrix.Norms.L2Operator ENNReal

/-! ### Forward Error Constants and Basic APIs -/

section ForwardConstants

/-- Scalar forward-error contraction factor `α_F` in the mixed-precision GADI-IR recurrence. -/
noncomputable def gadiAlphaF (lam θ hatK φ₂ u u_r u_f ω : ℝ) : ℝ :=
  lam + (2 - ω) * θ * hatK + φ₂ * u +
    4 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * (1 + u_f) +
    4 * (2 - ω) * hatK * u_r + 4 * (2 - ω) * (1 + u_r) * u_f * hatK

/-- Definitional expansion of `gadiAlphaF`. -/
theorem gadiAlphaF_def (lam θ hatK φ₂ u u_r u_f ω : ℝ) :
    gadiAlphaF lam θ hatK φ₂ u u_r u_f ω =
      lam + (2 - ω) * θ * hatK + φ₂ * u +
        4 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * (1 + u_f) +
        4 * (2 - ω) * hatK * u_r + 4 * (2 - ω) * (1 + u_r) * u_f * hatK := by rfl

/-- Nonnegativity of `gadiAlphaF` under nonnegative parameters and `ω ≤ 2`. -/
theorem gadiAlphaF_nonneg {lam θ hatK φ₂ u u_r u_f ω : ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hhatK : 0 ≤ hatK) (hφ₂ : 0 ≤ φ₂)
    (hu : 0 ≤ u) (hur : 0 ≤ u_r) (huf : 0 ≤ u_f) (hω : ω ≤ 2) :
    0 ≤ gadiAlphaF lam θ hatK φ₂ u u_r u_f ω := by
  rw [gadiAlphaF_def]
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  positivity

/-- Scalar forward-error limiting-accuracy factor `β_F` in the mixed-precision GADI-IR
recurrence. -/
noncomputable def gadiBetaF (hatK φ₂ u u_r u_f ω : ℝ) : ℝ :=
  φ₂ * u + 8 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * u_f +
    8 * (2 - ω) * (1 + u_r) * u_f * hatK

/-- Definitional expansion of `gadiBetaF`. -/
theorem gadiBetaF_def (hatK φ₂ u u_r u_f ω : ℝ) :
    gadiBetaF hatK φ₂ u u_r u_f ω =
      φ₂ * u + 8 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * u_f +
        8 * (2 - ω) * (1 + u_r) * u_f * hatK := by rfl

/-- Nonnegativity of `gadiBetaF` under nonnegative parameters and `ω ≤ 2`. -/
theorem gadiBetaF_nonneg {hatK φ₂ u u_r u_f ω : ℝ}
    (hhatK : 0 ≤ hatK) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (huf : 0 ≤ u_f) (hω : ω ≤ 2) :
    0 ≤ gadiBetaF hatK φ₂ u u_r u_f ω := by
  rw [gadiBetaF_def]
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  positivity

end ForwardConstants

section GadiTheta

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Combined inverse-perturbation norm factor `‖J‖ + ‖L‖ + ‖J‖ * ‖L‖`. -/
noncomputable def gadiTheta (J L : Matrix ι ι 𝕜) : ℝ := ‖J‖ + ‖L‖ + ‖J‖ * ‖L‖

/-- Definitional expansion of `gadiTheta`. -/
theorem gadiTheta_def (J L : Matrix ι ι 𝕜) : gadiTheta J L = ‖J‖ + ‖L‖ + ‖J‖ * ‖L‖ := by rfl

/-- `gadiTheta J L` is always nonnegative. -/
theorem gadiTheta_nonneg (J L : Matrix ι ι 𝕜) : 0 ≤ gadiTheta J L := by
  rw [gadiTheta_def]; positivity

/-- Evaluating `gadiTheta` with left factor `0` gives `‖L‖`. -/
@[simp, grind =]
theorem gadiTheta_zero_left (L : Matrix ι ι 𝕜) : gadiTheta (0 : Matrix ι ι 𝕜) L = ‖L‖ := by
  simp [gadiTheta_def]

/-- Evaluating `gadiTheta` with right factor `0` gives `‖J‖`. -/
@[simp, grind =]
theorem gadiTheta_zero_right (J : Matrix ι ι 𝕜) : gadiTheta J (0 : Matrix ι ι 𝕜) = ‖J‖ := by
  simp [gadiTheta_def]

end GadiTheta

/-! ### One-Step Forward Error Recurrence -/

private lemma norm_sub₅_le {E : Type*} [SeminormedAddCommGroup E] (v₀ v₁ v₂ v₃ v₄ v₅ : E) :
    ‖v₀ - v₁ - v₂ - v₃ - v₄ - v₅‖ ≤ ‖v₀‖ + ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ := by
  have h1 := norm_sub_le (v₀ - v₁ - v₂ - v₃ - v₄) v₅
  have h2 := norm_sub_le (v₀ - v₁ - v₂ - v₃) v₄
  have h3 := norm_sub_le (v₀ - v₁ - v₂) v₃
  have h4 := norm_sub_le (v₀ - v₁) v₂
  have h5 := norm_sub_le v₀ v₁
  linarith

section OneStepForwardError

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma norm_toEuclideanLin_le (A : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h : (toEuclideanCLM (n := ι) (𝕜 := 𝕜) A) v = A.toEuclideanLin v := by
    rw [← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]
  rw [← h, ← l2_opNorm_toEuclideanCLM A]
  exact (toEuclideanCLM (n := ι) (𝕜 := 𝕜) A).le_opNorm v

private lemma toEuclideanLin_add_apply (A B : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by simp [toEuclideanLin]

private lemma toEuclideanLin_sub_apply (A B : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by simp [toEuclideanLin]

private lemma toEuclideanLin_smul_apply (c : 𝕜) (A : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by simp [toEuclideanLin]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace 𝕜 ι) :
    (1 : Matrix ι ι 𝕜).toEuclideanLin v = v := by simp [toEuclideanLin, toLpLin_one]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_inv_mul_cancel {A : Matrix ι ι 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 ι) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
    toEuclideanLin_one_apply]

private lemma toEuclideanLin_mul_inv_cancel {A : Matrix ι ι 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 ι) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    toEuclideanLin_one_apply]

private lemma norm_mul₄_le (A B C D : Matrix ι ι 𝕜) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := by
  calc ‖A * B * C * D‖ ≤ ‖A * B * C‖ * ‖D‖ := norm_mul_le _ _
    _ ≤ (‖A * B‖ * ‖C‖) * ‖D‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖A‖ * ‖B‖ * ‖C‖) * ‖D‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)

private lemma norm_smul_mul₄_toEuclideanLin_le {p : 𝕜} {Q₁ Q₂ Q₃ Q₄ : Matrix ι ι 𝕜}
    (v : EuclideanSpace 𝕜 ι) :
    ‖p • (Q₁ * Q₂ * Q₃ * Q₄).toEuclideanLin v‖ ≤ ‖p‖ * (‖Q₁‖ * ‖Q₂‖ * ‖Q₃‖ * ‖Q₄‖) * ‖v‖ := by
  rw [norm_smul]
  have h1 : ‖(Q₁ * Q₂ * Q₃ * Q₄).toEuclideanLin v‖ ≤ (‖Q₁‖ * ‖Q₂‖ * ‖Q₃‖ * ‖Q₄‖) * ‖v‖ :=
    (norm_toEuclideanLin_le _ v).trans
      (mul_le_mul_of_nonneg_right (norm_mul₄_le Q₁ Q₂ Q₃ Q₄) (norm_nonneg v))
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg p)).trans_eq (by ring)

private lemma norm_smul_mid_toEuclideanLin_le {H S A X Q₁ Q₂ Q₃ : Matrix ι ι 𝕜}
    {p : 𝕜} {α ω hatK : ℝ} (hp_norm : ‖p‖ = (2 - ω) * α)
    (hp_bound : (2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ (2 - ω) * hatK)
    (hperm : ‖Q₁‖ * ‖Q₂‖ * ‖Q₃‖ = ‖X‖ * ‖H⁻¹‖ * ‖S⁻¹‖) (v : EuclideanSpace 𝕜 ι) :
    ‖p • (Q₁ * Q₂ * Q₃ * A).toEuclideanLin v‖ ≤ (2 - ω) * ‖X‖ * hatK * ‖v‖ := by
  refine (norm_smul_mul₄_toEuclideanLin_le v).trans ?_
  rw [hp_norm, hperm]
  have hmul := mul_le_mul_of_nonneg_right hp_bound (mul_nonneg (norm_nonneg X) (norm_nonneg v))
  exact (le_of_eq_of_le (by ring) hmul).trans_eq (by ring)

private lemma gadiIR_err_decomp
    {A M N H S G_k F_k L J : Matrix ι ι 𝕜}
    (hsum : A = M + N) (hA : IsUnit A)
    {x b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    (hx_sol : A.toEuclideanLin x = b)
    {α ω : ℝ} (hH : IsUnit H) (hS : IsUnit S)
    (hHM : H = gadiH M (α : 𝕜)) (hSN : S = gadiS N (α : 𝕜))
    (hHG_unit : IsUnit (H + G_k)) (hHG_inv : (H + G_k)⁻¹ = (1 + L) * H⁻¹)
    (hSF_unit : IsUnit (S + F_k)) (hSF_inv : (S + F_k)⁻¹ = (1 + J) * S⁻¹)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hzk : (H + G_k).toEuclideanLin zk = rk)
    (hyk : (S + F_k).toEuclideanLin yk = (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk) :
    let p : 𝕜 := (((2 - ω) * α : ℝ) : 𝕜)
    yk = p • (((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin rk) ∧
      x - xk1 =
        (gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)).toEuclideanLin (x - xk) - dxk -
          p • (S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk) -
          p • (J * S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk) -
          p • (J * S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk) -
          p • ((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin drk := by
  set p : 𝕜 := (((2 - ω) * α : ℝ) : 𝕜)
  have hzk_eq : zk = ((1 + L) * H⁻¹).toEuclideanLin rk := by
    have hinv := congr_arg (H + G_k)⁻¹.toEuclideanLin hzk
    rwa [toEuclideanLin_inv_mul_cancel hHG_unit, hHG_inv] at hinv
  have hyk_eq : yk = p • (((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin rk) := by
    have hinv := congr_arg (S + F_k)⁻¹.toEuclideanLin hyk
    rw [toEuclideanLin_inv_mul_cancel hSF_unit, map_smul, hSF_inv] at hinv
    rw [hinv, hzk_eq, ← toEuclideanLin_mul_apply]; simp only [Matrix.mul_assoc]
  have hp_cast : p = (2 - (ω : 𝕜)) * (α : 𝕜) := by dsimp [p]; push_cast; ring
  have hT_eq : 1 - p • (S⁻¹ * H⁻¹ * A) = gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) := by
    rw [hp_cast, hsum, hHM, hSN]
    exact one_sub_smul_inv_gadiS_mul_inv_gadiH_mul_add (hHM ▸ hH) (hSN ▸ hS)
  have hT_vec : (gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)).toEuclideanLin (x - xk) =
      (x - xk) - p • (S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk) := by
    rw [← hT_eq, toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply]
  have hrk_A : rk = A.toEuclideanLin (x - xk + A⁻¹.toEuclideanLin drk) := by
    rw [hrk, ← hx_sol, ← map_sub]; nth_rw 1 [← toEuclideanLin_mul_inv_cancel hA drk]
    rw [← map_add]
  have hprod_exp : (1 + J) * S⁻¹ * (1 + L) * H⁻¹ =
      S⁻¹ * H⁻¹ + S⁻¹ * L * H⁻¹ + J * S⁻¹ * H⁻¹ + J * S⁻¹ * L * H⁻¹ := by noncomm_ring
  have hyk_split : yk =
      p • (S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk) +
      p • (S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk) +
      p • (J * S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk) +
      p • (J * S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk) +
      p • ((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin drk := by
    rw [hyk_eq, hrk_A, map_add, map_add, smul_add]
    have hsplit1 :
        ((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin (A.toEuclideanLin (x - xk)) =
          (S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk) +
          (S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk) +
          (J * S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk) +
          (J * S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk) := by
      rw [hprod_exp, toEuclideanLin_add_apply, toEuclideanLin_add_apply, toEuclideanLin_add_apply]
      simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [hsplit1, toEuclideanLin_mul_inv_cancel hA drk, smul_add, smul_add, smul_add]
  refine ⟨hyk_eq, ?_⟩
  rw [hxk1, show x - (xk + yk + dxk) = (x - xk) - yk - dxk by abel, hyk_split, hT_vec]
  abel

private lemma gadiIR_rk_drk_le
    {A : Matrix ι ι 𝕜} {x b xk rk drk : EuclideanSpace 𝕜 ι}
    (hx_sol : A.toEuclideanLin x = b)
    {u_r u_f : ℝ} (hur : 0 ≤ u_r) (huf : 0 ≤ u_f)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ +
      (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖)) :
    ‖drk‖ ≤ (u_r + (1 + u_r) * u_f) * ‖A‖ * ‖x - xk‖ + 2 * (1 + u_r) * u_f * ‖A‖ * ‖x‖ ∧
      ‖rk‖ ≤ (1 + u_r) * (1 + u_f) * ‖A‖ * ‖x - xk‖ + 2 * (1 + u_r) * u_f * ‖A‖ * ‖x‖ := by
  have hres_eq : b - A.toEuclideanLin xk = A.toEuclideanLin (x - xk) := by
    rw [← hx_sol, map_sub]
  have hres_le : ‖b - A.toEuclideanLin xk‖ ≤ ‖A‖ * ‖x - xk‖ := by
    rw [hres_eq]; exact norm_toEuclideanLin_le A (x - xk)
  have hxk_le : ‖xk‖ ≤ ‖x‖ + ‖x - xk‖ := by
    calc
      ‖xk‖ = ‖x - (x - xk)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - xk‖ := norm_sub_le x (x - xk)
  have hb_le : ‖b‖ ≤ ‖A‖ * ‖x‖ := by rw [← hx_sol]; exact norm_toEuclideanLin_le A x
  have hAb_le : ‖A‖ * ‖xk‖ + ‖b‖ ≤ ‖A‖ * ‖x - xk‖ + 2 * ‖A‖ * ‖x‖ := by
    nlinarith [norm_nonneg A, hxk_le, hb_le]
  have h1 : u_r * ‖b - A.toEuclideanLin xk‖ ≤ u_r * (‖A‖ * ‖x - xk‖) :=
    mul_le_mul_of_nonneg_left hres_le hur
  have h2 : (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖) ≤
      (1 + u_r) * u_f * (‖A‖ * ‖x - xk‖ + 2 * ‖A‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left hAb_le (mul_nonneg (by linarith) huf)
  have hdrk_le : ‖drk‖ ≤
      (u_r + (1 + u_r) * u_f) * ‖A‖ * ‖x - xk‖ + 2 * (1 + u_r) * u_f * ‖A‖ * ‖x‖ := by
    linarith [hdrk]
  have hrk_le : ‖rk‖ ≤
      (1 + u_r) * (1 + u_f) * ‖A‖ * ‖x - xk‖ + 2 * (1 + u_r) * u_f * ‖A‖ * ‖x‖ := by
    rw [hrk, hres_eq]
    have htri := norm_add_le (A.toEuclideanLin (x - xk)) drk
    have hA_le := norm_toEuclideanLin_le A (x - xk)
    linarith
  exact ⟨hdrk_le, hrk_le⟩

private lemma gadiIR_scaled_bound
    {H S A : Matrix ι ι 𝕜} {α ω hatK c₁ c₂ e n : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (he : 0 ≤ e) (hn : 0 ≤ n)
    (hp_bound : (2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ (2 - ω) * hatK) :
    4 * ((2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖) * (c₁ * ‖A‖ * e + c₂ * ‖A‖ * n) ≤
      4 * (2 - ω) * hatK * c₁ * e + 4 * (2 - ω) * hatK * c₂ * n := by
  have h1 : 4 * ((2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖) * (c₁ * ‖A‖ * e) ≤
      4 * (2 - ω) * hatK * c₁ * e :=
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hp_bound
      (show 0 ≤ 4 * c₁ * e by positivity))).trans_eq (by ring)
  have h2 : 4 * ((2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖) * (c₂ * ‖A‖ * n) ≤
      4 * (2 - ω) * hatK * c₂ * n :=
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hp_bound
      (show 0 ≤ 4 * c₂ * n by positivity))).trans_eq (by ring)
  linarith

/-- **One-step forward error bound for mixed-precision GADI-IR**: if `A = M + N`, `A`,
`gadiH M (α : 𝕜)`, and `gadiS N (α : 𝕜)` are invertible, `A x = b`, `0 < α`, `ω ≤ 2`, the
step-2 and step-3 backward errors `G_k` and `F_k` satisfy the `< 1 / 2` condition-number
smallness bounds, and `(rk, zk, yk, xk1)` satisfy one mixed-precision GADI-IR step with residual
and update rounding bounds `(drk, dxk)`, then the left perturbation factors `J` and `L` have
norm strictly less than `1` and `‖x - xk1‖ ≤ α_F * ‖x - xk‖ + β_F * ‖x‖`. -/
theorem norm_sub_gadiIR_le
    {A M N G_k F_k : Matrix ι ι 𝕜}
    (hsum : A = M + N) (hA : IsUnit A)
    {x b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    (hx_sol : A.toEuclideanLin x = b)
    {α ω φ ψ φ₂ u u_r u_f : ℝ}
    (hα : 0 < α) (hω : ω ≤ 2) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hur : 0 ≤ u_r) (huf : 0 ≤ u_f)
    (hH : IsUnit (gadiH M (α : 𝕜))) (hS : IsUnit (gadiS N (α : 𝕜)))
    (hG : ‖G_k‖ ≤ φ * u_r * ‖gadiH M (α : 𝕜)‖)
    (hφ_lt : φ * u_r * (gadiH M (α : 𝕜)).l2CondNumber < 1 / 2)
    (hF : ‖F_k‖ ≤ ψ * u_r * ‖gadiS N (α : 𝕜)‖)
    (hψ_lt : ψ * u_r * (gadiS N (α : 𝕜)).l2CondNumber < 1 / 2)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ +
      (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖))
    (hzk : (gadiH M (α : 𝕜) + G_k).toEuclideanLin zk = rk)
    (hyk : (gadiS N (α : 𝕜) + F_k).toEuclideanLin yk =
      (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk)
    (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)) :
    let L := leftPerturbFactor (gadiH M (α : 𝕜)) G_k
    let J := leftPerturbFactor (gadiS N (α : 𝕜)) F_k
    ‖J‖ < 1 ∧ ‖L‖ < 1 ∧
      ‖x - xk1‖ ≤
        gadiAlphaF ‖gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)‖ (gadiTheta J L)
          (gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α) φ₂ u u_r u_f ω *
          ‖x - xk‖ +
        gadiBetaF (gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α) φ₂ u u_r u_f ω *
          ‖x‖ := by
  dsimp only
  set H : Matrix ι ι 𝕜 := gadiH M (α : 𝕜)
  set S : Matrix ι ι 𝕜 := gadiS N (α : 𝕜)
  set L : Matrix ι ι 𝕜 := leftPerturbFactor H G_k
  set J : Matrix ι ι 𝕜 := leftPerturbFactor S F_k
  set T : Matrix ι ι 𝕜 := gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)
  set hatK : ℝ := gadiHatKappa H S α
  set p : 𝕜 := (((2 - ω) * α : ℝ) : 𝕜)
  have hG' : ‖G_k‖ ≤ (φ * u_r) * ‖H‖ := by simpa [mul_assoc] using hG
  have hφ' : (φ * u_r) * H.l2CondNumber < 1 / 2 := by simpa [mul_assoc] using hφ_lt
  have hF' : ‖F_k‖ ≤ (ψ * u_r) * ‖S‖ := by simpa [mul_assoc] using hF
  have hψ' : (ψ * u_r) * S.l2CondNumber < 1 / 2 := by simpa [mul_assoc] using hψ_lt
  obtain ⟨hHG_unit, hHG_inv, -, hL_lt, h1L_le⟩ := isUnit_add_and_inv_eq_one_add_mul_inv hH hG' hφ'
  obtain ⟨hSF_unit, hSF_inv, -, hJ_lt, h1J_le⟩ := isUnit_add_and_inv_eq_one_add_mul_inv hS hF' hψ'
  obtain ⟨hyk_eq, herr_eq⟩ := gadiIR_err_decomp hsum hA hx_sol hH hS rfl rfl
    hHG_unit hHG_inv hSF_unit hSF_inv hrk hzk hyk hxk1
  obtain ⟨hdrk_le, hrk_le⟩ := gadiIR_rk_drk_le hx_sol hur huf hrk hdrk
  have h2ω_nn : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have hp_norm : ‖p‖ = (2 - ω) * α := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg h2ω_nn hα.le)]
  have hhatK_bound : α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ hatK :=
    mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa_of_splitting hH hS hα.le hsum
      (gadiH_def M (α : 𝕜)) (gadiS_def N (α : 𝕜))
  have hp_bound : (2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ ≤ (2 - ω) * hatK := by
    calc
      (2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖ = (2 - ω) * (α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖) := by ring
      _ ≤ (2 - ω) * hatK := mul_le_mul_of_nonneg_left hhatK_bound h2ω_nn
  have h4inv_norm : ‖(1 + J) * S⁻¹ * (1 + L) * H⁻¹‖ ≤ 4 * ‖H⁻¹‖ * ‖S⁻¹‖ := by
    refine (norm_mul₄_le (1 + J) S⁻¹ (1 + L) H⁻¹).trans ?_
    have hJL : ‖1 + J‖ * ‖S⁻¹‖ * ‖1 + L‖ ≤ 2 * ‖S⁻¹‖ * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1J_le (norm_nonneg _)) h1L_le (norm_nonneg _)
        (by positivity)
    exact (mul_le_mul_of_nonneg_right hJL (norm_nonneg _)).trans_eq (by ring)
  have hscaled_lin (v : EuclideanSpace 𝕜 ι) :
      ‖p • ((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin v‖ ≤
        4 * ((2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖) * ‖v‖ := by
    rw [norm_smul, hp_norm]
    have h1 := (norm_toEuclideanLin_le _ v).trans
      (mul_le_mul_of_nonneg_right h4inv_norm (norm_nonneg v))
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg h2ω_nn hα.le)).trans_eq (by ring)
  have hyk_le : ‖yk‖ ≤
      4 * (2 - ω) * hatK * (1 + u_r) * (1 + u_f) * ‖x - xk‖ +
      8 * (2 - ω) * hatK * (1 + u_r) * u_f * ‖x‖ := by
    rw [hyk_eq]
    have h1 := (hscaled_lin rk).trans (mul_le_mul_of_nonneg_left hrk_le (by positivity))
    have h2 := gadiIR_scaled_bound (A := A) (c₁ := (1 + u_r) * (1 + u_f))
      (c₂ := 2 * (1 + u_r) * u_f) (by positivity) (by positivity)
      (norm_nonneg (x - xk)) (norm_nonneg x) hp_bound
    exact (h1.trans h2).trans_eq (by ring)
  have hxk_le : ‖xk‖ ≤ ‖x‖ + ‖x - xk‖ := by
    calc
      ‖xk‖ = ‖x - (x - xk)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - xk‖ := norm_sub_le x (x - xk)
  have hdxk_le : ‖dxk‖ ≤
      (φ₂ * u + 4 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * (1 + u_f)) * ‖x - xk‖ +
      (φ₂ * u + 8 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * u_f) * ‖x‖ := by
    have hsum_le : ‖xk‖ + ‖yk‖ ≤
        (1 + 4 * (2 - ω) * hatK * (1 + u_r) * (1 + u_f)) * ‖x - xk‖ +
        (1 + 8 * (2 - ω) * hatK * (1 + u_r) * u_f) * ‖x‖ := by linarith [hxk_le, hyk_le]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hφ₂ hu)
    linarith [hdxk]
  have hterm_T : ‖T.toEuclideanLin (x - xk)‖ ≤ ‖T‖ * ‖x - xk‖ :=
    norm_toEuclideanLin_le T (x - xk)
  have hterm_L : ‖p • (S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk)‖ ≤
      (2 - ω) * ‖L‖ * hatK * ‖x - xk‖ :=
    norm_smul_mid_toEuclideanLin_le hp_norm hp_bound (by ring) (x - xk)
  have hterm_J : ‖p • (J * S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk)‖ ≤
      (2 - ω) * ‖J‖ * hatK * ‖x - xk‖ :=
    norm_smul_mid_toEuclideanLin_le hp_norm hp_bound (by ring) (x - xk)
  have hterm_JL : ‖p • (J * S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk)‖ ≤
      (2 - ω) * (‖J‖ * ‖L‖) * hatK * ‖x - xk‖ := by
    rw [show J * S⁻¹ * L * H⁻¹ * A = (J * S⁻¹) * L * H⁻¹ * A by simp only [Matrix.mul_assoc]]
    refine (norm_smul_mul₄_toEuclideanLin_le (x - xk)).trans ?_
    rw [hp_norm]
    have hJS : ‖J * S⁻¹‖ * ‖L‖ * ‖H⁻¹‖ * ‖A‖ ≤ (‖J‖ * ‖S⁻¹‖) * ‖L‖ * ‖H⁻¹‖ * ‖A‖ := by
      gcongr; exact norm_mul_le J S⁻¹
    have hmul1 : (2 - ω) * α * (‖J * S⁻¹‖ * ‖L‖ * ‖H⁻¹‖ * ‖A‖) * ‖x - xk‖ ≤
        ((2 - ω) * α * ‖H⁻¹‖ * ‖S⁻¹‖ * ‖A‖) * (‖J‖ * ‖L‖ * ‖x - xk‖) := by
      calc
        (2 - ω) * α * (‖J * S⁻¹‖ * ‖L‖ * ‖H⁻¹‖ * ‖A‖) * ‖x - xk‖
          ≤ (2 - ω) * α * ((‖J‖ * ‖S⁻¹‖) * ‖L‖ * ‖H⁻¹‖ * ‖A‖) * ‖x - xk‖ := by gcongr
        _ = _ := by ring
    exact (hmul1.trans (mul_le_mul_of_nonneg_right hp_bound (by positivity))).trans_eq (by ring)
  have hterm_drk : ‖p • ((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin drk‖ ≤
      (4 * (2 - ω) * hatK * u_r + 4 * (2 - ω) * (1 + u_r) * u_f * hatK) * ‖x - xk‖ +
      8 * (2 - ω) * (1 + u_r) * u_f * hatK * ‖x‖ := by
    have h1 := (hscaled_lin drk).trans (mul_le_mul_of_nonneg_left hdrk_le (by positivity))
    have h2 := gadiIR_scaled_bound (A := A) (c₁ := u_r + (1 + u_r) * u_f)
      (c₂ := 2 * (1 + u_r) * u_f) (by positivity) (by positivity)
      (norm_nonneg (x - xk)) (norm_nonneg x) hp_bound
    exact (h1.trans h2).trans_eq (by ring)
  refine ⟨hJ_lt, hL_lt, ?_⟩
  have htri : ‖x - xk1‖ ≤
      ‖T.toEuclideanLin (x - xk)‖ + ‖dxk‖ +
        ‖p • (S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk)‖ +
        ‖p • (J * S⁻¹ * H⁻¹ * A).toEuclideanLin (x - xk)‖ +
        ‖p • (J * S⁻¹ * L * H⁻¹ * A).toEuclideanLin (x - xk)‖ +
        ‖p • ((1 + J) * S⁻¹ * (1 + L) * H⁻¹).toEuclideanLin drk‖ := by
    rw [herr_eq]; exact norm_sub₅_le _ _ _ _ _ _
  have hcomb := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hterm_T hdxk_le)
    hterm_L) hterm_J) hterm_JL) hterm_drk
  rw [gadiAlphaF_def, gadiBetaF_def, gadiTheta_def]
  exact (htri.trans hcomb).trans_eq (by ring)

/-- **Deterministic one-step forward error bound** using an upper bound `lam ≥ ‖gadiIterMatrix‖`
and the deterministic perturbation bound `θ_bound` obtained from `gadiPerturbBound`. -/
theorem norm_sub_gadiIR_le_of_bound
    {A M N G_k F_k : Matrix ι ι 𝕜}
    (hsum : A = M + N) (hA : IsUnit A)
    {x b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    (hx_sol : A.toEuclideanLin x = b)
    {α ω φ ψ φ₂ u u_r u_f lam : ℝ}
    (hα : 0 < α) (hω : ω ≤ 2) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hur : 0 ≤ u_r) (huf : 0 ≤ u_f)
    (hH : IsUnit (gadiH M (α : 𝕜))) (hS : IsUnit (gadiS N (α : 𝕜)))
    (hlam : ‖gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)‖ ≤ lam)
    (hG : ‖G_k‖ ≤ φ * u_r * ‖gadiH M (α : 𝕜)‖)
    (hφ_lt : φ * u_r * (gadiH M (α : 𝕜)).l2CondNumber < 1 / 2)
    (hF : ‖F_k‖ ≤ ψ * u_r * ‖gadiS N (α : 𝕜)‖)
    (hψ_lt : ψ * u_r * (gadiS N (α : 𝕜)).l2CondNumber < 1 / 2)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ +
      (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖))
    (hzk : (gadiH M (α : 𝕜) + G_k).toEuclideanLin zk = rk)
    (hyk : (gadiS N (α : 𝕜) + F_k).toEuclideanLin yk =
      (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk)
    (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)) :
    let θ_bound :=
      gadiPerturbBound ψ (gadiS N (α : 𝕜)).l2CondNumber u_r +
      gadiPerturbBound φ (gadiH M (α : 𝕜)).l2CondNumber u_r +
      gadiPerturbBound ψ (gadiS N (α : 𝕜)).l2CondNumber u_r *
      gadiPerturbBound φ (gadiH M (α : 𝕜)).l2CondNumber u_r
    ‖x - xk1‖ ≤
      gadiAlphaF lam θ_bound (gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α)
        φ₂ u u_r u_f ω * ‖x - xk‖ +
      gadiBetaF (gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α) φ₂ u u_r u_f ω * ‖x‖ := by
  dsimp only
  set H : Matrix ι ι 𝕜 := gadiH M (α : 𝕜)
  set S : Matrix ι ι 𝕜 := gadiS N (α : 𝕜)
  set L : Matrix ι ι 𝕜 := leftPerturbFactor H G_k
  set J : Matrix ι ι 𝕜 := leftPerturbFactor S F_k
  have hG' : ‖G_k‖ ≤ (φ * u_r) * ‖H‖ := by simpa [mul_assoc] using hG
  have hφ' : (φ * u_r) * H.l2CondNumber < 1 / 2 := by simpa [mul_assoc] using hφ_lt
  have hF' : ‖F_k‖ ≤ (ψ * u_r) * ‖S‖ := by simpa [mul_assoc] using hF
  have hψ' : (ψ * u_r) * S.l2CondNumber < 1 / 2 := by simpa [mul_assoc] using hψ_lt
  have hL_le : ‖L‖ ≤ gadiPerturbBound φ H.l2CondNumber u_r := by
    simpa only [gadiPerturbBound_def, mul_assoc, mul_comm u_r H.l2CondNumber] using
      (isUnit_add_and_inv_eq_one_add_mul_inv hH hG' hφ').2.2.1
  have hJ_le : ‖J‖ ≤ gadiPerturbBound ψ S.l2CondNumber u_r := by
    simpa only [gadiPerturbBound_def, mul_assoc, mul_comm u_r S.l2CondNumber] using
      (isUnit_add_and_inv_eq_one_add_mul_inv hS hF' hψ').2.2.1
  have hθ_le : gadiTheta J L ≤
      gadiPerturbBound ψ S.l2CondNumber u_r + gadiPerturbBound φ H.l2CondNumber u_r +
      gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r := by
    rw [gadiTheta_def]
    have hprod := mul_le_mul hJ_le hL_le (norm_nonneg L) ((norm_nonneg J).trans hJ_le)
    linarith
  have hstep := (norm_sub_gadiIR_le hsum hA hx_sol hα hω hφ₂ hu hur huf hH hS hG hφ_lt
    hF hψ_lt hrk hdrk hzk hyk hxk1 hdxk).2.2
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have hhatK : 0 ≤ gadiHatKappa H S α := gadiHatKappa_nonneg H S hα.le
  have halpha_le : gadiAlphaF ‖gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)‖ (gadiTheta J L)
      (gadiHatKappa H S α) φ₂ u u_r u_f ω ≤
      gadiAlphaF lam
        (gadiPerturbBound ψ S.l2CondNumber u_r + gadiPerturbBound φ H.l2CondNumber u_r +
          gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r)
        (gadiHatKappa H S α) φ₂ u u_r u_f ω := by
    rw [gadiAlphaF_def, gadiAlphaF_def]
    have hmid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_le h2ω) hhatK
    linarith [hlam, hmid]
  have hmul_err := mul_le_mul_of_nonneg_right halpha_le (norm_nonneg (x - xk))
  linarith [hstep, hmul_err]

end OneStepForwardError

/-! ### Asymptotic Forward Error Bounds -/

section AsymptoticForwardError

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

/-- **Closed-form and asymptotic `Filter.limsup` bounds for scalar linear recurrences**:
if `0 ≤ α_F < 1`, `0 ≤ β_F`, and `‖x - x_hat (k + 1)‖ ≤ α_F * ‖x - x_hat k‖ + β_F * ‖x‖` for
all `k`, then the error satisfies the explicit geometric bound at every step, has
`Filter.limsup (fun k ↦ ‖x - x_hat k‖) atTop ≤ (β_F / (1 - α_F)) * ‖x‖`, and lies eventually
strictly below `(β_F / (1 - α_F)) * ‖x‖ + ε` for every `0 < ε`. -/
theorem norm_sub_iterate_le_of_rec
    (x_hat : ℕ → EuclideanSpace 𝕜 ι) (x : EuclideanSpace 𝕜 ι)
    {α_F β_F : ℝ} (hα0 : 0 ≤ α_F) (hα1 : α_F < 1) (hβ0 : 0 ≤ β_F)
    (hrec : ∀ k : ℕ, ‖x - x_hat (k + 1)‖ ≤ α_F * ‖x - x_hat k‖ + β_F * ‖x‖) :
    (∀ k : ℕ, ‖x - x_hat k‖ ≤
      α_F ^ k * ‖x - x_hat 0‖ + ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖) ∧
    Filter.limsup (fun k ↦ ‖x - x_hat k‖) Filter.atTop ≤ (β_F / (1 - α_F)) * ‖x‖ ∧
    ∀ ε > 0, ∀ᶠ k in Filter.atTop, ‖x - x_hat k‖ < (β_F / (1 - α_F)) * ‖x‖ + ε := by
  have h1α_pos : 0 < 1 - α_F := sub_pos.mpr hα1
  have hstep : ∀ k : ℕ, ‖x - x_hat k‖ ≤
      α_F ^ k * ‖x - x_hat 0‖ + ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : α_F * ‖x - x_hat k‖ ≤
          α_F * (α_F ^ k * ‖x - x_hat 0‖ + ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖) :=
        mul_le_mul_of_nonneg_left ih hα0
      have hgeom : α_F * ((1 - α_F ^ k) / (1 - α_F)) + 1 =
          (1 - α_F ^ (k + 1)) / (1 - α_F) := by
        field_simp [h1α_pos.ne']; ring
      have hcombine : α_F * (α_F ^ k * ‖x - x_hat 0‖ +
          ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖) + β_F * ‖x‖ =
          α_F ^ (k + 1) * ‖x - x_hat 0‖ +
            ((1 - α_F ^ (k + 1)) / (1 - α_F)) * β_F * ‖x‖ := by
        calc
          α_F * (α_F ^ k * ‖x - x_hat 0‖ + ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖) +
              β_F * ‖x‖
            = (α_F * α_F ^ k) * ‖x - x_hat 0‖ +
                (α_F * ((1 - α_F ^ k) / (1 - α_F)) + 1) * β_F * ‖x‖ := by ring
          _ = α_F ^ (k + 1) * ‖x - x_hat 0‖ +
                ((1 - α_F ^ (k + 1)) / (1 - α_F)) * β_F * ‖x‖ := by
              rw [← pow_succ', hgeom]
      linarith [hrec k, hmul, hcombine]
  have hstep_ub : ∀ k : ℕ, ‖x - x_hat k‖ ≤
      α_F ^ k * ‖x - x_hat 0‖ + (β_F / (1 - α_F)) * ‖x‖ := fun k ↦ by
    have hpow_nn : 0 ≤ α_F ^ k := pow_nonneg hα0 k
    have hfrac_le : (1 - α_F ^ k) / (1 - α_F) ≤ 1 / (1 - α_F) :=
      div_le_div_of_nonneg_right (by linarith) h1α_pos.le
    have hcoef_le : ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖ ≤
        (1 / (1 - α_F)) * β_F * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac_le hβ0) (norm_nonneg x)
    have hdiv_eq : (1 / (1 - α_F)) * β_F * ‖x‖ = (β_F / (1 - α_F)) * ‖x‖ := by ring
    linarith [hstep k, hcoef_le, hdiv_eq]
  have hpow_lim : Tendsto (fun k : ℕ ↦ α_F ^ k * ‖x - x_hat 0‖) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const
      ‖x - x_hat 0‖
  have hevent : ∀ ε > 0, ∀ᶠ k in atTop,
      ‖x - x_hat k‖ < (β_F / (1 - α_F)) * ‖x‖ + ε := fun ε hε ↦ by
    have hpow_lt : ∀ᶠ k in atTop, α_F ^ k * ‖x - x_hat 0‖ < ε :=
      hpow_lim.eventually (Iio_mem_nhds hε)
    exact hpow_lt.mono fun k hk ↦ (hstep_ub k).trans_lt (by linarith)
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun k ↦ ‖x - x_hat k‖) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ ‖x - x_hat k‖) :=
    isBoundedUnder_of_eventually_le ((hevent 1 zero_lt_one).mono fun _ h ↦ h.le)
  have hlimsup : Filter.limsup (fun k ↦ ‖x - x_hat k‖) atTop ≤ (β_F / (1 - α_F)) * ‖x‖ := by
    rw [limsup_le_iff hcobdd hbdd]
    intro y hy
    simpa [add_sub_cancel] using hevent (y - (β_F / (1 - α_F)) * ‖x‖) (sub_pos.mpr hy)
  exact ⟨hstep, hlimsup, hevent⟩

/-- **Multi-step mixed-precision GADI-IR forward error bound**: chaining the deterministic one-step
bound across all steps `k : ℕ` when `α_F < 1` yields the closed-form geometric error bound at every
step, `Filter.limsup (fun k ↦ ‖x - x_hat k‖) atTop ≤ (β_F / (1 - α_F)) * ‖x‖`, and eventual
bounds strictly below `(β_F / (1 - α_F)) * ‖x‖ + ε` for every `0 < ε`. -/
theorem gadiIR_forward_error_limsup [DecidableEq ι]
    {A M N : Matrix ι ι 𝕜} (hsum : A = M + N) (hA : IsUnit A)
    {x b : EuclideanSpace 𝕜 ι} (hx_sol : A.toEuclideanLin x = b)
    {α ω φ ψ φ₂ u u_r u_f lam : ℝ}
    (hα : 0 < α) (hω : ω ≤ 2) (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) (hφ₂ : 0 ≤ φ₂)
    (hu : 0 ≤ u) (hur : 0 ≤ u_r) (huf : 0 ≤ u_f)
    (hH : IsUnit (gadiH M (α : 𝕜))) (hS : IsUnit (gadiS N (α : 𝕜)))
    (hlam : ‖gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)‖ ≤ lam)
    (hφ_lt : φ * u_r * (gadiH M (α : 𝕜)).l2CondNumber < 1 / 2)
    (hψ_lt : ψ * u_r * (gadiS N (α : 𝕜)).l2CondNumber < 1 / 2)
    (hαF :
      gadiAlphaF lam
        (gadiPerturbBound ψ (gadiS N (α : 𝕜)).l2CondNumber u_r +
          gadiPerturbBound φ (gadiH M (α : 𝕜)).l2CondNumber u_r +
          gadiPerturbBound ψ (gadiS N (α : 𝕜)).l2CondNumber u_r *
          gadiPerturbBound φ (gadiH M (α : 𝕜)).l2CondNumber u_r)
        (gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α) φ₂ u u_r u_f ω < 1)
    (x_hat r_hat z_hat y_hat dx dr : ℕ → EuclideanSpace 𝕜 ι)
    (G F : ℕ → Matrix ι ι 𝕜)
    (hG : ∀ k : ℕ, ‖G k‖ ≤ φ * u_r * ‖gadiH M (α : 𝕜)‖)
    (hF : ∀ k : ℕ, ‖F k‖ ≤ ψ * u_r * ‖gadiS N (α : 𝕜)‖)
    (hr : ∀ k : ℕ, r_hat k = b - A.toEuclideanLin (x_hat k) + dr k)
    (hdr : ∀ k : ℕ, ‖dr k‖ ≤ u_r * ‖b - A.toEuclideanLin (x_hat k)‖ +
      (1 + u_r) * u_f * (‖A‖ * ‖x_hat k‖ + ‖b‖))
    (hz : ∀ k : ℕ, (gadiH M (α : 𝕜) + G k).toEuclideanLin (z_hat k) = r_hat k)
    (hy : ∀ k : ℕ, (gadiS N (α : 𝕜) + F k).toEuclideanLin (y_hat k) =
      (((2 - ω) * α : ℝ) : 𝕜) • z_hat k)
    (hx_succ : ∀ k : ℕ, x_hat (k + 1) = x_hat k + y_hat k + dx k)
    (hdx : ∀ k : ℕ, ‖dx k‖ ≤ φ₂ * u * (‖x_hat k‖ + ‖y_hat k‖)) :
    let θ_bound :=
      gadiPerturbBound ψ (gadiS N (α : 𝕜)).l2CondNumber u_r +
      gadiPerturbBound φ (gadiH M (α : 𝕜)).l2CondNumber u_r +
      gadiPerturbBound ψ (gadiS N (α : 𝕜)).l2CondNumber u_r *
      gadiPerturbBound φ (gadiH M (α : 𝕜)).l2CondNumber u_r
    let hatK := gadiHatKappa (gadiH M (α : 𝕜)) (gadiS N (α : 𝕜)) α
    let α_F := gadiAlphaF lam θ_bound hatK φ₂ u u_r u_f ω
    let β_F := gadiBetaF hatK φ₂ u u_r u_f ω
    (∀ k : ℕ, ‖x - x_hat k‖ ≤
      α_F ^ k * ‖x - x_hat 0‖ + ((1 - α_F ^ k) / (1 - α_F)) * β_F * ‖x‖) ∧
    Filter.limsup (fun k ↦ ‖x - x_hat k‖) Filter.atTop ≤ (β_F / (1 - α_F)) * ‖x‖ ∧
    ∀ ε > 0, ∀ᶠ k in Filter.atTop, ‖x - x_hat k‖ < (β_F / (1 - α_F)) * ‖x‖ + ε := by
  dsimp only
  set H : Matrix ι ι 𝕜 := gadiH M (α : 𝕜)
  set S : Matrix ι ι 𝕜 := gadiS N (α : 𝕜)
  set θ_bound : ℝ :=
    gadiPerturbBound ψ S.l2CondNumber u_r + gadiPerturbBound φ H.l2CondNumber u_r +
    gadiPerturbBound ψ S.l2CondNumber u_r * gadiPerturbBound φ H.l2CondNumber u_r
  set hatK : ℝ := gadiHatKappa H S α
  have hlam_nn : 0 ≤ lam := (norm_nonneg _).trans hlam
  have hbL_nn : 0 ≤ gadiPerturbBound φ H.l2CondNumber u_r :=
    gadiPerturbBound_nonneg (mul_nonneg (mul_nonneg hφ H.l2CondNumber_nonneg) hur)
      (by linarith [hφ_lt])
  have hbJ_nn : 0 ≤ gadiPerturbBound ψ S.l2CondNumber u_r :=
    gadiPerturbBound_nonneg (mul_nonneg (mul_nonneg hψ S.l2CondNumber_nonneg) hur)
      (by linarith [hψ_lt])
  have hθ_nn : 0 ≤ θ_bound := by dsimp [θ_bound]; positivity
  have hhatK_nn : 0 ≤ hatK := gadiHatKappa_nonneg H S hα.le
  have hα0 : 0 ≤ gadiAlphaF lam θ_bound hatK φ₂ u u_r u_f ω :=
    gadiAlphaF_nonneg hlam_nn hθ_nn hhatK_nn hφ₂ hu hur huf hω
  have hβ0 : 0 ≤ gadiBetaF hatK φ₂ u u_r u_f ω :=
    gadiBetaF_nonneg hhatK_nn hφ₂ hu hur huf hω
  have hrec : ∀ k : ℕ, ‖x - x_hat (k + 1)‖ ≤
      gadiAlphaF lam θ_bound hatK φ₂ u u_r u_f ω * ‖x - x_hat k‖ +
      gadiBetaF hatK φ₂ u u_r u_f ω * ‖x‖ := fun k ↦
    norm_sub_gadiIR_le_of_bound hsum hA hx_sol hα hω hφ₂ hu hur huf hH hS hlam
      (hG k) hφ_lt (hF k) hψ_lt (hr k) (hdr k) (hz k) (hy k) (hx_succ k) (hdx k)
  exact norm_sub_iterate_le_of_rec x_hat x hα0 hαF hβ0 hrec

end AsymptoticForwardError

/-! ### Notes 3 & 4 Counterexamples -/

section DiscrepancyCounterexamples

private lemma l2_opNorm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]; simp

private lemma l2_opNorm_smul_one_fin_two (c : ℝ) : ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
  rw [norm_smul, l2_opNorm_one_fin_two, mul_one, Real.norm_eq_abs]

private lemma isUnit_smul_one_fin_two {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]⟩

/-- **Note 3 counterexample (spectral radius `< 1` vs. 2-norm)**: on `Matrix (Fin 2) (Fin 2) ℝ`,
`M = Matrix.of ![![2, 0], ![0, 1 / 2]]` and `N = Matrix.of ![![1, 20], ![0, 101]]` are both
strictly accretive with `α = 1 > 0` and `ω = 0 ∈ [0, 2)`, so the complexified GADI iteration
matrix has spectral radius strictly less than `1`, yet `1 < ‖gadiIterMatrix M N 1 0‖`. -/
theorem exists_accretive_gadi_spectralRadius_lt_one_and_one_lt_norm :
    ∃ M N : Matrix (Fin 2) (Fin 2) ℝ, ∃ α ω : ℝ,
      0 < α ∧ 0 ≤ ω ∧ ω < 2 ∧ M.IsStrictlyAccretive ∧ N.IsStrictlyAccretive ∧
      spectralRadius ℂ ((gadiIterMatrix M N α ω).map (algebraMap ℝ ℂ)) < 1 ∧
      1 < ‖gadiIterMatrix M N α ω‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1 / 2]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 20], ![0, 101]]
  have hM : M.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct]
    intro v hv
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    simp only [M, RCLike.re_to_real, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    rcases hne with h0 | h1
    · have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 1)]
    · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0)]
  have hN : N.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct]
    intro v hv
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    simp only [N, RCLike.re_to_real, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    have hsq_eq : v 0 * (1 * v 0 + 20 * v 1) + v 1 * (0 * v 0 + 101 * v 1) =
        (v 0 + 10 * v 1) ^ 2 + v 1 ^ 2 := by ring
    rw [hsq_eq]
    rcases eq_or_ne (v 1) 0 with h1 | h1
    · have h0 : v 0 ≠ 0 := hne.resolve_right (not_not.mpr h1)
      have hsq : 0 < (v 0 + 10 * v 1) ^ 2 := sq_pos_of_ne_zero (by simp [h1, h0])
      nlinarith [sq_nonneg (v 1)]
    · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + 10 * v 1)]
  have hrho : spectralRadius ℂ ((gadiIterMatrix M N 1 0).map (algebraMap ℝ ℂ)) < 1 :=
    spectralRadius_map_gadiIterMatrix_lt_one (Or.inl ⟨hM, hN.isAccretive⟩) one_pos le_rfl
      zero_lt_two
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 3, 0], ![0, 2 / 3]]
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -5 / 51], ![0, 1 / 102]]
  have hH_inv : ((1 : ℝ) • 1 + M)⁻¹ = Hinv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Hinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_inv : ((1 : ℝ) • 1 + N)⁻¹ = Sinv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hT01 : (gadiIterMatrix M N 1 0) 0 1 = 1010 / 153 := by
    rw [gadiIterMatrix_def, hS_inv, hH_inv]
    simp [M, N, Hinv, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hcoord : (gadiIterMatrix M N 1 0).toEuclideanLin e1 0 = 1010 / 153 := by
    simpa [e1, toLpLin_apply, mulVec_single] using hT01
  have hle_op : ‖(gadiIterMatrix M N 1 0).toEuclideanLin e1 0‖ ≤ ‖gadiIterMatrix M N 1 0‖ := by
    have h1 := PiLp.norm_apply_le ((gadiIterMatrix M N 1 0).toEuclideanLin e1) 0
    have h2 : ‖(gadiIterMatrix M N 1 0).toEuclideanLin e1‖ ≤ ‖gadiIterMatrix M N 1 0‖ := by
      simpa only [he1_norm, mul_one] using norm_toEuclideanLin_le (gadiIterMatrix M N 1 0) e1
    exact h1.trans h2
  have hnorm_gt : 1 < ‖gadiIterMatrix M N 1 0‖ := by
    rw [hcoord, Real.norm_eq_abs] at hle_op
    linarith [abs_nonneg (1010 / 153 : ℝ), le_abs_self (1010 / 153 : ℝ)]
  exact ⟨M, N, 1, 0, one_pos, le_rfl, zero_lt_two, hM, hN, hrho, hnorm_gt⟩

/-- **Note 4 counterexample (literal factor `4` in `β_F`)**: on `EuclideanSpace ℝ (Fin 2)`,
with strictly accretive `M = N = (10 : ℝ) • 1`, `A = M + N`, `α = 1`, `ω = 1`, `φ = 1`, `ψ = 1`,
`φ₂ = 8`, `u = 1 / 4`, `u_r = 9 / 20`, `u_f = 1 / 4`,
`G_k = F_k = -(9 / 20 : ℝ) • (11 : ℝ) • 1`, `x = WithLp.toLp 2 ![1, 0]`, and `xk = x`, all
one-step GADI-IR hypotheses together with `M.IsStrictlyAccretive`, `N.IsStrictlyAccretive`, and
`‖gadiIterMatrix M N α ω‖ = 101 / 121 < 1` hold, yet `‖x - xk1‖ = 46682 / 14641` strictly exceeds
the bound `1906 / 605` using literal factor `4` in the second term of `β_F`. -/
theorem not_norm_sub_le_literal_four_betaF :
    let M : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := M + N
    let α : ℝ := 1
    let ω : ℝ := 1
    let φ : ℝ := 1
    let ψ : ℝ := 1
    let φ₂ : ℝ := 8
    let u : ℝ := 1 / 4
    let u_r : ℝ := 9 / 20
    let u_f : ℝ := 1 / 4
    let G_k : Matrix (Fin 2) (Fin 2) ℝ := -(9 / 20 : ℝ) • (11 : ℝ) • 1
    let F_k : Matrix (Fin 2) (Fin 2) ℝ := -(9 / 20 : ℝ) • (11 : ℝ) • 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x
    let xk : EuclideanSpace ℝ (Fin 2) := x
    let drk : EuclideanSpace ℝ (Fin 2) := -(29 / 2 : ℝ) • x
    let rk : EuclideanSpace ℝ (Fin 2) := b - A.toEuclideanLin xk + drk
    let zk : EuclideanSpace ℝ (Fin 2) := -(290 / 121 : ℝ) • x
    let yk : EuclideanSpace ℝ (Fin 2) := -(5800 / 14641 : ℝ) • x
    let dxk : EuclideanSpace ℝ (Fin 2) := -(40882 / 14641 : ℝ) • x
    let xk1 : EuclideanSpace ℝ (Fin 2) := xk + yk + dxk
    let L := leftPerturbFactor (gadiH M α) G_k
    let J := leftPerturbFactor (gadiS N α) F_k
    let hatK := gadiHatKappa (gadiH M α) (gadiS N α) α
    M.IsStrictlyAccretive ∧ N.IsStrictlyAccretive ∧
      ‖gadiIterMatrix M N α ω‖ = 101 / 121 ∧ ‖gadiIterMatrix M N α ω‖ < 1 ∧
      0 < α ∧ ω ≤ 2 ∧ 0 ≤ φ ∧ 0 ≤ ψ ∧ 0 ≤ φ₂ ∧ 0 ≤ u ∧ 0 ≤ u_r ∧ 0 ≤ u_f ∧
      IsUnit A ∧ A.toEuclideanLin x = b ∧ IsUnit (gadiH M α) ∧ IsUnit (gadiS N α) ∧
      ‖G_k‖ ≤ φ * u_r * ‖gadiH M α‖ ∧ φ * u_r * (gadiH M α).l2CondNumber < 1 / 2 ∧
      ‖F_k‖ ≤ ψ * u_r * ‖gadiS N α‖ ∧ ψ * u_r * (gadiS N α).l2CondNumber < 1 / 2 ∧
      rk = b - A.toEuclideanLin xk + drk ∧
      ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖) ∧
      (gadiH M α + G_k).toEuclideanLin zk = rk ∧
      (gadiS N α + F_k).toEuclideanLin yk = ((2 - ω) * α) • zk ∧
      xk1 = xk + yk + dxk ∧
      ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖) ∧
      ‖x - xk1‖ = 46682 / 14641 ∧
      gadiAlphaF ‖gadiIterMatrix M N α ω‖ (gadiTheta J L) hatK φ₂ u u_r u_f ω * ‖x - xk‖ +
        (φ₂ * u + 4 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * u_f +
          8 * (2 - ω) * (1 + u_r) * u_f * hatK) * ‖x‖ = 1906 / 605 ∧
      gadiAlphaF ‖gadiIterMatrix M N α ω‖ (gadiTheta J L) hatK φ₂ u u_r u_f ω * ‖x - xk‖ +
        (φ₂ * u + 4 * (2 - ω) * φ₂ * hatK * u * (1 + u_r) * u_f +
          8 * (2 - ω) * (1 + u_r) * u_f * hatK) * ‖x‖ < ‖x - xk1‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := M + N
  let α : ℝ := 1; let ω : ℝ := 1; let φ : ℝ := 1; let ψ : ℝ := 1
  let φ₂ : ℝ := 8; let u : ℝ := 1 / 4; let u_r : ℝ := 9 / 20; let u_f : ℝ := 1 / 4
  let G_k : Matrix (Fin 2) (Fin 2) ℝ := -(9 / 20 : ℝ) • (11 : ℝ) • 1
  let F_k : Matrix (Fin 2) (Fin 2) ℝ := -(9 / 20 : ℝ) • (11 : ℝ) • 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith [norm_nonneg x]
  have hM_acc : M.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_dotProduct]
    intro v hv
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    have hdot : RCLike.re (star v ⬝ᵥ M *ᵥ v) = 10 * (v 0 ^ 2 + v 1 ^ 2) := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hdot]
    rcases hne with h0 | h1
    · have hp : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 1)]
    · have hp : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0)]
  have hN_acc : N.IsStrictlyAccretive := hM_acc
  have hA_eq : A = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [A, M, N]; rw [← add_smul]; norm_num
  have hA_unit : IsUnit A := by rw [hA_eq]; exact isUnit_smul_one_fin_two (by norm_num)
  have hA_norm : ‖A‖ = 20 := by rw [hA_eq, l2_opNorm_smul_one_fin_two]; norm_num
  have hH_eq : gadiH M α = (11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [M, α]; rw [gadiH_def, ← add_smul]; norm_num
  have hS_eq : gadiS N α = (11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [N, α]; rw [gadiS_def, ← add_smul]; norm_num
  have hH_unit : IsUnit (gadiH M α) := by
    rw [hH_eq]; exact isUnit_smul_one_fin_two (by norm_num)
  have hS_unit : IsUnit (gadiS N α) := by
    rw [hS_eq]; exact isUnit_smul_one_fin_two (by norm_num)
  have hH_inv : (gadiH M α)⁻¹ = (1 / 11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hH_eq, smul_mul_smul_comm, Matrix.one_mul]; norm_num
  have hS_inv : (gadiS N α)⁻¹ = (1 / 11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS_eq, smul_mul_smul_comm, Matrix.one_mul]; norm_num
  have hT_eq : gadiIterMatrix M N α ω = (101 / 121 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show ω = 1 from rfl, gadiIterMatrix_eq_inv_gadiS_mul_inv_gadiH, hS_inv, hH_inv]
    dsimp [M, N, α]
    simp only [sub_self, zero_mul, zero_smul, sub_zero, one_pow, one_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, Matrix.one_mul]
    nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [← add_smul, smul_smul]
    norm_num
  have hT_norm : ‖gadiIterMatrix M N α ω‖ = 101 / 121 := by
    rw [hT_eq, l2_opNorm_smul_one_fin_two]; norm_num
  have hT_lt : ‖gadiIterMatrix M N α ω‖ < 1 := by rw [hT_norm]; norm_num
  have hH_norm : ‖gadiH M α‖ = 11 := by rw [hH_eq, l2_opNorm_smul_one_fin_two]; norm_num
  have hS_norm : ‖gadiS N α‖ = 11 := by rw [hS_eq, l2_opNorm_smul_one_fin_two]; norm_num
  have hκH : (gadiH M α).l2CondNumber = 1 := by
    rw [hH_eq, l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have hκS : (gadiS N α).l2CondNumber = 1 := by
    rw [hS_eq, l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have hG_norm : ‖G_k‖ = 99 / 20 := by
    dsimp [G_k]; rw [neg_smul, norm_neg, smul_smul, l2_opNorm_smul_one_fin_two]; norm_num
  have hF_norm : ‖F_k‖ = 99 / 20 := by
    dsimp [F_k]; rw [neg_smul, norm_neg, smul_smul, l2_opNorm_smul_one_fin_two]; norm_num
  have hsmul_lin (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v = c • v := by
    rw [toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
  have hb_eq : A.toEuclideanLin x = (20 : ℝ) • x := by rw [hA_eq, hsmul_lin]
  have hb_norm : ‖A.toEuclideanLin x‖ = 20 := by
    rw [hb_eq, norm_smul, Real.norm_eq_abs, hx_norm]; norm_num
  have hdrk_norm : ‖-(29 / 2 : ℝ) • x‖ = 29 / 2 := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, hx_norm]; norm_num
  have hHG_eq : gadiH M α + G_k = (121 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hH_eq]; dsimp [G_k]
    rw [smul_smul, ← add_smul, show (11 : ℝ) + -(9 / 20) * 11 = 121 / 20 by norm_num]
  have hSF_eq : gadiS N α + F_k = (121 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hS_eq]; dsimp [F_k]
    rw [smul_smul, ← add_smul, show (11 : ℝ) + -(9 / 20) * 11 = 121 / 20 by norm_num]
  let b := A.toEuclideanLin x; let xk := x
  let drk := -(29 / 2 : ℝ) • x
  let rk := b - A.toEuclideanLin xk + drk
  let zk := -(290 / 121 : ℝ) • x
  let yk := -(5800 / 14641 : ℝ) • x
  let dxk := -(40882 / 14641 : ℝ) • x
  let xk1 := xk + yk + dxk
  have hrk_eq : rk = -(29 / 2 : ℝ) • x := by
    dsimp [rk, b, xk, drk]; rw [sub_self, zero_add]
  have hyk_norm : ‖yk‖ = 5800 / 14641 := by
    dsimp [yk]; rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, hx_norm]; norm_num
  have hdxk_norm : ‖dxk‖ = 40882 / 14641 := by
    dsimp [dxk]; rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, hx_norm]; norm_num
  have herr_norm : ‖x - xk1‖ = 46682 / 14641 := by
    have hdiff : x - xk1 = (46682 / 14641 : ℝ) • x := by
      dsimp [xk1, xk, yk, dxk]
      rw [neg_smul, neg_smul, show x - (x + -((5800 / 14641 : ℝ) • x) +
        -((40882 / 14641 : ℝ) • x)) = (5800 / 14641 : ℝ) • x + (40882 / 14641 : ℝ) • x by abel,
        ← add_smul]
      norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, hx_norm]; norm_num
  have hhatK_eq : gadiHatKappa (gadiH M α) (gadiS N α) α = 24 / 121 := by
    rw [gadiHatKappa_def, hκH, hκS, hH_norm, hS_norm]; dsimp [α]; norm_num
  have hlit_eq :
      gadiAlphaF ‖gadiIterMatrix M N α ω‖
          (gadiTheta (leftPerturbFactor (gadiS N α) F_k) (leftPerturbFactor (gadiH M α) G_k))
          (gadiHatKappa (gadiH M α) (gadiS N α) α) φ₂ u u_r u_f ω * ‖x - xk‖ +
        (φ₂ * u + 4 * (2 - ω) * φ₂ * gadiHatKappa (gadiH M α) (gadiS N α) α * u * (1 + u_r) * u_f +
          8 * (2 - ω) * (1 + u_r) * u_f * gadiHatKappa (gadiH M α) (gadiS N α) α) * ‖x‖ =
        1906 / 605 := by
    rw [show x - xk = 0 by exact sub_self x, norm_zero, mul_zero, zero_add, hhatK_eq, hx_norm]
    norm_num [φ₂, u, u_r, u_f, ω]
  dsimp only
  refine ⟨hM_acc, hN_acc, hT_norm, hT_lt, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hA_unit, rfl, hH_unit, hS_unit,
    ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, herr_norm, hlit_eq, ?_⟩
  · change ‖G_k‖ ≤ φ * u_r * ‖gadiH M α‖; rw [hG_norm, hH_norm]; norm_num [φ, u_r]
  · change φ * u_r * (gadiH M α).l2CondNumber < 1 / 2; rw [hκH]; norm_num [φ, u_r]
  · change ‖F_k‖ ≤ ψ * u_r * ‖gadiS N α‖; rw [hF_norm, hS_norm]; norm_num [ψ, u_r]
  · change ψ * u_r * (gadiS N α).l2CondNumber < 1 / 2; rw [hκS]; norm_num [ψ, u_r]
  · change ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖)
    rw [hdrk_norm, show b - A.toEuclideanLin xk = 0 by dsimp [b, xk]; exact sub_self _,
      norm_zero, hA_norm, hx_norm, hb_norm]; norm_num [u_r, u_f]
  · change (gadiH M α + G_k).toEuclideanLin zk = rk
    rw [hHG_eq, hsmul_lin, hrk_eq]; dsimp [zk]; rw [smul_smul]; norm_num
  · change (gadiS N α + F_k).toEuclideanLin yk = ((2 - ω) * α) • zk
    rw [hSF_eq, hsmul_lin]; dsimp [yk, zk, α, ω]; rw [smul_smul, smul_smul]; norm_num
  · change ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)
    rw [hdxk_norm, hx_norm, hyk_norm]; norm_num [φ₂, u]
  · rw [hlit_eq, herr_norm]; norm_num

/-- **Note 4 counterexample (oscillating recurrence without limit)**: for `α_F = 1 / 2` and
`β_F = 1 / 2`, the alternating sequence `x_hat k = x + ((-1 : ℝ) ^ k) • x` with
`x = WithLp.toLp 2 ![1, 0]` satisfies the scalar error recurrence at every step `k` with
`0 ≤ α_F < 1` and `0 ≤ β_F < 1`, yet `x_hat` has no limit in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_recurrence_oscillating_not_convergent :
    ∃ (α_F β_F : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (x_hat : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 ≤ α_F ∧ α_F < 1 ∧ 0 ≤ β_F ∧ β_F < 1 ∧
      (∀ k : ℕ, ‖x - x_hat (k + 1)‖ ≤ α_F * ‖x - x_hat k‖ + β_F * ‖x‖) ∧
      ¬ ∃ x_star : EuclideanSpace ℝ (Fin 2), Tendsto x_hat atTop (nhds x_star) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x_hat : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ x + ((-1 : ℝ) ^ k) • x
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith [norm_nonneg x]
  have hdiff_norm : ∀ k : ℕ, ‖x - x_hat k‖ = 1 := fun k ↦ by
    dsimp [x_hat]
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, hx_norm]
  refine ⟨1 / 2, 1 / 2, x, x_hat, by norm_num, by norm_num, by norm_num, by norm_num,
    fun k ↦ ?_, ?_⟩
  · rw [hdiff_norm (k + 1), hdiff_norm k, hx_norm]; norm_num
  · rintro ⟨x_star, htend⟩
    have hcoord : Tendsto (fun k : ℕ ↦ (x_hat k) 0) atTop (nhds (x_star 0)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto x_star).comp htend
    have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have heven : Tendsto (fun m : ℕ ↦ (x_hat (2 * m)) 0) atTop (nhds (x_star 0)) :=
      hcoord.comp h2m
    have hodd : Tendsto (fun m : ℕ ↦ (x_hat (2 * m + 1)) 0) atTop (nhds (x_star 0)) :=
      hcoord.comp h2m1
    have hev_val : ∀ m : ℕ, (x_hat (2 * m)) 0 = 2 := fun m ↦ by
      simp [x_hat, x, pow_mul]; norm_num
    have hod_val : ∀ m : ℕ, (x_hat (2 * m + 1)) 0 = 0 := fun m ↦ by
      simp [x_hat, x, pow_succ, pow_mul]
    simp_rw [hev_val] at heven
    simp_rw [hod_val] at hodd
    have h2 : (2 : ℝ) = x_star 0 := tendsto_const_nhds_iff.mp heven
    have h0 : (0 : ℝ) = x_star 0 := tendsto_const_nhds_iff.mp hodd
    linarith

/-- **Note 4 counterexample (vanishing simplified `u`-only quotient)**: at `u = 0`,
`u_f = 1 / 10`, `hatK = 1`, `ω = 1`, `u_r = 0`, `φ₂ = 1`, we have
`0 < gadiBetaF hatK φ₂ u u_r u_f ω` while `(φ_F * hatK * u) / (1 - ψ_F * hatK * u_r) = 0` for
all `φ_F` and `ψ_F`. -/
theorem exists_gadiBetaF_pos_simplified_zero :
    ∃ hatK φ₂ u u_r u_f ω : ℝ,
      0 < hatK ∧ 0 ≤ φ₂ ∧ 0 ≤ u ∧ 0 ≤ u_r ∧ 0 ≤ u_f ∧ ω < 2 ∧
      0 < gadiBetaF hatK φ₂ u u_r u_f ω ∧
      ∀ φ_F ψ_F : ℝ, (φ_F * hatK * u) / (1 - ψ_F * hatK * u_r) = 0 := by
  refine ⟨1, 1, 0, 0, 1 / 10, 1, one_pos, zero_le_one, le_rfl, le_rfl, by norm_num, one_lt_two,
    ?_, fun φ_F ψ_F ↦ by simp⟩
  rw [gadiBetaF_def]
  norm_num

end DiscrepancyCounterexamples

end Papers.arxiv_2501_04229
