module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Random Coefficients: Gaussian Integration by Parts and Delta Pairing (Section 4)

Formalization of the first half of Section 4 (`(4.1)`–`(4.15)`) of P. O. Mchedlov-Petrosyan
and L. N. Davydov (`arXiv:2501.01795v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.gaussian_ibp_oneD`,
  `Papers.arxiv_2501_01795.gaussian_ibp_std`,
  `Papers.arxiv_2501_01795.novikov_furutsu_linear`,
  `Papers.arxiv_2501_01795.novikov_furutsu_cov`:
  Rigorous 1D and multivariate Gaussian integration-by-parts (Novikov–Furutsu) formulas.
* `Papers.arxiv_2501_01795.deltaPairingExact`,
  `Papers.arxiv_2501_01795.deltaPairingMollified`,
  `Papers.arxiv_2501_01795.tendsto_deltaPairingMollified`:
  Exact and mollified Dirac-delta pairing identities `(4.11)`–`(4.12)` and substitution into
  `(4.6)` yielding the fourth-order PDE `(4.13)`/`(4.15)`.

## Source correspondence

* Equations `(4.1)`–`(4.15)` in `main.tex` (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology NNReal ProbabilityTheory Matrix

section GaussianIntegrationByParts

/-- Random drift coefficient `φ(x) = ν + σ * η(x)` from `(4.1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def randomDrift (ν σ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ := ν + σ * η x
/-- Unfolding lemma for `randomDrift`. -/
theorem randomDrift_def (ν σ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    randomDrift ν σ η x = ν + σ * η x := rfl
/-- Random half-diffusion coefficient `ψ(x) / 2 = ζ + s * η(x)` from `(4.1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def randomHalfDiffusion (ζ s : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ := ζ + s * η x
/-- Unfolding lemma for `randomHalfDiffusion`. -/
theorem randomHalfDiffusion_def (ζ s : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    randomHalfDiffusion ζ s η x = ζ + s * η x := rfl
/-- Product density of `n` independent standard normal variables on `Fin n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stdGaussianProdDensity (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (y k)
/-- Unfolding lemma for `stdGaussianProdDensity`. -/
theorem stdGaussianProdDensity_def (n : ℕ) (y : Fin n → ℝ) :
    stdGaussianProdDensity n y = ∏ k : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (y k) := rfl
/-- Centered multivariate Gaussian covariance density on `Fin m → ℝ` for covariance `C`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianCovDensity {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : ℝ :=
  (2 * π) ^ (-(m : ℝ) / 2) * (√C.det)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ (C⁻¹ *ᵥ x)))
/-- Unfolding lemma for `gaussianCovDensity`. -/
theorem gaussianCovDensity_def {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    gaussianCovDensity C x = (2 * π) ^ (-(m : ℝ) / 2) * (√C.det)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ (C⁻¹ *ᵥ x))) := rfl
/-- One-dimensional centered Gaussian integration by parts (Stein's lemma / 1D Novikov–Furutsu)
for variance `v ≠ 0`. -/
theorem gaussian_ibp_oneD (v : ℝ≥0) (hv : v ≠ 0) {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf_int : Integrable (fun x : ℝ ↦ f x * ProbabilityTheory.gaussianPDFReal 0 v x))
    (hxf_int : Integrable (fun x : ℝ ↦ x * f x * ProbabilityTheory.gaussianPDFReal 0 v x))
    (hf'_int : Integrable (fun x : ℝ ↦ f' x * ProbabilityTheory.gaussianPDFReal 0 v x)) :
    ∫ x : ℝ, x * f x * ProbabilityTheory.gaussianPDFReal 0 v x =
      (v : ℝ) * ∫ x : ℝ, f' x * ProbabilityTheory.gaussianPDFReal 0 v x := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let φ := ProbabilityTheory.gaussianPDFReal 0 v
  have hφ x : HasDerivAt φ (-(x / (v : ℝ)) * φ x) x := by
    dsimp [φ]; rw [ProbabilityTheory.gaussianPDFReal_def]
    exact (((((hasDerivAt_id' x).sub_const 0).pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
      (√(2 * π * (v : ℝ)))⁻¹).congr_deriv (by norm_num; field_simp [hvpos.ne'])
  have hibp := congrArg (-(v : ℝ) * ·) <| integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hf x) (fun x _ ↦ hφ x) ((hxf_int.const_mul (-(v : ℝ)⁻¹)).congr
      (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)) hf'_int hf_int
  rwa [show (∫ x, f x * (-(x / (v : ℝ)) * φ x)) = -(v : ℝ)⁻¹ * ∫ x, x * f x * φ x from by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by ring),
    ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hvpos.ne', one_mul, neg_mul_neg] at hibp
/-- Multivariate standard Gaussian integration by parts on `Fin n → ℝ`. -/
theorem gaussian_ibp_std {n : ℕ} (k : Fin n) {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ_diff : ∀ y : Fin n → ℝ, DifferentiableAt ℝ Ψ y)
    (hΨ_int : Integrable (fun y : Fin n → ℝ ↦ Ψ y * stdGaussianProdDensity n y))
    (hyΨ_int : Integrable (fun y : Fin n → ℝ ↦ y k * Ψ y * stdGaussianProdDensity n y))
    (hΨ'_int : Integrable (fun y : Fin n → ℝ ↦
      fderiv ℝ Ψ y (Pi.single k 1) * stdGaussianProdDensity n y)) :
    ∫ y : Fin n → ℝ, y k * Ψ y * stdGaussianProdDensity n y =
      ∫ y : Fin n → ℝ, fderiv ℝ Ψ y (Pi.single k 1) * stdGaussianProdDensity n y := by
  cases n with | zero => exact Fin.elim0 k | succ m =>
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).symm e
  let ins := Fin.insertNth (α := fun _ ↦ ℝ) k; let ρ := stdGaussianProdDensity (m + 1)
  let φ := ProbabilityTheory.gaussianPDFReal 0 1
  have hp {G : (Fin (m + 1) → ℝ) → ℝ} (hG : Integrable (fun y ↦ G y * ρ y)) :=
    ((he.integrable_comp_emb e.symm.measurableEmbedding).mpr hG).congr (.of_forall fun _ ↦ rfl)
  have hsw {G : (Fin (m + 1) → ℝ) → ℝ} (hG : Integrable (fun y ↦ G y * ρ y)) :
      ∫ y, G y * ρ y = ∫ y', ∫ t, G (ins t y') * ρ (ins t y') := by
    rw [← he.integral_comp']; exact integral_prod_symm _ (hp hG)
  rw [hsw hyΨ_int, hsw hΨ'_int]; refine integral_congr_ae ?_
  filter_upwards [(hp hΨ_int).prod_left_ae, (hp hyΨ_int).prod_left_ae,
    (hp hΨ'_int).prod_left_ae] with y' hy1 hy2 hy3
  let c := ∏ j : Fin m, φ (y' j)
  have hc : 0 < c := Finset.prod_pos fun j _ ↦ by
    dsimp [φ]; rw [ProbabilityTheory.gaussianPDFReal_def]; positivity
  have hstd t : ρ (ins t y') = φ t * c := by
    dsimp [ρ]; rw [stdGaussianProdDensity_def, Fin.prod_univ_succAbove _ k]
    simp [c, φ, ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hd {H : ℝ → ℝ} (hH : Integrable (fun t ↦ H t * ρ (ins t y'))) :
      Integrable (fun t ↦ H t * φ t) := by
    refine (hH.div_const c).congr (.of_forall fun t ↦ ?_)
    dsimp only; rw [hstd t, ← mul_assoc, mul_div_cancel_right₀ _ hc.ne']
  have haff s : ins s y' = ins 0 y' + s • Pi.single k (1 : ℝ) := funext fun i ↦
    if hi : i = k then by subst hi; simp [ins]
    else by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp [ins, Fin.succAbove_ne]
  have hline t : HasDerivAt (fun s ↦ Ψ (ins s y')) (fderiv ℝ Ψ (ins t y') (Pi.single k 1)) t := by
    rw [show (fun s ↦ Ψ (ins s y')) = _ from funext fun s ↦ congrArg Ψ (haff s)]
    have hdc := (hΨ_diff (ins 0 y' + t • Pi.single k 1)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const (Pi.single k (1 : ℝ) : Fin (m + 1) → ℝ)).const_add _)
    rw [← haff t] at hdc; exact hdc.congr_deriv (by simp)
  have hm (H : ℝ → ℝ) : ∫ t, H t * ρ (ins t y') = (∫ t, H t * φ t) * c := by
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hstd t]; ring)
  rw [show (∫ t, ins t y' k * Ψ (ins t y') * ρ (ins t y')) = ∫ t, t * Ψ (ins t y') * ρ (ins t y')
    from integral_congr_ae (.of_forall fun t ↦ by simp [ins]), hm, hm]
  simpa using congrArg (· * c) (gaussian_ibp_oneD 1 one_ne_zero hline (hd hy1)
    (hd (hy2.congr (.of_forall fun t ↦ by simp [e, ins]))) (hd hy3))
/-- Novikov–Furutsu integration by parts via linear transformation `Z = A Y` with `C = A Aᵀ`,
holding for arbitrary rectangular matrices `A : Matrix (Fin m) (Fin n) ℝ`. -/
theorem novikov_furutsu_linear {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ : (Fin m → ℝ) → ℝ} (hΦ_diff : ∀ x : Fin m → ℝ, DifferentiableAt ℝ Φ x)
    (hΦ_int : Integrable (fun y : Fin n → ℝ ↦ Φ (A *ᵥ y) * stdGaussianProdDensity n y))
    (hΦ_mul : ∀ k : Fin n, Integrable (fun y : Fin n → ℝ ↦
      y k * Φ (A *ᵥ y) * stdGaussianProdDensity n y))
    (hΦ_deriv : ∀ j : Fin m, Integrable (fun y : Fin n → ℝ ↦
      fderiv ℝ Φ (A *ᵥ y) (Pi.single j 1) * stdGaussianProdDensity n y))
    (i : Fin m) :
    ∫ y : Fin n → ℝ, (A *ᵥ y) i * Φ (A *ᵥ y) * stdGaussianProdDensity n y =
      ∑ j : Fin m, (A * Aᵀ) i j * ∫ y : Fin n → ℝ,
        fderiv ℝ Φ (A *ᵥ y) (Pi.single j 1) * stdGaussianProdDensity n y := by
  let ρ := stdGaussianProdDensity n; let Ψ : (Fin n → ℝ) → ℝ := fun y ↦ Φ (A *ᵥ y)
  let L := (Matrix.toLin' A).toContinuousLinearMap
  have hL x : L x = A *ᵥ x := Matrix.toLin'_apply A x
  have hΨ_diff y : DifferentiableAt ℝ Ψ y := (hΦ_diff (A *ᵥ y)).comp y L.differentiableAt
  have hΨ'_eq (k : Fin n) : (fun y ↦ fderiv ℝ Ψ y (Pi.single k 1) * ρ y) = fun y ↦
      ∑ j : Fin m, A j k * (fderiv ℝ Φ (A *ᵥ y) (Pi.single j 1) * ρ y) := funext fun y ↦ by
    have hdc : HasFDerivAt Ψ ((fderiv ℝ Φ (A *ᵥ y)).comp L) y := by
      rw [show Ψ = Φ ∘ L from funext fun x ↦ by simp [Ψ, hL], ← hL y]
      exact (hΦ_diff (L y)).hasFDerivAt.comp y L.hasFDerivAt
    rw [hdc.fderiv]; change (fderiv ℝ Φ (A *ᵥ y)) (L (Pi.single k 1)) * ρ y = _
    rw [hL, show A *ᵥ Pi.single k (1 : ℝ) = ∑ j : Fin m, A j k • Pi.single j (1 : ℝ) from funext
      fun r ↦ by simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, eq_comm],
      map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; ring
  rw [show (fun y ↦ (A *ᵥ y) i * Φ (A *ᵥ y) * ρ y) = fun y ↦ ∑ k : Fin n, A i k * (y k * Ψ y *
      ρ y) from funext fun y ↦ by
      change (∑ k : Fin n, A i k * y k) * Φ (A *ᵥ y) * ρ y = _
      rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum _ fun k _ ↦ (hΦ_mul k).const_mul (A i k), Finset.sum_congr rfl (fun k _ ↦
      show ∫ y, A i k * (y k * Ψ y * ρ y) = ∑ j : Fin m, (A i k * A j k) *
          ∫ y, fderiv ℝ Φ (A *ᵥ y) (Pi.single j 1) * ρ y from by
        have hk := (hΨ'_eq k) ▸ integrable_finsetSum _ fun j _ ↦ (hΦ_deriv j).const_mul (A j k)
        rw [integral_const_mul, gaussian_ibp_std k hΨ_diff hΦ_int (hΦ_mul k) hk, hΨ'_eq k,
          integral_finsetSum _ (fun j _ ↦ (hΦ_deriv j).const_mul (A j k)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring), Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_mul, Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]; rfl
/-- Identification of `gaussianCovDensity (A * Aᵀ)` with the pushforward density
`|det A|⁻¹ * stdGaussianProdDensity m (A⁻¹ *ᵥ x)`. -/
theorem gaussianCovDensity_eq_invDet_stdGaussianProdDensity {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    gaussianCovDensity (A * Aᵀ) x = |A.det|⁻¹ * stdGaussianProdDensity m (A⁻¹ *ᵥ x) := by
  rw [gaussianCovDensity_def, stdGaussianProdDensity_def]
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have h_dot : (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) = x ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ x) := by
    rw [show (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) = (x ᵥ* (A⁻¹)ᵀ) ⬝ᵥ (A⁻¹ *ᵥ x) from congrArg (· ⬝ᵥ _)
        (funext fun j ↦ by simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]),
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv,
      Matrix.mul_inv_rev]
  rw [← Real.exp_sum, show (√(2 * π))⁻¹ ^ m = (2 * π) ^ (-(m : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpi,
        ← Real.rpow_neg hpi]; congr 1; ring,
    show √((A * Aᵀ).det) = |A.det| by
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs],
    show ∑ k : Fin m, -((A⁻¹ *ᵥ x) k) ^ 2 / 2 = -(1 / 2 : ℝ) * (x ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ x)) by
      rw [← h_dot, show (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) = ∑ k : Fin m, ((A⁻¹ *ᵥ x) k) ^ 2 by
        simp [dotProduct, sq], Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  ring
/-- Multivariate Gaussian integration by parts (Novikov–Furutsu) directly against the
covariance density `gaussianCovDensity (A * Aᵀ)` for invertible `A`. -/
theorem novikov_furutsu_cov {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    {Φ : (Fin m → ℝ) → ℝ} (hΦ_diff : ∀ x : Fin m → ℝ, DifferentiableAt ℝ Φ x)
    (hΦ_int : Integrable (fun x : Fin m → ℝ ↦ Φ x * gaussianCovDensity (A * Aᵀ) x))
    (hΦ_mul : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ ↦
      x i * Φ x * gaussianCovDensity (A * Aᵀ) x))
    (hΦ_deriv : ∀ j : Fin m, Integrable (fun x : Fin m → ℝ ↦
      fderiv ℝ Φ x (Pi.single j 1) * gaussianCovDensity (A * Aᵀ) x))
    (i : Fin m) :
    ∫ x : Fin m → ℝ, x i * Φ x * gaussianCovDensity (A * Aᵀ) x =
      ∑ j : Fin m, (A * Aᵀ) i j * ∫ x : Fin m → ℝ,
        fderiv ℝ Φ x (Pi.single j 1) * gaussianCovDensity (A * Aᵀ) x := by
  let ρ := gaussianCovDensity (A * Aᵀ); let ρ₀ := stdGaussianProdDensity m
  let L := Matrix.toLin' A; have hL : LinearMap.det L ≠ 0 := by simpa [L] using hA
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hL
  have h_inv y : A⁻¹ *ᵥ (A *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (IsUnit.mk0 A.det hA), Matrix.one_mulVec]
  have h_tr {g : (Fin m → ℝ) → ℝ} (hg : Integrable (fun x ↦ g x * ρ x)) :
      Integrable (fun y ↦ g (A *ᵥ y) * ρ₀ y) ∧ ∫ y, g (A *ᵥ y) * ρ₀ y = ∫ x, g x * ρ x := by
    have hm : Integrable (fun x ↦ g x * ρ x) (Measure.map L volume) := hmap ▸
      (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hL)))
        ENNReal.ofReal_ne_top).mpr hg
    have h_eq y : g (L y) * ρ (L y) = |A.det|⁻¹ * (g (A *ᵥ y) * ρ₀ y) := by
      simp only [L, Matrix.toLin'_apply, ρ, ρ₀,
        gaussianCovDensity_eq_invDet_stdGaussianProdDensity, h_inv y]; ring
    have hLm : AEMeasurable L volume :=
      L.toContinuousLinearMap.continuous.measurable.aemeasurable
    have h1 := (show ((fun x ↦ g x * ρ x) ∘ L) = _ from funext h_eq) ▸
      (integrable_map_measure hm.aestronglyMeasurable hLm).mp hm
    have h2 := (integral_map hLm hm.aestronglyMeasurable).symm
    rw [show (fun y ↦ g (L y) * ρ (L y)) = _ from funext h_eq, integral_const_mul, hmap,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      LinearMap.det_toLin', abs_inv] at h2
    exact ⟨(h1.const_mul |A.det|).congr (.of_forall fun y ↦ by dsimp only; field_simp [hA]),
      mul_left_cancel₀ (inv_ne_zero (abs_pos.mpr hA).ne') h2⟩
  have hΦ_mul_y k : Integrable (fun y ↦ y k * Φ (A *ᵥ y) * ρ₀ y) := by
    rw [show (fun y ↦ y k * Φ (A *ᵥ y) * ρ₀ y) = fun y ↦ ∑ r : Fin m, A⁻¹ k r * ((A *ᵥ y) r *
        Φ (A *ᵥ y) * ρ₀ y) from funext fun y ↦ by
      rw [show y k = ∑ r : Fin m, A⁻¹ k r * (A *ᵥ y) r from by
          simpa [Matrix.mulVec, dotProduct] using congrFun (h_inv y).symm k,
        Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring]
    exact integrable_finsetSum _ fun r _ ↦ (h_tr (hΦ_mul r)).1.const_mul (A⁻¹ k r)
  rw [← (h_tr (hΦ_mul i)).2, novikov_furutsu_linear A hΦ_diff (h_tr hΦ_int).1 hΦ_mul_y
    (fun j ↦ (h_tr (hΦ_deriv j)).1) i]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(h_tr (hΦ_deriv j)).2]

end GaussianIntegrationByParts

section DiracDeltaPairingAndPDE

/-- Exact Dirac-delta pairing `(4.11)` via `y = x` derivatives of `q(x - y) * fbar(y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def deltaPairingExact (σ s t : ℝ) (q fbar : ℝ → ℝ) (x : ℝ) : ℝ :=
  -σ * t * deriv (fun y : ℝ ↦ q (x - y) * fbar y) x +
    s * t * iteratedDeriv 2 (fun y : ℝ ↦ q (x - y) * fbar y) x
/-- Unfolding lemma for `deltaPairingExact`. -/
theorem deltaPairingExact_def (σ s t : ℝ) (q fbar : ℝ → ℝ) (x : ℝ) :
    deltaPairingExact σ s t q fbar x = -σ * t * deriv (fun y : ℝ ↦ q (x - y) * fbar y) x +
      s * t * iteratedDeriv 2 (fun y : ℝ ↦ q (x - y) * fbar y) x := rfl
private theorem contDiff_comp_const_sub {n : WithTop ℕ∞} {q : ℝ → ℝ} (hq : ContDiff ℝ n q)
    (x : ℝ) : ContDiff ℝ n (fun y : ℝ ↦ q (x - y)) := hq.comp (contDiff_const.sub contDiff_id)
private theorem hasDerivAt_iteratedDeriv_of_contDiff {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) {m : ℕ} (hm : m < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
  rw [iteratedDeriv_succ]
  exact (hg.differentiable_iteratedDeriv m (by exact_mod_cast hm)).differentiableAt.hasDerivAt
private theorem contDiff2_pack {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : Continuous g ∧
    Continuous (deriv g) ∧ Continuous (iteratedDeriv 2 g) ∧
    (∀ x, HasDerivAt g (deriv g x) x) ∧ (∀ x, HasDerivAt (deriv g) (iteratedDeriv 2 g x) x) :=
  ⟨hg.continuous, by rw [← iteratedDeriv_one]; exact hg.continuous_iteratedDeriv 1 (by norm_num),
    hg.continuous_iteratedDeriv 2 (by norm_num),
    fun x ↦ by simpa using hasDerivAt_iteratedDeriv_of_contDiff hg (m := 0) (by norm_num) x,
    fun x ↦ by simpa using hasDerivAt_iteratedDeriv_of_contDiff hg (m := 1) (by norm_num) x⟩
/-- First-order derivative identity in `(4.11)`–`(4.12)`:
`∂_y [q(x - y) f̄(y)]|_{y=x} = q(0) f̄'(x) - q'(0) f̄(x)`. -/
theorem deltaPairingFirstOrder_eq {q fbar : ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hf : ContDiff ℝ 1 fbar) (x : ℝ) :
    deriv (fun y : ℝ ↦ q (x - y) * fbar y) x = q 0 * deriv fbar x - deriv q 0 * fbar x := by
  have h1 : HasDerivAt q (deriv q 0) (x - x) := by
    rw [sub_self]; exact ((hq.differentiable (by simp)).differentiableAt (x := 0)).hasDerivAt
  have hq' : HasDerivAt (fun y : ℝ ↦ q (x - y)) (-deriv q 0) x :=
    (h1.comp x ((hasDerivAt_id' x).const_sub x)).congr_deriv (by ring)
  rw [(hq'.fun_mul ((hf.differentiable (by simp)).differentiableAt (x := x)).hasDerivAt).deriv,
    sub_self]; ring
/-- Second-order derivative identity in `(4.11)`–`(4.12)`:
`∂_y^2 [q(x - y) f̄(y)]|_{y=x} = q(0) f̄''(x) - 2 q'(0) f̄'(x) + q''(0) f̄(x)`. -/
theorem deltaPairingSecondOrder_eq {q fbar : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 fbar) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ q (x - y) * fbar y) x =
      q 0 * iteratedDeriv 2 fbar x - 2 * deriv q 0 * deriv fbar x +
        iteratedDeriv 2 q 0 * fbar x := by
  change iteratedDeriv 2 ((fun y : ℝ ↦ q (x - y)) * fbar) x = _
  rw [iteratedDeriv_mul (n := 2) ((contDiff_comp_const_sub hq x).contDiffAt (x := x))
    (hf.contDiffAt (x := x))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_comp_const_sub, sub_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right, Nat.cast_ofNat,
    Nat.choose_self]; simp; ring
/-- Equation `(4.12)`: exact equivalence of `deltaPairingExact` with
`s*t*q(0)*f̄''(x) - σ*t*q(0)*f̄'(x) + (σ*f̄(x) - 2*s*f̄'(x))*t*q'(0) + s*t*q''(0)*f̄(x)`. -/
theorem deltaPairingExact_eq (σ s t : ℝ) {q fbar : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 fbar) (x : ℝ) :
    deltaPairingExact σ s t q fbar x =
      s * t * q 0 * iteratedDeriv 2 fbar x - σ * t * q 0 * deriv fbar x +
        (σ * fbar x - 2 * s * deriv fbar x) * t * deriv q 0 +
        s * t * iteratedDeriv 2 q 0 * fbar x := by
  rw [deltaPairingExact_def, deltaPairingFirstOrder_eq (hq.of_le (by norm_num))
    (hf.of_le (by norm_num)) x, deltaPairingSecondOrder_eq hq hf x]; ring
/-- Rescaled smooth Dirac mollifier `ρ_ε(z) = ε⁻¹ * ρ(z / ε)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mollifierScale (ρ : ℝ → ℝ) (ε z : ℝ) : ℝ := ε⁻¹ * ρ (z / ε)
/-- Unfolding lemma for `mollifierScale`. -/
theorem mollifierScale_def (ρ : ℝ → ℝ) (ε z : ℝ) : mollifierScale ρ ε z = ε⁻¹ * ρ (z / ε) := rfl
/-- Smooth mollified Dirac-delta pairing corresponding to `(4.11)`:
`-σ t ∫ q(x - y) ∂_x [ρ_ε(x - y)] f̄(y) dy + s t ∫ q(x - y) ∂_x^2 [ρ_ε(x - y)] f̄(y) dy`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def deltaPairingMollified (ρ : ℝ → ℝ) (ε σ s t : ℝ) (q fbar : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  (-σ * t * ∫ y : ℝ, q (x - y) * (deriv (fun x' ↦ mollifierScale ρ ε (x' - y)) x * fbar y)) +
    s * t * ∫ y : ℝ, q (x - y) *
      (iteratedDeriv 2 (fun x' ↦ mollifierScale ρ ε (x' - y)) x * fbar y)
/-- Unfolding lemma for `deltaPairingMollified`. -/
theorem deltaPairingMollified_def (ρ : ℝ → ℝ) (ε σ s t : ℝ) (q fbar : ℝ → ℝ) (x : ℝ) :
    deltaPairingMollified ρ ε σ s t q fbar x =
      (-σ * t * ∫ y : ℝ, q (x - y) *
        (deriv (fun x' ↦ mollifierScale ρ ε (x' - y)) x * fbar y)) +
        s * t * ∫ y : ℝ, q (x - y) *
          (iteratedDeriv 2 (fun x' ↦ mollifierScale ρ ε (x' - y)) x * fbar y) := rfl
private theorem hasCompactSupport_mollifier_sub {ρ : ℝ → ℝ} (hρ : HasCompactSupport ρ)
    {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    HasCompactSupport (fun y : ℝ ↦ mollifierScale ρ ε (x - y)) :=
  (((show (fun u ↦ ρ (u / ε)) = ρ ∘ ⇑(Homeomorph.mulLeft₀ ε⁻¹ (inv_ne_zero hε)) from funext
      fun u ↦ by simp [div_eq_mul_inv, mul_comm]) ▸
    hρ.comp_homeomorph (Homeomorph.mulLeft₀ ε⁻¹ (inv_ne_zero hε)) :
    HasCompactSupport fun u ↦ ρ (u / ε)).mul_left (f := fun _ ↦ ε⁻¹)).comp_homeomorph
    (Homeomorph.subLeft x)
/-- Integration-by-parts reduction of the smooth mollified pairing `(4.11)`. -/
theorem deltaPairingMollified_eq_integral {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hρ_supp : HasCompactSupport ρ) {ε : ℝ} (hε : 0 < ε) (σ s t : ℝ)
    {q fbar : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 fbar) (x : ℝ) :
    deltaPairingMollified ρ ε σ s t q fbar x =
      ∫ y : ℝ, mollifierScale ρ ε (x - y) *
        (-σ * t * deriv (fun y' : ℝ ↦ q (x - y') * fbar y') y +
          s * t * iteratedDeriv 2 (fun y' : ℝ ↦ q (x - y') * fbar y') y) := by
  let μ := mollifierScale ρ ε; let g y := q (x - y) * fbar y; let v y := μ (x - y)
  have hgc : ContDiff ℝ 2 g := (contDiff_comp_const_sub hq x).mul hf
  have hvc : ContDiff ℝ 2 v := contDiff_comp_const_sub
    (contDiff_const.mul (hρ.comp (contDiff_id.div_const ε))) x
  obtain ⟨c0, c1, c2, d0, d1⟩ := contDiff2_pack hgc
  obtain ⟨u0, u1, u2, w0, w1⟩ := contDiff2_pack hvc
  have vs : HasCompactSupport v := hasCompactSupport_mollifier_sub hρ_supp hε.ne' x
  have vs2 : HasCompactSupport (iteratedDeriv 2 v) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact vs.deriv.deriv
  have hi {a b : ℝ → ℝ} (ca : Continuous a) (cb : Continuous b) (hb : HasCompactSupport b) :
      Integrable (a * b) volume := (ca.mul cb).integrable_of_hasCompactSupport hb.mul_left
  have hibp {a a' b b' : ℝ → ℝ} (da : ∀ y, HasDerivAt a (a' y) y)
      (db : ∀ y, HasDerivAt b (b' y) y) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ ↦ da y) (fun y _ ↦ db y)
  have hI1 : ∫ y, q (x - y) * (deriv (fun x' ↦ μ (x' - y)) x * fbar y) =
      ∫ y, deriv g y * v y := by
    rw [show (fun y ↦ q (x - y) * (deriv (fun x' ↦ μ (x' - y)) x * fbar y)) = fun y ↦
        -(g y * deriv v y) from funext fun y ↦ by
        dsimp [g, v]; rw [deriv_comp_sub_const μ y x, deriv_comp_const_sub μ x y]; ring,
      integral_neg, hibp d0 w0 (hi c0 u1 vs.deriv) (hi c1 u0 vs) (hi c0 u0 vs), neg_neg]
  have hI2 : ∫ y, q (x - y) * (iteratedDeriv 2 (fun x' ↦ μ (x' - y)) x * fbar y) =
      ∫ y, iteratedDeriv 2 g y * v y := by
    rw [show (fun y ↦ q (x - y) * (iteratedDeriv 2 (fun x' ↦ μ (x' - y)) x * fbar y)) = fun y ↦
        g y * iteratedDeriv 2 v y from funext fun y ↦ by
        dsimp [g, v]; rw [iteratedDeriv_comp_sub_const 2 μ y, iteratedDeriv_comp_const_sub 2 μ x]
        simp; ring,
      hibp d0 w1 (hi c0 u2 vs2) (hi c1 u1 vs.deriv) (hi c0 u1 vs.deriv),
      hibp d1 w0 (hi c1 u1 vs.deriv) (hi c2 u0 vs) (hi c1 u0 vs), neg_neg]
  have hi' c {a : ℝ → ℝ} (ha : Continuous a) : Integrable (fun y ↦ c * (a y * v y)) volume :=
    (hi ha u0 vs).const_mul c
  rw [deltaPairingMollified_def, hI1, hI2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi' _ c1) (hi' _ c2)]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp [g, v, μ]; ring)
/-- Convergence of the smooth mollified Dirac-delta pairing `(4.11)` to `deltaPairingExact`
as `ε → 0⁺`. -/
theorem tendsto_deltaPairingMollified {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_int : ∫ z : ℝ, ρ z = 1)
    (σ s t : ℝ) {q fbar : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 fbar) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ deltaPairingMollified ρ ε σ s t q fbar x) (𝓝[>] 0)
      (𝓝 (deltaPairingExact σ s t q fbar x)) := by
  let H y := -σ * t * deriv (fun y' ↦ q (x - y') * fbar y') y +
    s * t * iteratedDeriv 2 (fun y' ↦ q (x - y') * fbar y') y
  obtain ⟨_, g1c, g2c, _, _⟩ := contDiff2_pack ((contDiff_comp_const_sub hq x).mul hf)
  have hH : Continuous H := (continuous_const.mul g1c).add (continuous_const.mul g2c)
  have h_eq : ∀ᶠ ε in 𝓝[>] 0, deltaPairingMollified ρ ε σ s t q fbar x =
      ∫ z, H (x - ε * z) * ρ z := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h_sc := Measure.integral_comp_mul_left (fun u ↦ mollifierScale ρ ε u * H (x - u)) ε
    simp only [mollifierScale_def, smul_eq_mul, abs_inv, abs_of_pos hε] at h_sc
    rw [show (fun z ↦ ε⁻¹ * ρ (ε * z / ε) * H (x - ε * z)) = fun z ↦ ε⁻¹ * (H (x - ε * z) * ρ z)
      from funext fun z ↦ by rw [mul_div_cancel_left₀ z hε.ne']; ring, integral_const_mul] at h_sc
    have h_tr : ∫ y, mollifierScale ρ ε (x - y) * H y = ∫ u, mollifierScale ρ ε u * H (x - u) :=
      by simpa [sub_sub_cancel] using
        integral_sub_left_eq_self (fun u ↦ mollifierScale ρ ε u * H (x - u)) volume x
    rw [deltaPairingMollified_eq_integral hρ hρ_supp hε σ s t hq hf x, h_tr]
    exact (mul_left_cancel₀ (inv_ne_zero hε.ne') h_sc).symm
  rw [tendsto_congr' h_eq]
  obtain ⟨C₀, hC₀⟩ := hρ_supp.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  simp only [id_eq, Real.norm_eq_abs] at hC₀; set R : ℝ := max C₀ 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - R) (b := x + R)).exists_bound_of_continuousOn
    hH.continuousOn
  have h_dom : Tendsto (fun ε ↦ ∫ z, H (x - ε * z) * ρ z) (𝓝[>] 0) (𝓝 (∫ z, H x * ρ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ M * ‖ρ z‖)
      (.of_forall fun _ ↦ ((hH.comp (continuous_const.sub (continuous_const.mul
        continuous_id))).mul hρ.continuous).aestronglyMeasurable) ?_
      ((hρ.continuous.integrable_of_hasCompactSupport hρ_supp).norm.const_mul M) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
      refine .of_forall fun z ↦ ?_; by_cases hz : ρ z = 0; · simp [hz]
      have hez : |ε * z| ≤ R := by
        rw [abs_mul, abs_of_pos hε0]
        linarith [mul_le_mul hε1.le ((hC₀ z (subset_tsupport ρ
          (Function.mem_support.mpr hz))).trans (le_max_left C₀ 1)) (abs_nonneg z) zero_le_one]
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM (x - ε * z)
        ⟨by linarith [(abs_le.mp hez).2], by linarith [(abs_le.mp hez).1]⟩) (norm_nonneg _)
    · refine .of_forall fun z ↦ ((hH.continuousAt (x := x)).tendsto.comp ?_).mul_const (ρ z)
      simpa [zero_mul, sub_zero] using (tendsto_const_nhds (x := x)).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const z)
  simpa [H, deltaPairingExact_def, integral_const_mul, hρ_int] using h_dom
/-- Literal `(4.11)` smooth mollified Dirac-delta pairing with `f̄` inside the `x`-derivatives:
`-σ t ∫ q(x - y) ∂_x[ρ_ε(x - y) f̄(x)] dy + s t ∫ q(x - y) ∂_x^2[ρ_ε(x - y) f̄(x)] dy`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def deltaPairingMollifiedLiteral (ρ : ℝ → ℝ) (ε σ s t : ℝ)
    (q fbar : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-σ * t * ∫ y : ℝ, q (x - y) * deriv (fun x' ↦ mollifierScale ρ ε (x' - y) * fbar x') x) +
    s * t * ∫ y : ℝ, q (x - y) *
      iteratedDeriv 2 (fun x' ↦ mollifierScale ρ ε (x' - y) * fbar x') x
/-- Unfolding lemma for `deltaPairingMollifiedLiteral`. -/
theorem deltaPairingMollifiedLiteral_def (ρ : ℝ → ℝ) (ε σ s t : ℝ) (q fbar : ℝ → ℝ) (x : ℝ) :
    deltaPairingMollifiedLiteral ρ ε σ s t q fbar x =
      (-σ * t * ∫ y : ℝ,
          q (x - y) * deriv (fun x' ↦ mollifierScale ρ ε (x' - y) * fbar x') x) +
        s * t * ∫ y : ℝ, q (x - y) *
          iteratedDeriv 2 (fun x' ↦ mollifierScale ρ ε (x' - y) * fbar x') x := rfl
private theorem mollifier_q_pairing_tendsto {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_int : ∫ z : ℝ, ρ z = 1)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (x : ℝ) (m : ℕ) (hm : m ≤ 2) :
    Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, q (x - y) *
      iteratedDeriv m (fun x' ↦ mollifierScale ρ ε (x' - y)) x) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ m * iteratedDeriv m q 0)) := by
  have hqm : Continuous (iteratedDeriv m q) :=
    hq.continuous_iteratedDeriv m (by exact_mod_cast hm)
  have h_eq : ∀ᶠ ε in 𝓝[>] 0, ∫ y : ℝ, q (x - y) *
      iteratedDeriv m (fun x' ↦ mollifierScale ρ ε (x' - y)) x =
      (-1 : ℝ) ^ m * ∫ z : ℝ, iteratedDeriv m q (ε * z) * ρ z := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let μ := mollifierScale ρ ε
    have hμc : ContDiff ℝ 2 μ := contDiff_const.mul (hρ.comp (contDiff_id.div_const ε))
    obtain ⟨q0c, q1c, q2c, qd0, qd1⟩ := contDiff2_pack hq
    obtain ⟨u0c, u1c, u2c, ud0, ud1⟩ := contDiff2_pack hμc
    have hμ_supp : HasCompactSupport μ := by
      have h0 : HasCompactSupport fun u ↦ ρ (u / ε) := by
        rw [show (fun u ↦ ρ (u / ε)) = ρ ∘ ⇑(Homeomorph.mulLeft₀ ε⁻¹ (inv_ne_zero hε.ne')) from
          funext fun u ↦ by simp [div_eq_mul_inv, mul_comm]]
        exact hρ_supp.comp_homeomorph (Homeomorph.mulLeft₀ ε⁻¹ (inv_ne_zero hε.ne'))
      exact h0.mul_left
    have hi {a b : ℝ → ℝ} (ca : Continuous a) (cb : Continuous b) (hb : HasCompactSupport b) :
        Integrable (a * b) volume := (ca.mul cb).integrable_of_hasCompactSupport hb.mul_left
    have hibp {a a' b b' : ℝ → ℝ} (da : ∀ u, HasDerivAt a (a' u) u)
        (db : ∀ u, HasDerivAt b (b' u) u) :=
      integral_mul_deriv_eq_deriv_mul_of_integrable (fun u _ ↦ da u) (fun u _ ↦ db u)
    have h_tr : ∫ y : ℝ, q (x - y) * iteratedDeriv m (fun x' ↦ μ (x' - y)) x =
        ∫ u : ℝ, q u * iteratedDeriv m μ u := by
      have heq : (fun y ↦ q (x - y) * iteratedDeriv m (fun x' ↦ μ (x' - y)) x) =
          fun y ↦ q (x - y) * iteratedDeriv m μ (x - y) := funext fun y ↦ by
        rw [iteratedDeriv_comp_sub_const m μ y]
      rw [heq]
      simpa [sub_sub_cancel] using
        integral_sub_left_eq_self (fun u ↦ q u * iteratedDeriv m μ u) volume x
    have h_ibp : ∫ u : ℝ, q u * iteratedDeriv m μ u =
        (-1 : ℝ) ^ m * ∫ u : ℝ, iteratedDeriv m q u * μ u := by
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm_cases with rfl | rfl | rfl
      · simp [iteratedDeriv_zero]
      · simp only [pow_one, neg_one_mul, iteratedDeriv_one]
        exact hibp qd0 ud0 (hi q0c u1c hμ_supp.deriv) (hi q1c u0c hμ_supp) (hi q0c u0c hμ_supp)
      · simp only [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]
        have hu2 : HasCompactSupport (iteratedDeriv 2 μ) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hμ_supp.deriv.deriv
        rw [hibp qd0 ud1 (hi q0c u2c hu2) (hi q1c u1c hμ_supp.deriv)
          (hi q0c u1c hμ_supp.deriv)]
        rw [hibp qd1 ud0 (hi q1c u1c hμ_supp.deriv) (hi q2c u0c hμ_supp) (hi q1c u0c hμ_supp)]
        rw [neg_neg]
    have h_sc := Measure.integral_comp_mul_left (fun u ↦ iteratedDeriv m q u * μ u) ε
    simp only [smul_eq_mul, abs_inv, abs_of_pos hε] at h_sc
    rw [show (fun z ↦ iteratedDeriv m q (ε * z) * μ (ε * z)) =
        fun z ↦ ε⁻¹ * (iteratedDeriv m q (ε * z) * ρ z) from funext fun z ↦ by
      dsimp [μ]; rw [mollifierScale_def, mul_div_cancel_left₀ z hε.ne']; ring,
      integral_const_mul] at h_sc
    rw [h_tr, h_ibp, (mul_left_cancel₀ (inv_ne_zero hε.ne') h_sc).symm]
  rw [tendsto_congr' h_eq]
  obtain ⟨C₀, hC₀⟩ := hρ_supp.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  simp only [id_eq, Real.norm_eq_abs] at hC₀; set R : ℝ := max C₀ 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hqm.continuousOn
  have h_dom : Tendsto (fun ε ↦ ∫ z : ℝ, iteratedDeriv m q (ε * z) * ρ z) (𝓝[>] 0)
      (𝓝 (∫ z : ℝ, iteratedDeriv m q 0 * ρ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ M * ‖ρ z‖)
      (.of_forall fun _ ↦ ((hqm.comp (continuous_const.mul continuous_id)).mul
        hρ.continuous).aestronglyMeasurable) ?_
      ((hρ.continuous.integrable_of_hasCompactSupport hρ_supp).norm.const_mul M) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
      refine .of_forall fun z ↦ ?_; by_cases hz : ρ z = 0; · simp [hz]
      have hez : |ε * z| ≤ R := by
        rw [abs_mul, abs_of_pos hε0]
        linarith [mul_le_mul hε1.le ((hC₀ z (subset_tsupport ρ
          (Function.mem_support.mpr hz))).trans (le_max_left C₀ 1)) (abs_nonneg z) zero_le_one]
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM (ε * z) (abs_le.mp hez)) (norm_nonneg _)
    · refine .of_forall fun z ↦ ((hqm.continuousAt (x := 0)).tendsto.comp ?_).mul_const (ρ z)
      simpa [zero_mul] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const z
  simpa [integral_const_mul, hρ_int] using h_dom.const_mul ((-1 : ℝ) ^ m)
/-- Convergence of the literal `(4.11)` mollified pairing (with `f̄` inside `∂_x` and `∂_x^2`)
to `deltaPairingExact` as `ε → 0⁺`. -/
theorem tendsto_deltaPairingMollifiedLiteral {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_int : ∫ z : ℝ, ρ z = 1)
    (σ s t : ℝ) {q fbar : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 fbar) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ deltaPairingMollifiedLiteral ρ ε σ s t q fbar x) (𝓝[>] 0)
      (𝓝 (deltaPairingExact σ s t q fbar x)) := by
  have hI0 := mollifier_q_pairing_tendsto hρ hρ_supp hρ_int hq x 0 (by norm_num)
  have hI1 := mollifier_q_pairing_tendsto hρ hρ_supp hρ_int hq x 1 (by norm_num)
  have hI2 := mollifier_q_pairing_tendsto hρ hρ_supp hρ_int hq x 2 (by norm_num)
  simp only [pow_zero, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, neg_one_mul,
    iteratedDeriv_zero, iteratedDeriv_one] at hI0 hI1 hI2
  have h_eq : ∀ᶠ ε in 𝓝[>] 0, deltaPairingMollifiedLiteral ρ ε σ s t q fbar x =
      -σ * t * (fbar x * (∫ y : ℝ, q (x - y) *
          deriv (fun x' ↦ mollifierScale ρ ε (x' - y)) x) +
        deriv fbar x * (∫ y : ℝ, q (x - y) * mollifierScale ρ ε (x - y))) +
      s * t * (fbar x * (∫ y : ℝ, q (x - y) *
          iteratedDeriv 2 (fun x' ↦ mollifierScale ρ ε (x' - y)) x) +
        2 * deriv fbar x * (∫ y : ℝ, q (x - y) *
          deriv (fun x' ↦ mollifierScale ρ ε (x' - y)) x) +
        iteratedDeriv 2 fbar x * (∫ y : ℝ, q (x - y) * mollifierScale ρ ε (x - y))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let μ := mollifierScale ρ ε
    have hμc : ContDiff ℝ 2 μ := contDiff_const.mul (hρ.comp (contDiff_id.div_const ε))
    have hi {k : ℕ} (hk : k ≤ 2) : Integrable (fun y : ℝ ↦
        q (x - y) * iteratedDeriv k (fun x' ↦ μ (x' - y)) x) := by
      have heq : (fun y : ℝ ↦ q (x - y) * iteratedDeriv k (fun x' ↦ μ (x' - y)) x) =
          fun y ↦ q (x - y) * iteratedDeriv k μ (x - y) := funext fun y ↦ by
        rw [iteratedDeriv_comp_sub_const k μ y]
      rw [heq]
      have hk_supp : HasCompactSupport (fun y : ℝ ↦ iteratedDeriv k μ (x - y)) := by
        have hμ_supp : HasCompactSupport μ := by
          have hs : HasCompactSupport fun u ↦ ρ (u / ε) := by
            rw [show (fun u ↦ ρ (u / ε)) =
                ρ ∘ ⇑(Homeomorph.mulLeft₀ ε⁻¹ (inv_ne_zero hε.ne')) from
              funext fun u ↦ by simp [div_eq_mul_inv, mul_comm]]
            exact hρ_supp.comp_homeomorph (Homeomorph.mulLeft₀ ε⁻¹ (inv_ne_zero hε.ne'))
          exact hs.mul_left
        have hkm : HasCompactSupport (iteratedDeriv k μ) := by
          have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · simpa [iteratedDeriv_zero] using hμ_supp
          · simpa [iteratedDeriv_one] using hμ_supp.deriv
          · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hμ_supp.deriv.deriv
        exact hkm.comp_homeomorph (Homeomorph.subLeft x)
      exact ((hq.continuous.comp (continuous_const.sub continuous_id)).mul
        ((hμc.continuous_iteratedDeriv k (by exact_mod_cast hk)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hk_supp.mul_left
    have hint0 : Integrable (fun y ↦ q (x - y) * μ (x - y)) := by
      simpa [iteratedDeriv_zero] using hi (k := 0) (by norm_num)
    have hint1 : Integrable (fun y ↦ q (x - y) * deriv (fun x' ↦ μ (x' - y)) x) := by
      simpa [iteratedDeriv_one] using hi (k := 1) (by norm_num)
    have hint2 : Integrable (fun y ↦ q (x - y) * iteratedDeriv 2 (fun x' ↦ μ (x' - y)) x) :=
      hi (k := 2) (by norm_num)
    have hd1 y : deriv (fun x' ↦ μ (x' - y) * fbar x') x =
        deriv (fun x' ↦ μ (x' - y)) x * fbar x + μ (x - y) * deriv fbar x := by
      have hμx : HasDerivAt (fun x' ↦ μ (x' - y)) (deriv (fun x' ↦ μ (x' - y)) x) x :=
        ((hμc.differentiable (by norm_num)).comp (differentiable_id.sub_const y)
          x).hasDerivAt
      exact (hμx.fun_mul ((hf.differentiable (by norm_num) x).hasDerivAt)).deriv
    have hd2 y : iteratedDeriv 2 (fun x' ↦ μ (x' - y) * fbar x') x =
        iteratedDeriv 2 (fun x' ↦ μ (x' - y)) x * fbar x +
          2 * deriv (fun x' ↦ μ (x' - y)) x * deriv fbar x +
          μ (x - y) * iteratedDeriv 2 fbar x := by
      change iteratedDeriv 2 ((fun x' ↦ μ (x' - y)) * fbar) x = _
      have hμ_at : ContDiffAt ℝ 2 (fun x' ↦ μ (x' - y)) x :=
        (hμc.comp (contDiff_id.sub contDiff_const)).contDiffAt
      rw [iteratedDeriv_mul (n := 2) hμ_at hf.contDiffAt]
      simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right, Nat.cast_ofNat,
        Nat.choose_self]
      norm_num
      simp only [sub_eq_neg_add]
      ring
    have hL1 : ∫ y : ℝ, q (x - y) * deriv (fun x' ↦ μ (x' - y) * fbar x') x =
        fbar x * (∫ y : ℝ, q (x - y) * deriv (fun x' ↦ μ (x' - y)) x) +
          deriv fbar x * (∫ y : ℝ, q (x - y) * μ (x - y)) := by
      rw [show (fun y ↦ q (x - y) * deriv (fun x' ↦ μ (x' - y) * fbar x') x) = fun y ↦
          fbar x * (q (x - y) * deriv (fun x' ↦ μ (x' - y)) x) +
            deriv fbar x * (q (x - y) * μ (x - y)) from funext fun y ↦ by rw [hd1 y]; ring,
        integral_add (hint1.const_mul _) (hint0.const_mul _),
        integral_const_mul, integral_const_mul]
    have hL2 : ∫ y : ℝ, q (x - y) * iteratedDeriv 2 (fun x' ↦ μ (x' - y) * fbar x') x =
        fbar x * (∫ y : ℝ, q (x - y) * iteratedDeriv 2 (fun x' ↦ μ (x' - y)) x) +
          2 * deriv fbar x * (∫ y : ℝ, q (x - y) * deriv (fun x' ↦ μ (x' - y)) x) +
          iteratedDeriv 2 fbar x * (∫ y : ℝ, q (x - y) * μ (x - y)) := by
      rw [show (fun y ↦ q (x - y) * iteratedDeriv 2 (fun x' ↦ μ (x' - y) * fbar x') x) =
          fun y ↦ fbar x * (q (x - y) * iteratedDeriv 2 (fun x' ↦ μ (x' - y)) x) +
            2 * deriv fbar x * (q (x - y) * deriv (fun x' ↦ μ (x' - y)) x) +
            iteratedDeriv 2 fbar x * (q (x - y) * μ (x - y)) from funext fun y ↦ by
          rw [hd2 y]; ring,
        integral_add ((hint2.const_mul _).fun_add (hint1.const_mul _)) (hint0.const_mul _),
        integral_add (hint2.const_mul _) (hint1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [deltaPairingMollifiedLiteral_def]; dsimp only [μ] at hL1 hL2; rw [hL1, hL2]
  rw [tendsto_congr' h_eq]
  have hlim := (((hI1.const_mul (fbar x)).add (hI0.const_mul (deriv fbar x))).const_mul
    (-σ * t)).add ((((hI2.const_mul (fbar x)).add (hI1.const_mul (2 * deriv fbar x))).add
      (hI0.const_mul (iteratedDeriv 2 fbar x))).const_mul (s * t))
  convert hlim using 2
  rw [deltaPairingExact_eq σ s t hq hf x]; ring
/-- Parameter `θ₁ = σ * s * q''(0)` from `(4.14)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def theta1 (σ s q2 : ℝ) : ℝ := σ * s * q2
/-- Unfolding lemma for `theta1`. -/
theorem theta1_def (σ s q2 : ℝ) : theta1 σ s q2 = σ * s * q2 := rfl
/-- Parameter `θ₂ = σ² * q(0) + s² * q''(0)` from `(4.14)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def theta2 (σ s q0 q2 : ℝ) : ℝ := σ ^ 2 * q0 + s ^ 2 * q2
/-- Unfolding lemma for `theta2`. -/
theorem theta2_def (σ s q0 q2 : ℝ) : theta2 σ s q0 q2 = σ ^ 2 * q0 + s ^ 2 * q2 := rfl
/-- Parameter `θ₃ = 2 * s * σ * q(0)` from `(4.14)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def theta3 (σ s q0 : ℝ) : ℝ := 2 * s * σ * q0
/-- Unfolding lemma for `theta3`. -/
theorem theta3_def (σ s q0 : ℝ) : theta3 σ s q0 = 2 * s * σ * q0 := rfl
/-- Parameter `θ₄ = s² * q(0)` from `(4.14)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def theta4 (s q0 : ℝ) : ℝ := s ^ 2 * q0
/-- Unfolding lemma for `theta4`. -/
theorem theta4_def (s q0 : ℝ) : theta4 s q0 = s ^ 2 * q0 := rfl
/-- Sign bounds from line 322 for a smooth correlator: `θ₁ ≤ 0`, `θ₃ ≥ 0`, `θ₄ ≥ 0`, and
`θ₂ = σ² q₀ - s² |q''₀|`, under the sharp condition `0 ≤ σ * s`. -/
theorem theta_signs_of_correlator {σ s q0 q2 : ℝ}
    (hσs : 0 ≤ σ * s) (hq0 : 0 ≤ q0) (hq2 : q2 ≤ 0) :
    theta1 σ s q2 ≤ 0 ∧ theta2 σ s q0 q2 = σ ^ 2 * q0 - s ^ 2 * |q2| ∧
      0 ≤ theta3 σ s q0 ∧ 0 ≤ theta4 s q0 :=
  ⟨by rw [theta1_def]; exact mul_nonpos_of_nonneg_of_nonpos hσs hq2,
   by rw [theta2_def, abs_of_nonpos hq2]; ring,
   by rw [theta3_def, show 2 * s * σ * q0 = 2 * (σ * s) * q0 by ring]; positivity,
   by rw [theta4_def]; positivity⟩
/-- A `C^2` correlator with a local maximum at `0` satisfies `q'(0) = 0` and `q''(0) ≤ 0`. -/
theorem correlator_deriv_zero_and_secondDeriv_nonpos {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hmax : IsLocalMax q 0) : deriv q 0 = 0 ∧ iteratedDeriv 2 q 0 ≤ 0 := by
  have hd0 : deriv q 0 = 0 := hmax.deriv_eq_zero
  refine ⟨hd0, by_contra fun hgt ↦ ?_⟩
  rw [not_le] at hgt
  have hd2 : HasDerivAt (deriv q) (iteratedDeriv 2 q 0) 0 := by
    rw [← iteratedDeriv_one]; exact hasDerivAt_iteratedDeriv_of_contDiff hq (m := 1) (by norm_num) 0
  have hslope : Tendsto (fun z : ℝ ↦ deriv q z / z) (𝓝[>] 0) (𝓝 (iteratedDeriv 2 q 0)) := by
    simpa [slope_def_field, hd0, div_eq_mul_inv, mul_comm] using hd2.tendsto_slope_zero_right
  have hpos_ev : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < deriv q z := by
    filter_upwards [hslope.eventually (lt_mem_nhds hgt), self_mem_nhdsWithin] with z hz hzp
    exact (div_pos_iff_of_pos_right hzp).mp hz
  have hmax_ev : ∀ᶠ z in 𝓝[>] (0 : ℝ), q z ≤ q 0 := nhdsWithin_le_nhds hmax
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hpos_ev.and hmax_ev))
  have hδ2 : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  have hcont : ContinuousOn q (Icc 0 (δ / 2)) := hq.continuous.continuousOn
  have hdiff : ∀ z ∈ Ioo (0 : ℝ) (δ / 2), DifferentiableAt ℝ q z := fun z _ ↦
    hq.differentiable (by norm_num) z
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope q (deriv q) (half_pos hδ) hcont
    (fun z hz ↦ (hdiff z hz).hasDerivAt)
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans (half_lt_self hδ)
  have hc_pos : 0 < deriv q c := (hδ_prop hc_dist hc.1).1
  have hq_le : q (δ / 2) ≤ q 0 := (hδ_prop hδ2 (half_pos hδ)).2
  have hq_div : (q (δ / 2) - q 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq_le) (by rw [sub_zero]; exact (half_pos hδ).le)
  linarith
/-- Sign bounds `(4.14)` derived directly from a smooth correlator `q` locally maximized at `0`. -/
theorem theta_signs_of_localMax_correlator {σ s : ℝ} (hσs : 0 ≤ σ * s) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q) (hq0 : 0 ≤ q 0) (hmax : IsLocalMax q 0) :
    theta1 σ s (iteratedDeriv 2 q 0) ≤ 0 ∧
      theta2 σ s (q 0) (iteratedDeriv 2 q 0) = σ ^ 2 * q 0 - s ^ 2 * |iteratedDeriv 2 q 0| ∧
      0 ≤ theta3 σ s (q 0) ∧ 0 ≤ theta4 s (q 0) :=
  theta_signs_of_correlator hσs hq0 (correlator_deriv_zero_and_secondDeriv_nonpos hq hmax).2
/-- Right-hand side of the averaged kinetic equation `(4.6)` with correlator `c(x, t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def averagedEvolutionRHS (k ν ζ σ s : ℝ) (γ : ℝ → ℝ)
    (fbar c : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  k * (x - γ t) * fbar x t - deriv (fun y : ℝ ↦ ν * fbar y t + σ * c y t) x +
    iteratedDeriv 2 (fun y : ℝ ↦ ζ * fbar y t + s * c y t) x
/-- Unfolding lemma for `averagedEvolutionRHS`. -/
theorem averagedEvolutionRHS_def (k ν ζ σ s : ℝ) (γ : ℝ → ℝ)
    (fbar c : ℝ → ℝ → ℝ) (x t : ℝ) :
    averagedEvolutionRHS k ν ζ σ s γ fbar c x t =
      k * (x - γ t) * fbar x t - deriv (fun y : ℝ ↦ ν * fbar y t + σ * c y t) x +
        iteratedDeriv 2 (fun y : ℝ ↦ ζ * fbar y t + s * c y t) x := rfl
/-- Substituting `(4.12)` with `q'(0) = 0` into `(4.6)` yields the 4th-order PDE RHS of
`(4.13)` and `(4.15)` with parameters `(4.14)`. -/
theorem averagedEvolution_eq_randomCoeffPDE_rhs (k ν ζ σ s : ℝ) (γ : ℝ → ℝ)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hq1 : deriv q 0 = 0)
    {fbar : ℝ → ℝ → ℝ} (hf : ∀ t : ℝ, ContDiff ℝ 4 (fun y : ℝ ↦ fbar y t)) (x t : ℝ) :
    averagedEvolutionRHS k ν ζ σ s γ fbar
        (fun y τ ↦ deltaPairingExact σ s τ q (fun z ↦ fbar z τ) y) x t =
      k * (x - γ t) * fbar x t -
        (ν + theta1 σ s (iteratedDeriv 2 q 0) * t) * deriv (fun y : ℝ ↦ fbar y t) x +
        (ζ + theta2 σ s (q 0) (iteratedDeriv 2 q 0) * t) *
          iteratedDeriv 2 (fun y : ℝ ↦ fbar y t) x -
        theta3 σ s (q 0) * t * iteratedDeriv 3 (fun y : ℝ ↦ fbar y t) x +
        theta4 s (q 0) * t * iteratedDeriv 4 (fun y : ℝ ↦ fbar y t) x := by
  let g y := fbar y t; let c y := deltaPairingExact σ s t q g y
  let hd (m : ℕ) (hm : m < 4) := hasDerivAt_iteratedDeriv_of_contDiff (hf t) hm
  obtain ⟨_, _, _, h0, h1⟩ := contDiff2_pack ((hf t).of_le (by norm_num))
  have hc_eq : c = fun y ↦ s * t * q 0 * iteratedDeriv 2 g y - σ * t * q 0 * deriv g y +
      s * t * iteratedDeriv 2 q 0 * g y := funext fun y ↦ by
    dsimp [c]; rw [deltaPairingExact_eq σ s t hq ((hf t).of_le (by norm_num)) y, hq1]; ring
  have hc1 y : HasDerivAt c (s * t * q 0 * iteratedDeriv 3 g y - σ * t * q 0 *
      iteratedDeriv 2 g y + s * t * iteratedDeriv 2 q 0 * deriv g y) y := by
    rw [hc_eq]; exact (((hd 2 (by norm_num) y).const_mul _).fun_sub
      ((h1 y).const_mul _)).fun_add ((h0 y).const_mul _)
  have hc2 : HasDerivAt (deriv c) (s * t * q 0 * iteratedDeriv 4 g x - σ * t * q 0 *
      iteratedDeriv 3 g x + s * t * iteratedDeriv 2 q 0 * iteratedDeriv 2 g x) x := by
    rw [show deriv c = _ from funext fun y ↦ (hc1 y).deriv]
    exact (((hd 3 (by norm_num) x).const_mul _).fun_sub
      ((hd 2 (by norm_num) x).const_mul _)).fun_add ((h1 x).const_mul _)
  have hd2 : iteratedDeriv 2 (fun y ↦ ζ * g y + s * c y) x =
      deriv (fun y ↦ ζ * deriv g y + s * deriv c y) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; congr 1; ext y
    exact (((h0 y).const_mul ζ).fun_add ((hc1 y).differentiableAt.hasDerivAt.const_mul s)).deriv
  rw [averagedEvolutionRHS_def]
  change k * (x - γ t) * g x - deriv (fun y ↦ ν * g y + σ * c y) x +
    iteratedDeriv 2 (fun y ↦ ζ * g y + s * c y) x = _
  rw [(((h0 x).const_mul ν).fun_add ((hc1 x).const_mul σ)).deriv, hd2,
    (((h1 x).const_mul ζ).fun_add (hc2.const_mul s)).deriv, theta1_def, theta2_def,
    theta3_def, theta4_def]; ring

end DiracDeltaPairingAndPDE

end Papers.arxiv_2501_01795
