module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14177.CarrierGreenspan
public import Papers.arxiv_2510_14177.FourierBesselShoreline
public import Papers.arxiv_2510_14177.TransferIdentity

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# First-Order Linearized Hodograph System

This module establishes the integrated modal oscillator identity, repeated integration-by-parts
spectral summability for $C^4$ and $C^5$ boundary data, and the first-order linearized hodograph
system on $(0, \sigma_L) \times \mathbb{R}$ for `arXiv:2510.14177v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14177.deriv_modalCoeff_add_freq_mul_modalIntCoeff`: integrated modal ODE
  identity $c_{k + 1}'(\tau) + a_{k + 1} d_{k + 1}(\tau) = b_{k + 1} \psi_b'(\tau)$.
* `Papers.arxiv_2510_14177.summable_besselRoot_mul_abs_deriv_modalCoeff`,
  `Papers.arxiv_2510_14177.summable_besselRoot_mul_abs_iteratedDeriv_two_modalCoeff`:
  repeated integration-by-parts decay and spectral summability for $C^4$ and $C^5$ boundary data.
* `Papers.arxiv_2510_14177.hodographPhi_add_deriv_buoyPsi_eq` and
  `Papers.arxiv_2510_14177.solvesHodographSystemOn_hodograph` (via
  `deriv_hodographPsi_add_sigma_mul_deriv_hodographPhi_add_hodographPhi_eq_zero`):
  first-order linearized hodograph system on $(0, \sigma_L) \times \mathbb{R}$.

## Source correspondence

* `arXiv:2510.14177v2`, Section 2 (`\label{linearsys-pre}`, `main.tex:188-267`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff

namespace Papers.arxiv_2510_14177

/-! ### 1. Modal ODE Integral Identity and Higher-Order Integration by Parts -/

/-- Integrated modal oscillator identity
$c_{k + 1}'(\tau) + a_{k + 1} d_{k + 1}(\tau) = b_{k + 1} \psi_b'(\tau)$
for $\sigma_L > 0$, $\psi_b \in C^2(\mathbb{R})$, and $\psi_b'(0) = 0$. -/
theorem deriv_modalCoeff_add_freq_mul_modalIntCoeff {σ_L : ℝ} (hσ : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b) (hdψ0 : deriv ψ_b 0 = 0) (k : ℕ) (τ : ℝ) :
    deriv (modalCoeff σ_L ψ_b k) τ + shorelineFreq σ_L k * modalIntCoeff σ_L ψ_b k τ =
      shorelineWeight k * deriv ψ_b τ := by
  let G : ℝ → ℝ := fun t ↦
    deriv (modalCoeff σ_L ψ_b k) t + shorelineFreq σ_L k * modalIntCoeff σ_L ψ_b k t -
      shorelineWeight k * deriv ψ_b t
  have hc : ContDiff ℝ 2 (modalCoeff σ_L ψ_b k) := contDiff_modalCoeff hσ hψ k
  have hd_c1 : ∀ t : ℝ, HasDerivAt (deriv (modalCoeff σ_L ψ_b k))
      (iteratedDeriv 2 (modalCoeff σ_L ψ_b k) t) t := fun t ↦ by
    have hdiff : DifferentiableAt ℝ (deriv (modalCoeff σ_L ψ_b k)) t := by
      simpa [iteratedDeriv_one] using hc.differentiable_iteratedDeriv 1 (by norm_num) t
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
  have hd_int : ∀ t : ℝ, HasDerivAt (modalIntCoeff σ_L ψ_b k) (modalCoeff σ_L ψ_b k t) t :=
    fun t ↦ (intervalIntegral.integral_hasDerivAt_right
      (hc.continuous.intervalIntegrable 0 t)
      hc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuous.continuousAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ modalIntCoeff_def σ_L ψ_b k u)
  have hd_ψ1 : ∀ t : ℝ, HasDerivAt (deriv ψ_b) (iteratedDeriv 2 ψ_b t) t := fun t ↦ by
    have hdiff : DifferentiableAt ℝ (deriv ψ_b) t := by
      simpa [iteratedDeriv_one] using hψ.differentiable_iteratedDeriv 1 (by norm_num) t
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := fun t ↦ by
    refine (((hd_c1 t).add ((hd_int t).const_mul (shorelineFreq σ_L k))).sub
      ((hd_ψ1 t).const_mul (shorelineWeight k))).congr_deriv ?_
    have hode := modalCoeff_solves_ode_shorelineWeight hσ hψ k t
    linarith
  have hG0 : G 0 = 0 := by
    simp [G, deriv_modalCoeff_zero hσ hψ k, modalIntCoeff_zero, hdψ0]
  have hGτ : G τ = 0 :=
    (is_const_of_deriv_eq_zero (fun t ↦ (hG_deriv t).differentiableAt)
      (fun t ↦ (hG_deriv t).deriv) τ 0).trans hG0
  dsimp only [G] at hGτ
  linarith

private lemma duhamel_sin_ibp {μ : ℝ} (hμ : μ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * f ξ =
      (1 / μ) * (f τ - ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * deriv f ξ) := by
  let P : ℝ → ℝ := fun ξ ↦ (1 / μ) * Real.cos (μ * (τ - ξ)) * f ξ
  have hP_deriv : ∀ ξ ∈ uIcc (0 : ℝ) τ, HasDerivAt P
      (Real.sin (μ * (τ - ξ)) * f ξ + (1 / μ) * Real.cos (μ * (τ - ξ)) * deriv f ξ) ξ :=
    fun ξ _ ↦ by
      have hcos : HasDerivAt (fun u ↦ (1 / μ) * Real.cos (μ * (τ - u)))
          (Real.sin (μ * (τ - ξ))) ξ := by
        refine (((((hasDerivAt_id' ξ).const_sub τ).const_mul μ).cos).const_mul
          (1 / μ)).congr_deriv ?_
        field_simp [hμ]
      exact (hcos.mul (hf.differentiable one_ne_zero ξ).hasDerivAt).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun ξ ↦ Real.sin (μ * (τ - ξ)) * f ξ) volume 0 τ :=
    (by have := hf.continuous; fun_prop : Continuous _).intervalIntegrable 0 τ
  have hint2 : IntervalIntegrable
      (fun ξ ↦ (1 / μ) * Real.cos (μ * (τ - ξ)) * deriv f ξ) volume 0 τ :=
    (by have := hf.continuous_deriv le_rfl; fun_prop : Continuous _).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hconst : ∫ ξ in (0 : ℝ)..τ, (1 / μ) * Real.cos (μ * (τ - ξ)) * deriv f ξ =
      (1 / μ) * ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * deriv f ξ := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hconst, show P τ = (1 / μ) * f τ by simp [P], show P 0 = 0 by simp [P, hf0], sub_zero]
    at hftc
  linear_combination hftc

private lemma duhamel_cos_ibp {μ : ℝ} (hμ : μ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * f ξ =
      (1 / μ) * ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * deriv f ξ := by
  let P : ℝ → ℝ := fun ξ ↦ -(1 / μ) * Real.sin (μ * (τ - ξ)) * f ξ
  have hP_deriv : ∀ ξ ∈ uIcc (0 : ℝ) τ, HasDerivAt P
      (Real.cos (μ * (τ - ξ)) * f ξ - (1 / μ) * Real.sin (μ * (τ - ξ)) * deriv f ξ) ξ :=
    fun ξ _ ↦ by
      have hsin : HasDerivAt (fun u ↦ -(1 / μ) * Real.sin (μ * (τ - u)))
          (Real.cos (μ * (τ - ξ))) ξ := by
        refine (((((hasDerivAt_id' ξ).const_sub τ).const_mul μ).sin).const_mul
          (-(1 / μ))).congr_deriv ?_
        field_simp [hμ]
      exact (hsin.mul (hf.differentiable one_ne_zero ξ).hasDerivAt).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun ξ ↦ Real.cos (μ * (τ - ξ)) * f ξ) volume 0 τ :=
    (by have := hf.continuous; fun_prop : Continuous _).intervalIntegrable 0 τ
  have hint2 : IntervalIntegrable
      (fun ξ ↦ (1 / μ) * Real.sin (μ * (τ - ξ)) * deriv f ξ) volume 0 τ :=
    (by have := hf.continuous_deriv le_rfl; fun_prop : Continuous _).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hconst : ∫ ξ in (0 : ℝ)..τ, (1 / μ) * Real.sin (μ * (τ - ξ)) * deriv f ξ =
      (1 / μ) * ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * deriv f ξ := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hconst, show P τ = 0 by simp [P], show P 0 = 0 by simp [P, hf0], sub_zero] at hftc
  linear_combination hftc

private lemma contDiff_iteratedDeriv_one {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ 1 (iteratedDeriv m f) := by
  induction m generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ']
    exact ih (contDiff_succ_iff_deriv.mp (by simpa [Nat.cast_add, add_assoc] using hf)).2.2

private lemma deriv_iteratedDeriv_eq {m : ℕ} {f : ℝ → ℝ} :
    deriv (iteratedDeriv m f) = iteratedDeriv (m + 1) f := by
  ext x; rw [iteratedDeriv_succ]

private lemma modalCoeff_ibp_three {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) (k : ℕ) (τ : ℝ) :
    modalCoeff σ_L ψ_b k τ =
      (shorelineWeight k / shorelineFreq σ_L k) *
        (iteratedDeriv 2 ψ_b τ -
          ∫ ξ in (0 : ℝ)..τ,
            Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ) := by
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have h2 : ContDiff ℝ 1 (iteratedDeriv 2 ψ_b) := contDiff_iteratedDeriv_one (m := 2) hψ
  have h1 : modalCoeff σ_L ψ_b k τ = (shorelineWeight k / μ) *
      ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ :=
    modalCoeff_def _ _ _ _
  rw [h1, duhamel_sin_ibp hμ.ne' h2 hψ2 τ, deriv_iteratedDeriv_eq]
  have hsq : μ ^ 2 = shorelineFreq σ_L k := Real.sq_sqrt hfreq.le
  rw [← hsq]; field_simp [hμ.ne']

private lemma deriv_modalCoeff_ibp_four {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (hψ3 : iteratedDeriv 3 ψ_b 0 = 0) (k : ℕ) (τ : ℝ) :
    deriv (modalCoeff σ_L ψ_b k) τ =
      (shorelineWeight k / shorelineFreq σ_L k) *
        (iteratedDeriv 3 ψ_b τ -
          ∫ ξ in (0 : ℝ)..τ,
            Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ) := by
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have h2 : ContDiff ℝ 1 (iteratedDeriv 2 ψ_b) :=
    contDiff_iteratedDeriv_one (m := 2) (hψ.of_le (by norm_num))
  have h3 : ContDiff ℝ 1 (iteratedDeriv 3 ψ_b) := contDiff_iteratedDeriv_one (m := 3) hψ
  have h1 : deriv (modalCoeff σ_L ψ_b k) τ = shorelineWeight k *
      ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ :=
    deriv_modalCoeff hσ (hψ.of_le (by norm_num)) k τ
  rw [h1, duhamel_cos_ibp hμ.ne' h2 hψ2 τ, deriv_iteratedDeriv_eq,
    duhamel_sin_ibp hμ.ne' h3 hψ3 τ, deriv_iteratedDeriv_eq]
  have hsq : μ ^ 2 = shorelineFreq σ_L k := Real.sq_sqrt hfreq.le
  rw [← hsq]; field_simp [hμ.ne']

private lemma iteratedDeriv_two_modalCoeff_ibp_five {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 5 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (hψ3 : iteratedDeriv 3 ψ_b 0 = 0) (hψ4 : iteratedDeriv 4 ψ_b 0 = 0) (k : ℕ) (τ : ℝ) :
    iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ =
      (shorelineWeight k / shorelineFreq σ_L k) *
        (iteratedDeriv 4 ψ_b τ -
          ∫ ξ in (0 : ℝ)..τ,
            Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 5 ψ_b ξ) := by
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have h3 : ContDiff ℝ 1 (iteratedDeriv 3 ψ_b) :=
    contDiff_iteratedDeriv_one (m := 3) (hψ.of_le (by norm_num))
  have h4 : ContDiff ℝ 1 (iteratedDeriv 4 ψ_b) := contDiff_iteratedDeriv_one (m := 4) hψ
  have hode := modalCoeff_solves_ode_shorelineWeight hσ (hψ.of_le (by norm_num)) k τ
  have hmc : modalCoeff σ_L ψ_b k τ = (shorelineWeight k / shorelineFreq σ_L k) *
      (iteratedDeriv 2 ψ_b τ -
        ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ) :=
    modalCoeff_ibp_three hσ (hψ.of_le (by norm_num)) hψ2 k τ
  rw [hmc, duhamel_cos_ibp hμ.ne' h3 hψ3 τ, deriv_iteratedDeriv_eq,
    duhamel_sin_ibp hμ.ne' h4 hψ4 τ, deriv_iteratedDeriv_eq] at hode
  have hsq : μ ^ 2 = shorelineFreq σ_L k := Real.sq_sqrt hfreq.le
  have hmul : shorelineFreq σ_L k * ((shorelineWeight k / shorelineFreq σ_L k) *
      (iteratedDeriv 2 ψ_b τ - (1 / μ) * ((1 / μ) * (iteratedDeriv 4 ψ_b τ -
        ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 5 ψ_b ξ)))) =
      shorelineWeight k * iteratedDeriv 2 ψ_b τ -
        (shorelineWeight k / shorelineFreq σ_L k) * (iteratedDeriv 4 ψ_b τ -
          ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 5 ψ_b ξ) := by
    rw [← hsq]; field_simp [hμ.ne']
  linarith

private lemma exists_cos_ibp_bound {R : ℝ} (hR : 0 ≤ R) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : ℝ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |g τ - ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * h ξ| ≤ K := by
  obtain ⟨ξ0, _, hξ0⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith, hR⟩⟩ : (Icc (-R) R).Nonempty) hg.abs.continuousOn
  obtain ⟨ξ1, _, hξ1⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith, hR⟩⟩ : (Icc (-R) R).Nonempty) hh.abs.continuousOn
  set M₀ : ℝ := |g ξ0|
  set M₁ : ℝ := |h ξ1|
  refine ⟨M₀ + M₁ * R, add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hR),
    fun μ {τ} hτ ↦ ?_⟩
  have hint : ‖∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * h ξ‖ ≤ M₁ * |τ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    have hξ_Icc : ξ ∈ Icc (-R) R :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, hR⟩ hτ)) hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hξ1 hξ_Icc)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M₁)
  rw [Real.norm_eq_abs, sub_zero] at hint
  exact (abs_sub _ _).trans (add_le_add (hξ0 hτ)
    (hint.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (abs_nonneg _))))

private lemma exists_abs_modalCoeff_le_on_Icc {σ_L R : ℝ} (hσ : 0 < σ_L) (hR : 0 ≤ R)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |modalCoeff σ_L ψ_b k τ| ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * K := by
  obtain ⟨K, hK, hbd⟩ := exists_cos_ibp_bound hR
    ((hψ.of_le (by norm_num)).continuous_iteratedDeriv' 2) (hψ.continuous_iteratedDeriv' 3)
  refine ⟨K, hK, fun k {τ} hτ ↦ ?_⟩
  have hsf := shorelineFreq_pos hσ k
  rw [modalCoeff_ibp_three hσ hψ hψ2 k τ, abs_mul, abs_div, abs_of_pos hsf]
  exact mul_le_mul_of_nonneg_left (hbd _ hτ) (by positivity)

private lemma exists_abs_deriv_modalCoeff_le_on_Icc {σ_L R : ℝ} (hσ : 0 < σ_L) (hR : 0 ≤ R)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (hψ3 : iteratedDeriv 3 ψ_b 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |deriv (modalCoeff σ_L ψ_b k) τ| ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * K := by
  obtain ⟨K, hK, hbd⟩ := exists_cos_ibp_bound hR
    ((hψ.of_le (by norm_num)).continuous_iteratedDeriv' 3) (hψ.continuous_iteratedDeriv' 4)
  refine ⟨K, hK, fun k {τ} hτ ↦ ?_⟩
  have hsf := shorelineFreq_pos hσ k
  rw [deriv_modalCoeff_ibp_four hσ hψ hψ2 hψ3 k τ, abs_mul, abs_div, abs_of_pos hsf]
  exact mul_le_mul_of_nonneg_left (hbd _ hτ) (by positivity)

private lemma exists_abs_iteratedDeriv_two_modalCoeff_le_on_Icc {σ_L R : ℝ} (hσ : 0 < σ_L)
    (hR : 0 ≤ R) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 5 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (hψ3 : iteratedDeriv 3 ψ_b 0 = 0) (hψ4 : iteratedDeriv 4 ψ_b 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ| ≤
        (|shorelineWeight k| / shorelineFreq σ_L k) * K := by
  obtain ⟨K, hK, hbd⟩ := exists_cos_ibp_bound hR
    ((hψ.of_le (by norm_num)).continuous_iteratedDeriv' 4) (hψ.continuous_iteratedDeriv' 5)
  refine ⟨K, hK, fun k {τ} hτ ↦ ?_⟩
  have hsf := shorelineFreq_pos hσ k
  rw [iteratedDeriv_two_modalCoeff_ibp_five hσ hψ hψ2 hψ3 hψ4 k τ, abs_mul, abs_div,
    abs_of_pos hsf]
  exact mul_le_mul_of_nonneg_left (hbd _ hτ) (by positivity)

/-- Pointwise summability $\sum_{k = 0}^\infty j_{k + 1} |c_{k + 1}'(\tau)| < \infty$ for
$\sigma_L > 0$ and $\psi_b \in C^4(\mathbb{R})$ with $\psi_b''(0) = \psi_b'''(0) = 0$. -/
theorem summable_besselRoot_mul_abs_deriv_modalCoeff {σ_L : ℝ} (hσ : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (hψ3 : iteratedDeriv 3 ψ_b 0 = 0) (τ : ℝ) :
    Summable (fun k : ℕ ↦ besselRoot k * |deriv (modalCoeff σ_L ψ_b k) τ|) := by
  obtain ⟨K, _, hbd⟩ := exists_abs_deriv_modalCoeff_le_on_Icc hσ (abs_nonneg τ) hψ hψ2 hψ3
  refine ((summable_besselRoot_mul_abs_shorelineWeight_div_freq hσ).mul_left K).of_nonneg_of_le
    (fun k ↦ mul_nonneg (besselRoot_pos k).le (abs_nonneg _)) fun k ↦ ?_
  have hle := hbd k (abs_le.mp (le_rfl : |τ| ≤ |τ|))
  calc besselRoot k * |deriv (modalCoeff σ_L ψ_b k) τ|
      ≤ besselRoot k * ((|shorelineWeight k| / shorelineFreq σ_L k) * K) :=
        mul_le_mul_of_nonneg_left hle (besselRoot_pos k).le
    _ = K * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring

/-- Pointwise summability $\sum_{k = 0}^\infty j_{k + 1} |c_{k + 1}''(\tau)| < \infty$ for
$\sigma_L > 0$ and $\psi_b \in C^5(\mathbb{R})$ with
$\psi_b''(0) = \psi_b'''(0) = \psi_b^{(4)}(0) = 0$. -/
theorem summable_besselRoot_mul_abs_iteratedDeriv_two_modalCoeff {σ_L : ℝ} (hσ : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 5 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (hψ3 : iteratedDeriv 3 ψ_b 0 = 0) (hψ4 : iteratedDeriv 4 ψ_b 0 = 0) (τ : ℝ) :
    Summable (fun k : ℕ ↦ besselRoot k * |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ|) := by
  obtain ⟨K, _, hbd⟩ :=
    exists_abs_iteratedDeriv_two_modalCoeff_le_on_Icc hσ (abs_nonneg τ) hψ hψ2 hψ3 hψ4
  refine ((summable_besselRoot_mul_abs_shorelineWeight_div_freq hσ).mul_left K).of_nonneg_of_le
    (fun k ↦ mul_nonneg (besselRoot_pos k).le (abs_nonneg _)) fun k ↦ ?_
  have hle := hbd k (abs_le.mp (le_rfl : |τ| ≤ |τ|))
  calc besselRoot k * |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ|
      ≤ besselRoot k * ((|shorelineWeight k| / shorelineFreq σ_L k) * K) :=
        mul_le_mul_of_nonneg_left hle (besselRoot_pos k).le
    _ = K * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring

/-! ### 2. First-Order Hodograph System -/

private lemma abs_deriv_modalCoeff_le_sqrt_of_c3 {σ_L R : ℝ} (hσ : 0 < σ_L) (hR : 0 ≤ R)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |deriv (modalCoeff σ_L ψ_b k) τ| ≤
        |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * K := by
  obtain ⟨ξ3, _, hξ3⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith, hR⟩⟩ : (Icc (-R) R).Nonempty)
    (hψ.continuous_iteratedDeriv' 3).abs.continuousOn
  set M₃ : ℝ := |iteratedDeriv 3 ψ_b ξ3|
  refine ⟨M₃ * R, mul_nonneg (abs_nonneg _) hR, fun k {τ} hτ ↦ ?_⟩
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have h2 : ContDiff ℝ 1 (iteratedDeriv 2 ψ_b) := contDiff_iteratedDeriv_one (m := 2) hψ
  rw [deriv_modalCoeff hσ (hψ.of_le (by norm_num)) k τ,
    duhamel_cos_ibp hμ.ne' h2 hψ2 τ, deriv_iteratedDeriv_eq, abs_mul, abs_mul,
    abs_of_pos (one_div_pos.mpr hμ), abs_div, abs_of_pos hμ]
  have hint : ‖∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ‖ ≤
      M₃ * |τ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    have hξ_Icc : ξ ∈ Icc (-R) R :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, hR⟩ hτ)) hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (hξ3 hξ_Icc)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M₃)
  rw [Real.norm_eq_abs, sub_zero] at hint
  have hle_int : |∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ| ≤ M₃ * R :=
    hint.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (abs_nonneg _))
  calc |shorelineWeight k| * ((1 / μ) *
          |∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ|)
      ≤ |shorelineWeight k| * ((1 / μ) * (M₃ * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_int (by positivity)) (abs_nonneg _)
    _ = (|shorelineWeight k| / μ) * (M₃ * R) := by ring

private lemma abs_deriv_modalCoeff_div_freq_le_of_c3 {σ_L R : ℝ} (hσ : 0 < σ_L) (hR : 0 ≤ R)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |deriv (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k ≤
        (|shorelineWeight k| / shorelineFreq σ_L k) * K := by
  obtain ⟨K, hK, hbd⟩ := abs_deriv_modalCoeff_le_sqrt_of_c3 hσ hR hψ hψ2
  have hσ_sqrt : 0 < Real.sqrt σ_L := Real.sqrt_pos.mpr hσ
  have hr0 : 0 < besselRoot 0 := besselRoot_pos 0
  set C₀ : ℝ := 2 * Real.sqrt σ_L / besselRoot 0
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨K * C₀, mul_nonneg hK hC₀_pos.le, fun k {τ} hτ ↦ ?_⟩
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have hμ_ge : besselRoot 0 / (2 * Real.sqrt σ_L) ≤ μ := by
    dsimp only [μ]; rw [sqrt_shorelineFreq hσ]
    exact div_le_div_of_nonneg_right (strictMono_besselRoot.monotone (Nat.zero_le k))
      (by positivity)
  have hinv_le : 1 / μ ≤ C₀ :=
    (one_div_le_one_div_of_le (by positivity) hμ_ge).trans_eq (one_div_div _ _)
  have h1 := hbd k hτ
  rw [abs_div, abs_of_pos hμ] at h1
  calc |deriv (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k
      ≤ ((|shorelineWeight k| / μ) * K) / shorelineFreq σ_L k :=
        div_le_div_of_nonneg_right h1 hfreq.le
    _ = (|shorelineWeight k| / shorelineFreq σ_L k) * (K * (1 / μ)) := by ring
    _ ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * (K * C₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hK) (by positivity)

/-- Subtracting the Green's-function radial sum from `hodographPhi` yields the compensated series
$\varphi(\sigma, \tau) + \psi_b'(\tau) = \frac{1}{2 \sigma_L}\sqrt{\frac{\sigma_L}{\sigma}}
\sum_{k = 0}^\infty j_{k + 1} \bigl(-\frac{c_{k + 1}'(\tau)}{a_{k + 1}}\bigr)
J_1\bigl(j_{k + 1}\sqrt{\sigma / \sigma_L}\bigr)$ on $(0, \sigma_L] \times \mathbb{R}$. -/
theorem hodographPhi_add_deriv_buoyPsi_eq {σ_L σ : ℝ} (hσL : 0 < σ_L) (hσ : σ ∈ Ioc 0 σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hdψ0 : deriv ψ_b 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) (τ : ℝ) :
    hodographPhi σ_L ψ_b σ τ + deriv ψ_b τ =
      (1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
        ∑' k : ℕ,
          besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)) *
            Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L)) := by
  obtain ⟨K, hK, hbd⟩ := abs_deriv_modalCoeff_div_freq_le_of_c3 hσL (abs_nonneg τ) hψ hψ2
  set r := Real.sqrt (σ / σ_L)
  have hJ1 : ∀ k : ℕ, |Real.besselJ 1 (besselRoot k * r)| ≤ 1 := fun k ↦ by
    simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * r)
  have hsum1 : Summable (fun k : ℕ ↦
      deriv ψ_b τ * (besselRoot k * (shorelineWeight k / shorelineFreq σ_L k) *
        Real.besselJ 1 (besselRoot k * r))) := by
    refine Summable.mul_left _ (Summable.of_norm_bounded
      (summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL) fun k ↦ ?_)
    have hsf := shorelineFreq_pos hσL k
    have hrk := besselRoot_pos k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hrk, abs_of_pos hsf]
    calc besselRoot k * (|shorelineWeight k| / shorelineFreq σ_L k) *
            |Real.besselJ 1 (besselRoot k * r)|
        ≤ besselRoot k * (|shorelineWeight k| / shorelineFreq σ_L k) * 1 :=
          mul_le_mul_of_nonneg_left (hJ1 k) (by positivity)
      _ = besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k := by ring
  have hsum2 : Summable (fun k : ℕ ↦
      besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)) *
        Real.besselJ 1 (besselRoot k * r)) := by
    refine Summable.of_norm_bounded
      ((summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left K) fun k ↦ ?_
    have hsf := shorelineFreq_pos hσL k
    have hrk := besselRoot_pos k
    have hc' := hbd k (abs_le.mp (le_rfl : |τ| ≤ |τ|))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hrk, abs_of_pos hsf]
    calc besselRoot k * (|deriv (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k) *
            |Real.besselJ 1 (besselRoot k * r)|
        ≤ besselRoot k * ((|shorelineWeight k| / shorelineFreq σ_L k) * K) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc' hrk.le)
            (hJ1 k) (abs_nonneg _) (by positivity)
      _ = K * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring
  have hterm : ∀ k : ℕ,
      besselRoot k * modalIntCoeff σ_L ψ_b k τ * Real.besselJ 1 (besselRoot k * r) =
        deriv ψ_b τ * (besselRoot k * (shorelineWeight k / shorelineFreq σ_L k) *
          Real.besselJ 1 (besselRoot k * r)) +
        besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)) *
          Real.besselJ 1 (besselRoot k * r) := fun k ↦ by
    have hode := deriv_modalCoeff_add_freq_mul_modalIntCoeff hσL
      (hψ.of_le (by norm_num)) hdψ0 k τ
    have hsf := shorelineFreq_pos hσL k
    have hd_eq : modalIntCoeff σ_L ψ_b k τ =
        (shorelineWeight k / shorelineFreq σ_L k) * deriv ψ_b τ -
          deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k := by
      field_simp [hsf.ne']; linarith
    rw [hd_eq]; ring
  rw [hodographPhi_def]
  change (1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
      (∑' k : ℕ, besselRoot k * modalIntCoeff σ_L ψ_b k τ * Real.besselJ 1 (besselRoot k * r)) +
      deriv ψ_b τ =
    (1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
      (∑' k : ℕ, besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)) *
        Real.besselJ 1 (besselRoot k * r))
  simp_rw [hterm]
  rw [hsum1.tsum_add hsum2, tsum_mul_left, mul_add, ← mul_assoc,
    show 1 / (2 * σ_L) * Real.sqrt (σ_L / σ) * deriv ψ_b τ *
        ∑' x : ℕ, besselRoot x * (shorelineWeight x / shorelineFreq σ_L x) *
          Real.besselJ 1 (besselRoot x * r) =
      deriv ψ_b τ * ((1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
        ∑' x : ℕ, besselRoot x * (shorelineWeight x / shorelineFreq σ_L x) *
          Real.besselJ 1 (besselRoot x * r)) by ring,
    tsum_besselRoot_mul_shorelineWeight_div_freq_mul_besselJ_one hσL hσ]
  ring

/-- First-order hodograph equation
$\partial_\tau \psi + \sigma \partial_\sigma \varphi + \varphi = 0$
on $(0, \sigma_L) \times \mathbb{R}$ for $\sigma_L > 0$ and $\psi_b \in C^3(\mathbb{R})$ with
$\psi_b'(0) = \psi_b''(0) = 0$. -/
theorem deriv_hodographPsi_add_sigma_mul_deriv_hodographPhi_add_hodographPhi_eq_zero
    {σ_L σ : ℝ} (hσL : 0 < σ_L) (hσ : σ ∈ Ioo 0 σ_L) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b)
    (hdψ0 : deriv ψ_b 0 = 0) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) (τ : ℝ) :
    deriv (fun τ' ↦ hodographPsi σ_L ψ_b σ τ') τ +
        σ * deriv (fun σ' ↦ hodographPhi σ_L ψ_b σ' τ) σ +
        hodographPhi σ_L ψ_b σ τ = 0 := by
  have hψ_c2 : ContDiff ℝ 2 ψ_b := hψ.of_le (by norm_num)
  set R : ℝ := |τ| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨K₁, hK₁, hbd1⟩ := abs_deriv_modalCoeff_le_sqrt_of_c3 hσL hR_pos.le hψ hψ2
  obtain ⟨K₂, hK₂, hbd2⟩ := abs_deriv_modalCoeff_div_freq_le_of_c3 hσL hR_pos.le hψ hψ2
  have hτ_mem : τ ∈ Ioo (-R) R :=
    ⟨by dsimp only [R]; linarith [neg_abs_le τ], by dsimp only [R]; linarith [le_abs_self τ]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  set r : ℝ := Real.sqrt (σ / σ_L)
  have hd_psi : HasDerivAt (fun τ' ↦ hodographPsi σ_L ψ_b σ τ')
      ((∑' k : ℕ, deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r)) +
        deriv ψ_b τ) τ := by
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ ↦ K₁ * |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|)
      (g := fun k τ' ↦ modalCoeff σ_L ψ_b k τ' * Real.besselJ 0 (besselRoot k * r))
      (g' := fun k τ' ↦ deriv (modalCoeff σ_L ψ_b k) τ' * Real.besselJ 0 (besselRoot k * r))
      ((summable_abs_shorelineWeight_div_sqrt_freq hσL).mul_left K₁)
      isOpen_Ioo isPreconnected_Ioo
      (fun k τ' _ ↦
        ((contDiff_modalCoeff hσL hψ_c2 k).differentiable (by norm_num) τ').hasDerivAt.mul_const
          (Real.besselJ 0 (besselRoot k * r)))
      (fun k τ' hτ' ↦ by
        have hJ0 : |Real.besselJ 0 (besselRoot k * r)| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * r)
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbd1 k ⟨hτ'.1.le, hτ'.2.le⟩) hJ0 (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
      h0_mem (by simp) hτ_mem
    exact (htsum.add ((hψ.differentiable (by norm_num) τ).hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ' ↦ hodographPsi_def σ_L ψ_b σ τ')
  set σ₀ : ℝ := σ / 2
  have hσ₀_pos : 0 < σ₀ := half_pos hσ.1
  have hσ_mem : σ ∈ Ioo σ₀ σ_L := ⟨half_lt_self hσ.1, hσ.2⟩
  have hmid : (σ₀ + σ_L) / 2 ∈ Ioo σ₀ σ_L := by
    dsimp only [σ₀]; constructor <;> linarith [hσ.1, hσ.2]
  have htsum_σ : HasDerivAt
      (fun σ' : ℝ ↦ ∑' k : ℕ, (deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k) *
        ((besselRoot k * Real.sqrt (σ' / σ_L)) *
          Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))))
      (∑' k : ℕ, 2 * deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r)) σ := by
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ ↦ 2 * K₁ * |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|)
      (g := fun k σ' ↦ (deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k) *
        ((besselRoot k * Real.sqrt (σ' / σ_L)) *
          Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))))
      (g' := fun k σ' ↦ 2 * deriv (modalCoeff σ_L ψ_b k) τ *
        Real.besselJ 0 (besselRoot k * Real.sqrt (σ' / σ_L)))
      ((summable_abs_shorelineWeight_div_sqrt_freq hσL).mul_left (2 * K₁))
      isOpen_Ioo isPreconnected_Ioo
      (fun k σ' (hσ' : σ' ∈ Ioo σ₀ σ_L) ↦ by
        have hσ'_pos : 0 < σ' := hσ₀_pos.trans hσ'.1
        have hq_pos : 0 < σ' / σ_L := div_pos hσ'_pos hσL
        have hsq_ne : Real.sqrt (σ' / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        have harg : HasDerivAt (fun y : ℝ ↦ besselRoot k * Real.sqrt (y / σ_L))
            (besselRoot k * (1 / (2 * Real.sqrt (σ' / σ_L)) * (1 / σ_L))) σ' :=
          (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ'
            ((hasDerivAt_id' σ').div_const σ_L)).const_mul (besselRoot k)).congr_deriv
            (by simp [one_div])
        refine (((Real.hasDerivAt_mul_besselJ_one _).comp σ' harg).const_mul
          (deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)).congr_deriv ?_
        rw [shorelineFreq_def]
        field_simp [hσL.ne', hsq_ne, (besselRoot_pos k).ne']
        ring)
      (fun k σ' _ ↦ by
        have hJ0 : |Real.besselJ 0 (besselRoot k * Real.sqrt (σ' / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * Real.sqrt (σ' / σ_L))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left
          (hbd1 k (abs_le.mp (by dsimp only [R]; linarith : |τ| ≤ R))) zero_le_two)
          hJ0 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      hmid
      (by
        refine Summable.of_norm_bounded
          ((summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left K₂) fun k ↦ ?_
        have hsf := shorelineFreq_pos hσL k
        have hrk := besselRoot_pos k
        have hJ1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (((σ₀ + σ_L) / 2) / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 1
            (besselRoot k * Real.sqrt (((σ₀ + σ_L) / 2) / σ_L))
        have hrt_le : Real.sqrt (((σ₀ + σ_L) / 2) / σ_L) ≤ 1 :=
          Real.sqrt_le_one.mpr ((div_le_one hσL).mpr (by dsimp only [σ₀]; linarith [hσ.1, hσ.2]))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hsf,
          abs_of_pos hrk, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc (|deriv (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k) *
                (besselRoot k * Real.sqrt (((σ₀ + σ_L) / 2) / σ_L) *
                  |Real.besselJ 1 (besselRoot k * Real.sqrt (((σ₀ + σ_L) / 2) / σ_L))|)
            ≤ ((|shorelineWeight k| / shorelineFreq σ_L k) * K₂) *
                (besselRoot k * 1 * 1) :=
              mul_le_mul (hbd2 k (abs_le.mp (by dsimp only [R]; linarith : |τ| ≤ R)))
                (mul_le_mul (mul_le_mul_of_nonneg_left hrt_le hrk.le)
                  hJ1 (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = K₂ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring)
      hσ_mem
    exact htsum
  have hprod_eq : ∀ᶠ σ' in 𝓝 σ,
      σ' * hodographPhi σ_L ψ_b σ' τ =
        -σ' * deriv ψ_b τ - (1 / 2) *
          ∑' k : ℕ, (deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k) *
            ((besselRoot k * Real.sqrt (σ' / σ_L)) *
              Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))) := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with σ' hσ'
    rw [show σ' * hodographPhi σ_L ψ_b σ' τ =
      σ' * (hodographPhi σ_L ψ_b σ' τ + deriv ψ_b τ) - σ' * deriv ψ_b τ by ring,
      hodographPhi_add_deriv_buoyPsi_eq hσL ⟨hσ'.1, hσ'.2.le⟩ hψ hdψ0 hψ2 τ]
    have hsqrt_prod : σ' * ((1 / (2 * σ_L)) * Real.sqrt (σ_L / σ')) =
        (1 / 2) * Real.sqrt (σ' / σ_L) := by
      have h1 : Real.sqrt (σ_L / σ') = Real.sqrt σ_L / Real.sqrt σ' :=
        Real.sqrt_div hσL.le σ'
      have h2 : Real.sqrt (σ' / σ_L) = Real.sqrt σ' / Real.sqrt σ_L :=
        Real.sqrt_div hσ'.1.le σ_L
      have hs1 : Real.sqrt σ' ≠ 0 := (Real.sqrt_pos.mpr hσ'.1).ne'
      have hs2 : Real.sqrt σ_L ≠ 0 := (Real.sqrt_pos.mpr hσL).ne'
      have hsq : Real.sqrt σ' ^ 2 = σ' := Real.sq_sqrt hσ'.1.le
      have hsqL : Real.sqrt σ_L ^ 2 = σ_L := Real.sq_sqrt hσL.le
      rw [h1, h2]; field_simp [hσL.ne', hs1, hs2]; nlinarith
    have hterm_s : ∀ k : ℕ,
        Real.sqrt (σ' / σ_L) *
            (besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)) *
              Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))) =
          -((deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k) *
            ((besselRoot k * Real.sqrt (σ' / σ_L)) *
              Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L)))) := fun k ↦ by ring
    rw [← mul_assoc, hsqrt_prod, mul_assoc (1 / 2), ← tsum_mul_left]
    simp_rw [hterm_s, tsum_neg]
    ring
  have hd_prod : HasDerivAt (fun σ' ↦ σ' * hodographPhi σ_L ψ_b σ' τ)
      (-deriv ψ_b τ - ∑' k : ℕ, deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r))
      σ := by
    have hd_rhs : HasDerivAt
        (fun σ' : ℝ ↦ -σ' * deriv ψ_b τ - (1 / 2) *
          ∑' k : ℕ, (deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k) *
            ((besselRoot k * Real.sqrt (σ' / σ_L)) *
              Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))))
        (-deriv ψ_b τ -
          ∑' k : ℕ, deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r))
        σ := by
      refine (((hasDerivAt_id' σ).neg.mul_const (deriv ψ_b τ)).sub
        (htsum_σ.const_mul (1 / 2))).congr_deriv ?_
      have hsum_eq : (∑' k : ℕ,
        2 * deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r)) =
          2 * ∑' k : ℕ, deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r) := by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by ring
      rw [hsum_eq]; ring
    exact hd_rhs.congr_of_eventuallyEq hprod_eq
  have hdiff_phi : DifferentiableAt ℝ (fun σ' ↦ hodographPhi σ_L ψ_b σ' τ) σ := by
    have hdiv : (fun σ' ↦ hodographPhi σ_L ψ_b σ' τ) =ᶠ[𝓝 σ]
        fun σ' ↦ (σ' * hodographPhi σ_L ψ_b σ' τ) / σ' := by
      filter_upwards [Ioi_mem_nhds hσ.1] with σ' hσ'
      exact (mul_div_cancel_left₀ _ hσ'.ne').symm
    exact (hd_prod.differentiableAt.div differentiableAt_id hσ.1.ne').congr_of_eventuallyEq hdiv
  have hd_mul := (hasDerivAt_id' σ).mul hdiff_phi.hasDerivAt
  have hmul_eq : 1 * hodographPhi σ_L ψ_b σ τ + σ * deriv (fun σ' ↦ hodographPhi σ_L ψ_b σ' τ) σ =
      -deriv ψ_b τ - ∑' k : ℕ, deriv (modalCoeff σ_L ψ_b k) τ * Real.besselJ 0 (besselRoot k * r) :=
    hd_mul.unique hd_prod
  rw [hd_psi.deriv]
  linarith

private lemma differentiableAt_uncurry_of_partials {F : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {fx fy : ℝ × ℝ → ℝ}
    (hfx : ∀ p ∈ U, HasDerivAt (fun x ↦ F x p.2) (fx p) p.1)
    (hfy : ∀ p ∈ U, HasDerivAt (fun y ↦ F p.1 y) (fy p) p.2)
    (hfx_cont : ContinuousOn fx U) (hfy_cont : ContinuousOn fy U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    DifferentiableAt ℝ (Function.uncurry F) p := by
  rcases Metric.isOpen_iff.mp hU p hp with ⟨δ, hδ, hball⟩
  let L : ℝ × ℝ →L[ℝ] ℝ := fx p • ContinuousLinearMap.fst ℝ ℝ ℝ +
    fy p • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine HasFDerivAt.differentiableAt (f' := L) ?_
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases Metric.continuousOn_iff.mp hfx_cont p hp (ε / 3) hε3 with ⟨δ₁, hδ₁, h1⟩
  rcases Metric.continuousOn_iff.mp hfy_cont p hp (ε / 3) hε3 with ⟨δ₂, hδ₂, h2⟩
  refine Metric.eventually_nhds_iff.mpr ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂),
    fun q hq ↦ ?_⟩
  rcases eq_or_ne q p with rfl | hne
  · simp [hε]
  · have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hq_δ : dist q p < δ := lt_of_lt_of_le hq (min_le_left _ _)
    have hq_δ₁ : dist q p < δ₁ := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    have hq_δ₂ : dist q p < δ₂ := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
    have hdist_x : ∀ x ∈ uIcc p.1 q.1, dist (x, p.2) p ≤ dist q p := fun x hx ↦ by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq]
      refine le_trans ?_ (le_max_left _ _)
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total p.1 q.1 with hpq | hpq
      · rw [uIcc_of_le hpq] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hpq)]
        linarith [hx.2]
      · rw [uIcc_of_ge hpq] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hpq)]
        linarith [hx.1]
    have hdist_y : ∀ y ∈ uIcc p.2 q.2, dist (q.1, y) p ≤ dist q p := fun y hy ↦ by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total p.2 q.2 with hpq | hpq
      · rw [uIcc_of_le hpq] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hpq)]
        linarith [hy.2]
      · rw [uIcc_of_ge hpq] at hy
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hpq)]
        linarith [hy.1]
    have hmv1 : ‖(F q.1 p.2 - fx p * q.1) - (F p.1 p.2 - fx p * p.1)‖ ≤
        (ε / 3) * ‖q.1 - p.1‖ :=
      (convex_uIcc p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ F x p.2 - fx p * x)
        (f' := fun x ↦ fx (x, p.2) - fx p)
        (fun x hx ↦ (((hfx (x, p.2) (hball ((hdist_x x hx).trans_lt hq_δ))).sub
          ((hasDerivAt_id' x).const_mul (fx p))).congr_deriv (by ring)).hasDerivWithinAt)
        (fun x hx ↦ by
          have hd := h1 (x, p.2) (hball ((hdist_x x hx).trans_lt hq_δ))
            ((hdist_x x hx).trans_lt hq_δ₁)
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hd.le)
        left_mem_uIcc right_mem_uIcc
    have hmv2 : ‖(F q.1 q.2 - fy p * q.2) - (F q.1 p.2 - fy p * p.2)‖ ≤
        (ε / 3) * ‖q.2 - p.2‖ :=
      (convex_uIcc p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y ↦ F q.1 y - fy p * y)
        (f' := fun y ↦ fy (q.1, y) - fy p)
        (fun y hy ↦ (((hfy (q.1, y) (hball ((hdist_y y hy).trans_lt hq_δ))).sub
          ((hasDerivAt_id' y).const_mul (fy p))).congr_deriv (by ring)).hasDerivWithinAt)
        (fun y hy ↦ by
          have hd := h2 (q.1, y) (hball ((hdist_y y hy).trans_lt hq_δ))
            ((hdist_y y hy).trans_lt hq_δ₂)
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hd.le)
        left_mem_uIcc right_mem_uIcc
    have hdiff_eq : Function.uncurry F q - Function.uncurry F p - L (q - p) =
        ((F q.1 p.2 - fx p * q.1) - (F p.1 p.2 - fx p * p.1)) +
          ((F q.1 q.2 - fy p * q.2) - (F q.1 p.2 - fy p * p.2)) := by
      change F q.1 q.2 - F p.1 p.2 - L (q - p) = _
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hle1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
      simp [Prod.norm_def]
    have hle2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by
      simp [Prod.norm_def]
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hqp_pos.le) (norm_nonneg _)), hdiff_eq]
    calc ‖q - p‖⁻¹ * ‖((F q.1 p.2 - fx p * q.1) - (F p.1 p.2 - fx p * p.1)) +
            ((F q.1 q.2 - fy p * q.2) - (F q.1 p.2 - fy p * p.2))‖
        ≤ ‖q - p‖⁻¹ * ((ε / 3) * ‖q - p‖ + (ε / 3) * ‖q - p‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
            (hmv1.trans (mul_le_mul_of_nonneg_left hle1 hε3.le))
            (hmv2.trans (mul_le_mul_of_nonneg_left hle2 hε3.le)))) (inv_nonneg.mpr hqp_pos.le)
      _ = 2 * ε / 3 := by field_simp [hqp_pos.ne']; ring
      _ < ε := by linarith

private lemma differentiableOn_tsum_prod {A B : ℕ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hA : ∀ k, ContDiffOn ℝ 1 (A k) (Prod.fst '' U))
    (hB : ∀ k, ContDiffOn ℝ 1 (B k) (Prod.snd '' U))
    (hdom : ∀ q ∈ U, ∃ V ∈ 𝓝 q, ∃ u₀ u₁ u₂ : ℕ → ℝ,
      Summable u₀ ∧ Summable u₁ ∧ Summable u₂ ∧
      ∀ k, ∀ p ∈ V,
        |A k p.1 * B k p.2| ≤ u₀ k ∧
        |deriv (A k) p.1 * B k p.2| ≤ u₁ k ∧
        |A k p.1 * deriv (B k) p.2| ≤ u₂ k) :
    ∀ q ∈ U, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ∑' k : ℕ, A k p.1 * B k p.2) q := by
  let fx : ℝ × ℝ → ℝ := fun p ↦ ∑' k : ℕ, deriv (A k) p.1 * B k p.2
  let fy : ℝ × ℝ → ℝ := fun p ↦ ∑' k : ℕ, A k p.1 * deriv (B k) p.2
  have hfx_deriv : ∀ q ∈ U, HasDerivAt (fun x ↦ ∑' k : ℕ, A k x * B k q.2) (fx q) q.1 := by
    intro q hq
    obtain ⟨V, hV, u₀, u₁, _, hs₀, hs₁, _, hb⟩ := hdom q hq
    rcases mem_nhds_iff.mp hV with ⟨W, hWV, hW_open, hqW⟩
    rcases Metric.isOpen_iff.mp (hW_open.inter hU) q ⟨hqW, hq⟩ with ⟨r, hr, hball⟩
    have hI : Ioo (q.1 - r) (q.1 + r) ⊆ {x | (x, q.2) ∈ W ∩ U} := fun x hx ↦
      hball (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    refine hasDerivAt_tsum_of_isPreconnected (u := u₁)
      (g := fun k x ↦ A k x * B k q.2) (g' := fun k x ↦ deriv (A k) x * B k q.2)
      hs₁ isOpen_Ioo isPreconnected_Ioo
      (fun k x hx ↦ (((hA k).differentiableOn one_ne_zero).differentiableAt
        ((isOpenMap_fst U hU).mem_nhds ⟨(x, q.2), (hI hx).2, rfl⟩)).hasDerivAt.mul_const (B k q.2))
      (fun k x hx ↦ by rw [Real.norm_eq_abs]; exact (hb k (x, q.2) (hWV (hI hx).1)).2.1)
      (show q.1 ∈ Ioo (q.1 - r) (q.1 + r) by constructor <;> linarith)
      (Summable.of_norm_bounded hs₀ fun k ↦ by rw [Real.norm_eq_abs]; exact (hb k q (hWV hqW)).1)
      (show q.1 ∈ Ioo (q.1 - r) (q.1 + r) by constructor <;> linarith)
  have hfy_deriv : ∀ q ∈ U, HasDerivAt (fun y ↦ ∑' k : ℕ, A k q.1 * B k y) (fy q) q.2 := by
    intro q hq
    obtain ⟨V, hV, u₀, _, u₂, hs₀, _, hs₂, hb⟩ := hdom q hq
    rcases mem_nhds_iff.mp hV with ⟨W, hWV, hW_open, hqW⟩
    rcases Metric.isOpen_iff.mp (hW_open.inter hU) q ⟨hqW, hq⟩ with ⟨r, hr, hball⟩
    have hI : Ioo (q.2 - r) (q.2 + r) ⊆ {y | (q.1, y) ∈ W ∩ U} := fun y hy ↦
      hball (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    refine hasDerivAt_tsum_of_isPreconnected (u := u₂)
      (g := fun k y ↦ A k q.1 * B k y) (g' := fun k y ↦ A k q.1 * deriv (B k) y)
      hs₂ isOpen_Ioo isPreconnected_Ioo
      (fun k y hy ↦ (((hB k).differentiableOn one_ne_zero).differentiableAt
        ((isOpenMap_snd U hU).mem_nhds ⟨(q.1, y), (hI hy).2, rfl⟩)).hasDerivAt.const_mul (A k q.1))
      (fun k y hy ↦ by rw [Real.norm_eq_abs]; exact (hb k (q.1, y) (hWV (hI hy).1)).2.2)
      (show q.2 ∈ Ioo (q.2 - r) (q.2 + r) by constructor <;> linarith)
      (Summable.of_norm_bounded hs₀ fun k ↦ by rw [Real.norm_eq_abs]; exact (hb k q (hWV hqW)).1)
      (show q.2 ∈ Ioo (q.2 - r) (q.2 + r) by constructor <;> linarith)
  have hfx_cont : ContinuousOn fx U := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨q, hq⟩
    obtain ⟨V, hV, _, u₁, _, _, hs₁, _, hb⟩ := hdom q hq
    rcases mem_nhds_iff.mp hV with ⟨W, hWV, hW_open, hqW⟩
    have hcont_on : ContinuousOn fx (W ∩ U) := by
      refine continuousOn_tsum (fun k ↦ ?_) hs₁ fun k p hp ↦ ?_
      · have hdA : ContinuousOn (deriv (A k)) (Prod.fst '' U) :=
          (hA k).continuousOn_deriv_of_isOpen (isOpenMap_fst U hU) le_rfl
        exact (hdA.comp continuous_fst.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ W ∩ U) ↦ ⟨p, hp.2,
          rfl⟩)).mul
          ((hB k).continuousOn.comp continuous_snd.continuousOn
            (fun (p : ℝ × ℝ) (hp : p ∈ W ∩ U) ↦ ⟨p, hp.2, rfl⟩))
      · rw [Real.norm_eq_abs]; exact (hb k p (hWV hp.1)).2.1
    exact (hcont_on.continuousAt ((hW_open.inter hU).mem_nhds ⟨hqW, hq⟩)).comp
      continuous_subtype_val.continuousAt
  have hfy_cont : ContinuousOn fy U := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨q, hq⟩
    obtain ⟨V, hV, _, _, u₂, _, _, hs₂, hb⟩ := hdom q hq
    rcases mem_nhds_iff.mp hV with ⟨W, hWV, hW_open, hqW⟩
    have hcont_on : ContinuousOn fy (W ∩ U) := by
      refine continuousOn_tsum (fun k ↦ ?_) hs₂ fun k p hp ↦ ?_
      · have hdB : ContinuousOn (deriv (B k)) (Prod.snd '' U) :=
          (hB k).continuousOn_deriv_of_isOpen (isOpenMap_snd U hU) le_rfl
        exact ((hA k).continuousOn.comp continuous_fst.continuousOn
            (fun (p : ℝ × ℝ) (hp : p ∈ W ∩ U) ↦ ⟨p, hp.2, rfl⟩)).mul
          (hdB.comp continuous_snd.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ W ∩ U) ↦ ⟨p, hp.2, rfl⟩))
      · rw [Real.norm_eq_abs]; exact (hb k p (hWV hp.1)).2.2
    exact (hcont_on.continuousAt ((hW_open.inter hU).mem_nhds ⟨hqW, hq⟩)).comp
      continuous_subtype_val.continuousAt
  intro q hq
  exact differentiableAt_uncurry_of_partials (F := fun x y ↦ ∑' k : ℕ, A k x * B k y)
    hU hfx_deriv hfy_deriv hfx_cont hfy_cont hq

/-- Classical solution property for the first-order linearized hodograph system
$\partial_\tau \psi + \sigma \partial_\sigma \varphi + \varphi = 0$ and
$\partial_\tau \varphi + \partial_\sigma \psi = 0$ on $(0, \sigma_L) \times \mathbb{R}$
for $\sigma_L > 0$ and $\psi_b \in C^3(\mathbb{R})$ with $\psi_b'(0) = \psi_b''(0) = 0$. -/
theorem solvesHodographSystemOn_hodograph {σ_L : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hdψ0 : deriv ψ_b 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    SolvesHodographSystemOn (hodographPhi σ_L ψ_b) (hodographPsi σ_L ψ_b) (Ioo 0 σ_L ×ˢ univ) := by
  have hψ_c2 : ContDiff ℝ 2 ψ_b := hψ.of_le (by norm_num)
  have hU_open : IsOpen (Ioo 0 σ_L ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hfst_im : Prod.fst '' (Ioo 0 σ_L ×ˢ (univ : Set ℝ)) = Ioo 0 σ_L :=
    fst_image_prod _ univ_nonempty
  have hsnd_im : Prod.snd '' (Ioo 0 σ_L ×ˢ (univ : Set ℝ)) = univ :=
    snd_image_prod (s := Ioo 0 σ_L) ⟨σ_L / 2, half_pos hσL, half_lt_self hσL⟩ _
  have hcont0 : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_natCast 0
  have hcont1 : ContDiff ℝ ∞ (Real.besselJ 1) := by simpa using Real.contDiff_besselJ_natCast 1
  have hsqrt_c : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt (x / σ_L)) (Ioo 0 σ_L) :=
    fun x hx ↦ ((Real.contDiffAt_sqrt (div_pos hx.1 hσL).ne').comp x
      (contDiff_id.div_const σ_L).contDiffAt).contDiffWithinAt
  have hdiff_psi : ∀ q ∈ Ioo 0 σ_L ×ˢ (univ : Set ℝ),
      DifferentiableAt ℝ (Function.uncurry (hodographPsi σ_L ψ_b)) q := by
    have hsum := differentiableOn_tsum_prod hU_open
      (A := fun k x ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (x / σ_L)))
      (B := fun k y ↦ modalCoeff σ_L ψ_b k y)
      (fun k ↦ by
        rw [hfst_im]
        exact ((hcont0.comp (contDiff_const.mul contDiff_id)).comp_contDiffOn hsqrt_c).of_le
          (by norm_num))
      (fun k ↦ by
        rw [hsnd_im]
        exact ((contDiff_modalCoeff hσL hψ_c2 k).of_le (by norm_num)).contDiffOn)
      (fun ⟨σ, τ⟩ ⟨hσ, _⟩ ↦ by
        set R : ℝ := |τ| + 1
        have hR_pos : 0 < R := by positivity
        obtain ⟨K₀, hK₀, hbd0⟩ := exists_abs_modalCoeff_le_on_Icc hσL hR_pos.le hψ hψ2
        obtain ⟨K₁, hK₁, hbd1⟩ := abs_deriv_modalCoeff_le_sqrt_of_c3 hσL hR_pos.le hψ hψ2
        set σ₀ : ℝ := σ / 2
        have hσ₀_pos : 0 < σ₀ := half_pos hσ.1
        set Cσ : ℝ := 1 / (2 * σ_L * Real.sqrt (σ₀ / σ_L))
        have hCσ_pos : 0 < Cσ := by positivity
        refine ⟨Ioo σ₀ σ_L ×ˢ Ioo (-R) R,
          (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨half_lt_self hσ.1, hσ.2⟩,
            by dsimp only [R]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ]⟩,
          fun k ↦ K₀ * (|shorelineWeight k| / shorelineFreq σ_L k),
          fun k ↦ (Cσ * K₀) * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k),
          fun k ↦ K₁ * |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|,
          (summable_abs_shorelineWeight_div_freq hσL).mul_left K₀,
          (summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left (Cσ * K₀),
          (summable_abs_shorelineWeight_div_sqrt_freq hσL).mul_left K₁,
          fun k ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
        have hx_pos : 0 < x := hσ₀_pos.trans hx.1
        have hq_pos : 0 < x / σ_L := div_pos hx_pos hσL
        have hsq_ne : Real.sqrt (x / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        have hrk : 0 < besselRoot k := besselRoot_pos k
        have hJ0 : |Real.besselJ 0 (besselRoot k * Real.sqrt (x / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * Real.sqrt (x / σ_L))
        have hJ1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * Real.sqrt (x / σ_L))
        have hdA : deriv (fun z ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (z / σ_L))) x =
            -(besselRoot k * Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L))) /
              (2 * σ_L * Real.sqrt (x / σ_L)) := by
          have harg : HasDerivAt (fun z : ℝ ↦ besselRoot k * Real.sqrt (z / σ_L))
              (besselRoot k * (1 / (2 * Real.sqrt (x / σ_L)) * (1 / σ_L))) x :=
            (((Real.hasDerivAt_sqrt hq_pos.ne').comp x
              ((hasDerivAt_id' x).div_const σ_L)).const_mul (besselRoot k)).congr_deriv
              (by simp [one_div])
          refine ((Real.hasDerivAt_besselJ_zero _).comp x harg).deriv.trans ?_
          field_simp [hσL.ne', hsq_ne]
        have hinv_le : 1 / (2 * σ_L * Real.sqrt (x / σ_L)) ≤ Cσ :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx.1.le hσL.le)) (by positivity))
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_mul]
          exact (mul_le_mul hJ0 (hbd0 k ⟨hy.1.le, hy.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
            (by ring)
        · rw [hdA, abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos hrk,
            abs_of_pos (by positivity : 0 < 2 * σ_L * Real.sqrt (x / σ_L)), div_eq_mul_inv,
            ← one_div]
          calc besselRoot k * |Real.besselJ 1 _| * (1 / (2 * σ_L * Real.sqrt (x / σ_L))) *
                  |modalCoeff σ_L ψ_b k y|
              ≤ (besselRoot k * 1 * Cσ) * ((|shorelineWeight k| / shorelineFreq σ_L k) * K₀) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ1 hrk.le)
                  hinv_le (by positivity) (by positivity))
                  (hbd0 k ⟨hy.1.le, hy.2.le⟩) (abs_nonneg _) (by positivity)
            _ = (Cσ * K₀) * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring
        · rw [abs_mul]
          exact (mul_le_mul hJ0 (hbd1 k ⟨hy.1.le, hy.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
            (by ring))
    intro q hq
    have heq : Function.uncurry (hodographPsi σ_L ψ_b) =
        fun p : ℝ × ℝ ↦ (∑' k : ℕ, Real.besselJ 0 (besselRoot k * Real.sqrt (p.1 / σ_L)) *
          modalCoeff σ_L ψ_b k p.2) + ψ_b p.2 := by
      ext ⟨x, y⟩; simp [hodographPsi_def, mul_comm]
    rw [heq]
    exact (hsum q hq).add ((hψ.differentiable (by norm_num) q.2).comp q differentiableAt_snd)
  have hdiff_phi : ∀ q ∈ Ioo 0 σ_L ×ˢ (univ : Set ℝ),
      DifferentiableAt ℝ (Function.uncurry (hodographPhi σ_L ψ_b)) q := by
    have hsum := differentiableOn_tsum_prod hU_open
      (A := fun k x ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L)))
      (B := fun k y ↦ besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) y / shorelineFreq σ_L k)))
      (fun k ↦ by
        rw [hfst_im]
        exact ((hcont1.comp (contDiff_const.mul contDiff_id)).comp_contDiffOn hsqrt_c).of_le
          (by norm_num))
      (fun k ↦ by
        rw [hsnd_im]
        have hdc : ContDiff ℝ 1 (deriv (modalCoeff σ_L ψ_b k)) := by
          simpa [iteratedDeriv_one] using
            contDiff_iteratedDeriv_one (m := 1) (contDiff_modalCoeff hσL hψ_c2 k)
        exact (contDiff_const.mul ((hdc.div_const _).neg)).contDiffOn)
      (fun ⟨σ, τ⟩ ⟨hσ, _⟩ ↦ by
        set R : ℝ := |τ| + 1
        have hR_pos : 0 < R := by positivity
        obtain ⟨K₁, hK₁, hbd1⟩ := abs_deriv_modalCoeff_le_sqrt_of_c3 hσL hR_pos.le hψ hψ2
        obtain ⟨K₂, hK₂, hbd2⟩ := abs_deriv_modalCoeff_div_freq_le_of_c3 hσL hR_pos.le hψ hψ2
        obtain ⟨K₀, hK₀, hbd0⟩ := exists_abs_modalCoeff_le_on_Icc hσL hR_pos.le hψ hψ2
        obtain ⟨ξ2, _, hξ2⟩ := isCompact_Icc.exists_isMaxOn
          (⟨0, ⟨by linarith, hR_pos.le⟩⟩ : (Icc (-R) R).Nonempty)
          (hψ_c2.continuous_iteratedDeriv' 2).abs.continuousOn
        set M₂ : ℝ := |iteratedDeriv 2 ψ_b ξ2|
        set K₃ : ℝ := M₂ + K₀
        have hK₃ : 0 ≤ K₃ := add_nonneg (abs_nonneg _) hK₀
        set σ₀ : ℝ := σ / 2
        have hσ₀_pos : 0 < σ₀ := half_pos hσ.1
        set Cσ : ℝ := 1 / (2 * σ_L * Real.sqrt (σ₀ / σ_L))
        have hCσ_pos : 0 < Cσ := by positivity
        refine ⟨Ioo σ₀ σ_L ×ˢ Ioo (-R) R,
          (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨half_lt_self hσ.1, hσ.2⟩,
            by dsimp only [R]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ]⟩,
          fun k ↦ K₂ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k),
          fun k ↦ (2 * Cσ * K₁ * (4 * σ_L)) *
            |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|,
          fun k ↦ K₃ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k),
          (summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left K₂,
          (summable_abs_shorelineWeight_div_sqrt_freq hσL).mul_left (2 * Cσ * K₁ * (4 * σ_L)),
          (summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left K₃,
          fun k ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
        have hx_pos : 0 < x := hσ₀_pos.trans hx.1
        have hq_pos : 0 < x / σ_L := div_pos hx_pos hσL
        have hsq_ne : Real.sqrt (x / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        have hsf := shorelineFreq_pos hσL k
        have hrk := besselRoot_pos k
        have hJ1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * Real.sqrt (x / σ_L))
        have hdA : deriv (fun z ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (z / σ_L))) x =
            besselRoot k * (Real.besselJ 0 (besselRoot k * Real.sqrt (x / σ_L)) -
              Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L)) /
                (besselRoot k * Real.sqrt (x / σ_L))) /
              (2 * σ_L * Real.sqrt (x / σ_L)) := by
          have harg : HasDerivAt (fun z : ℝ ↦ besselRoot k * Real.sqrt (z / σ_L))
              (besselRoot k * (1 / (2 * Real.sqrt (x / σ_L)) * (1 / σ_L))) x :=
            (((Real.hasDerivAt_sqrt hq_pos.ne').comp x
              ((hasDerivAt_id' x).div_const σ_L)).const_mul (besselRoot k)).congr_deriv
              (by simp [one_div])
          have hJ1_d : HasDerivAt (Real.besselJ 1)
              (Real.besselJ 0 (besselRoot k * Real.sqrt (x / σ_L)) -
                Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L)) /
                  (besselRoot k * Real.sqrt (x / σ_L)))
              (besselRoot k * Real.sqrt (x / σ_L)) := by
            have hmul := Real.hasDerivAt_mul_besselJ_one (besselRoot k * Real.sqrt (x / σ_L))
            have hdiff1 : DifferentiableAt ℝ (Real.besselJ 1) (besselRoot k * Real.sqrt (x / σ_L))
              := hcont1.differentiable (by norm_num) _
            have hrel := ((hasDerivAt_id' _).mul hdiff1.hasDerivAt).unique hmul
            have hz_ne : besselRoot k * Real.sqrt (x / σ_L) ≠ 0 := mul_ne_zero hrk.ne' hsq_ne
            refine hdiff1.hasDerivAt.congr_deriv ?_
            field_simp [hz_ne] at hrel ⊢; linarith
          refine (hJ1_d.comp x harg).deriv.trans ?_
          field_simp [hσL.ne', hsq_ne]
        have hdB : deriv (fun z ↦ besselRoot k *
            (-(deriv (modalCoeff σ_L ψ_b k) z / shorelineFreq σ_L k))) y =
            -(besselRoot k * (iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y / shorelineFreq σ_L k)) := by
          have hd2 : HasDerivAt (deriv (modalCoeff σ_L ψ_b k))
              (iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y) y := by
            have hdiff : DifferentiableAt ℝ (deriv (modalCoeff σ_L ψ_b k)) y := by
              simpa [iteratedDeriv_one] using
                (contDiff_modalCoeff hσL hψ_c2 k).differentiable_iteratedDeriv 1 (by norm_num) y
            simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
          exact (((hd2.div_const (shorelineFreq σ_L k)).neg).const_mul (besselRoot k)).deriv.trans
            (by ring)
        have hode_bd : |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y| / shorelineFreq σ_L k ≤
            (|shorelineWeight k| / shorelineFreq σ_L k) * K₃ := by
          have hode := modalCoeff_solves_ode_shorelineWeight hσL hψ_c2 k y
          have h1 : |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y| ≤
              |shorelineWeight k| * M₂ + shorelineFreq σ_L k * |modalCoeff σ_L ψ_b k y| := by
            have heq : iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y =
                shorelineWeight k * iteratedDeriv 2 ψ_b y -
                  shorelineFreq σ_L k * modalCoeff σ_L ψ_b k y := by linarith
            rw [heq]
            calc |shorelineWeight k * iteratedDeriv 2 ψ_b y -
                    shorelineFreq σ_L k * modalCoeff σ_L ψ_b k y|
                ≤ |shorelineWeight k * iteratedDeriv 2 ψ_b y| +
                    |shorelineFreq σ_L k * modalCoeff σ_L ψ_b k y| := abs_sub _ _
              _ ≤ |shorelineWeight k| * M₂ + shorelineFreq σ_L k * |modalCoeff σ_L ψ_b k y| := by
                  rw [abs_mul, abs_mul, abs_of_pos hsf]
                  exact add_le_add (mul_le_mul_of_nonneg_left (hξ2 ⟨hy.1.le,
                    hy.2.le⟩) (abs_nonneg _))
                    le_rfl
          have h2 : shorelineFreq σ_L k * |modalCoeff σ_L ψ_b k y| ≤ |shorelineWeight k| * K₀ := by
            have hm := hbd0 k ⟨hy.1.le, hy.2.le⟩
            rw [div_mul_eq_mul_div, le_div_iff₀ hsf] at hm
            linarith
          calc |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y| / shorelineFreq σ_L k
              ≤ (|shorelineWeight k| * (M₂ + K₀)) / shorelineFreq σ_L k :=
                div_le_div_of_nonneg_right (by linarith) hsf.le
            _ = (|shorelineWeight k| / shorelineFreq σ_L k) * K₃ := by dsimp only [K₃]; ring
        have hinv_le : 1 / (2 * σ_L * Real.sqrt (x / σ_L)) ≤ Cσ :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx.1.le hσL.le)) (by positivity))
        have hJ_diff : |Real.besselJ 0 (besselRoot k * Real.sqrt (x / σ_L)) -
            Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L)) /
              (besselRoot k * Real.sqrt (x / σ_L))| ≤ 2 := by
          have hz_pos : 0 < besselRoot k * Real.sqrt (x / σ_L) :=
            mul_pos hrk (Real.sqrt_pos.mpr hq_pos)
          have hJ0 : |Real.besselJ 0 (besselRoot k * Real.sqrt (x / σ_L))| ≤ 1 := by
            simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * Real.sqrt (x / σ_L))
          have hb1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L)) /
              (besselRoot k * Real.sqrt (x / σ_L))| ≤ 1 := by
            have hle := Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 1) hz_pos
            rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, Real.rpow_one] at hle
            rw [abs_div, abs_of_pos hz_pos, div_le_one hz_pos]; linarith
          exact (abs_sub _ _).trans (by linarith)
        have hsq_root : (besselRoot k) ^ 2 = 4 * σ_L * shorelineFreq σ_L k := by
          rw [shorelineFreq_def]; field_simp [hσL.ne']
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hrk, abs_of_pos hsf]
          calc |Real.besselJ 1 _| *
                  (besselRoot k * (|deriv (modalCoeff σ_L ψ_b k) y| / shorelineFreq σ_L k))
              ≤ 1 * (besselRoot k * ((|shorelineWeight k| / shorelineFreq σ_L k) * K₂)) :=
                mul_le_mul hJ1 (mul_le_mul_of_nonneg_left (hbd2 k ⟨hy.1.le, hy.2.le⟩) hrk.le)
                  (by positivity) zero_le_one
            _ = K₂ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring
        · rw [hdA, abs_mul, abs_div, abs_mul, abs_of_pos hrk,
            abs_of_pos (by positivity : 0 < 2 * σ_L * Real.sqrt (x / σ_L)),
            abs_mul, abs_neg, abs_div, abs_of_pos hrk, abs_of_pos hsf, div_eq_mul_inv, ← one_div]
          calc besselRoot k * |Real.besselJ 0 _ - Real.besselJ 1 _ / _| *
                  (1 / (2 * σ_L * Real.sqrt (x / σ_L))) *
                  (besselRoot k * (|deriv (modalCoeff σ_L ψ_b k) y| / shorelineFreq σ_L k))
              ≤ (besselRoot k * 2 * Cσ) *
                  (besselRoot k *
                    (|shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * K₁ /
                      shorelineFreq σ_L k)) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ_diff hrk.le)
                  hinv_le (by positivity) (by positivity))
                  (mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (hbd1 k ⟨hy.1.le, hy.2.le⟩) hsf.le) hrk.le)
                  (by positivity) (by positivity)
            _ = (2 * Cσ * K₁) * ((besselRoot k) ^ 2 / shorelineFreq σ_L k) *
                  |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| := by
                ring
            _ = (2 * Cσ * K₁ * (4 * σ_L)) *
                  |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| := by
                rw [hsq_root, mul_div_cancel_right₀ _ hsf.ne']
        · rw [hdB, abs_mul, abs_neg, abs_mul, abs_div, abs_of_pos hrk, abs_of_pos hsf]
          calc |Real.besselJ 1 _| *
                  (besselRoot k *
                    (|iteratedDeriv 2 (modalCoeff σ_L ψ_b k) y| / shorelineFreq σ_L k))
              ≤ 1 * (besselRoot k * ((|shorelineWeight k| / shorelineFreq σ_L k) * K₃)) :=
                mul_le_mul hJ1 (mul_le_mul_of_nonneg_left hode_bd hrk.le)
                  (by positivity) zero_le_one
            _ = K₃ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring)
    intro ⟨σ, τ⟩ hq
    have hev : Function.uncurry (hodographPhi σ_L ψ_b) =ᶠ[𝓝 (σ, τ)]
        fun p : ℝ × ℝ ↦ -deriv ψ_b p.2 + (1 / (2 * σ_L)) * Real.sqrt (σ_L / p.1) *
          ∑' k : ℕ, Real.besselJ 1 (besselRoot k * Real.sqrt (p.1 / σ_L)) *
            (besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) p.2 / shorelineFreq σ_L k))) := by
      filter_upwards [hU_open.mem_nhds hq] with ⟨x, y⟩ hp
      have h1 := hodographPhi_add_deriv_buoyPsi_eq hσL ⟨hp.1.1, hp.1.2.le⟩ hψ hdψ0 hψ2 y
      dsimp only at h1 ⊢
      simp only [Function.uncurry_apply_pair]
      have hcomm : (∑' k : ℕ, besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) y /
          shorelineFreq σ_L k)) * Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L))) =
          ∑' k : ℕ, Real.besselJ 1 (besselRoot k * Real.sqrt (x / σ_L)) *
            (besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) y / shorelineFreq σ_L k))) :=
        tsum_congr fun k ↦ by ring
      rw [hcomm] at h1
      linarith
    have hd_pre : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (1 / (2 * σ_L)) * Real.sqrt (σ_L / p.1))
        (σ, τ) := by
      have hf1 : DifferentiableAt ℝ (fun x : ℝ ↦ σ_L / x) σ :=
        ((differentiableAt_const (c := σ_L) (x := σ)).div (differentiableAt_id (𝕜 := ℝ))
          hq.1.1.ne').congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      have hsqrt_d : DifferentiableAt ℝ Real.sqrt (σ_L / σ) :=
        (Real.hasDerivAt_sqrt (div_pos hσL hq.1.1).ne').differentiableAt
      exact (((hsqrt_d.comp σ hf1).const_mul (1 / (2 * σ_L))).comp (σ, τ)
        differentiableAt_fst).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp)
    have hdψ_diff : DifferentiableAt ℝ (deriv ψ_b) τ := by
      simpa [iteratedDeriv_one] using hψ.differentiable_iteratedDeriv 1 (by norm_num) τ
    have hd_rhs := ((hdψ_diff.comp (σ, τ) differentiableAt_snd).neg).add
      (hd_pre.mul (hsum (σ, τ) hq))
    exact hd_rhs.congr_of_eventuallyEq (hev.trans (Eventually.of_forall fun p ↦ by simp))
  exact (solvesHodographSystemOn_def _ _ _).mpr ⟨fun q hq ↦ ⟨hdiff_phi q hq, hdiff_psi q hq⟩,
    fun σ τ ⟨hσ, _⟩ ↦ ⟨deriv_hodographPsi_add_sigma_mul_deriv_hodographPhi_add_hodographPhi_eq_zero
      hσL hσ hψ hdψ0 hψ2 τ,
    deriv_hodographPhi_add_deriv_hodographPsi_eq_zero hσL hσ.1 hψ hψ2 τ⟩⟩

end Papers.arxiv_2510_14177

end
