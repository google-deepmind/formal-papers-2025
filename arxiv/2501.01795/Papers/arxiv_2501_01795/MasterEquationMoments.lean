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

public import Papers.arxiv_2501_01795.MasterEquationInversion

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Master Equation Moments, Emergence of Autocatalysis, and Gaussian Example (Section 2)

Exact mean productivity `(2.13)-(2.15)`, dispersion `(2.16)-(2.20)`, asymptotic emergence and
flattening, and Gaussian transition-kernel specialization `(2.21)-(2.24)`, following Section 2 of
P. O. Mchedlov-Petrosyan and L. N. Davydov (`arXiv:2501.01795v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.meanProductivityFormula`: Exact mean productivity `(2.15)`.
* `Papers.arxiv_2501_01795.main_result_emergence_of_autocatalysis`:
  Emergence of positive mean productivity even when `f₀` is supported on `(-∞, x₀)` (`x₀ < 0`).
* `Papers.arxiv_2501_01795.dispersionFormula`: Exact dispersion `(2.18)-(2.20)` and growth.
* `Papers.arxiv_2501_01795.gaussianKernel`: Gaussian kernel `(2.21)-(2.24)` and `β → ∞` limit.

## Source correspondence

* Equations `(2.13)-(2.24)` in `main.tex` (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology

section MomentHelpers

private theorem two_pi_ne_zero_c : (2 * π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem I_mul_ofReal_mul (a b : ℝ) : I * ((a * b : ℝ) : ℂ) = I * a * b := by
  push_cast; ring

private theorem exists_pos_setIntegral_of_iUnion {g : ℝ → ℝ} {s : ℕ → Set ℝ} {S : Set ℝ}
    (hg_nn : ∀ z : ℝ, 0 ≤ g z) (hg_int : Integrable g) (hs : ∀ n, MeasurableSet (s n))
    (hS : MeasurableSet S) (hsub : S ⊆ ⋃ n, s n) (hg_pos : 0 < ∫ z in S, g z) :
    ∃ n : ℕ, 0 < ∫ z in s n, g z := by
  by_contra hcon; push Not at hcon
  have hae : ∀ n : ℕ, ∀ᵐ z ∂volume, z ∈ s n → g z = 0 := fun n ↦
    (ae_restrict_iff' (hs n)).mp <| (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn)
      hg_int.integrableOn).mp (le_antisymm (hcon n) (setIntegral_nonneg (hs n) fun _ _ ↦ hg_nn _))
  have hi0 := setIntegral_congr_ae hS (by
    filter_upwards [ae_all_iff.mpr hae] with z hz hzS
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub hzS); exact hz n hn)
  simp only [integral_zero] at hi0; linarith

private theorem const_mul_setIntegral_le {w h : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hw0 : Integrable w) (hh : Integrable h) (hnn : ∀ z, 0 ≤ h z) {c : ℝ}
    (hle : ∀ z ∈ s, c * w z ≤ h z) : c * ∫ z in s, w z ≤ ∫ z, h z := by
  rw [← integral_const_mul]
  exact (setIntegral_mono_on (hw0.const_mul c).integrableOn hh.integrableOn hs hle).trans
    (setIntegral_le_integral (s := s) hh (ae_of_all _ hnn))

private theorem exists_pos_setIntegral_Ici_of_pos {g : ℝ → ℝ} (hg_nn : ∀ z : ℝ, 0 ≤ g z)
    (hg_int : Integrable g) (hg_pos : 0 < ∫ z in Ioi (0 : ℝ), g z) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < ∫ z in Ici δ, g z := by
  have hsub : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Ici (1 / ((n : ℝ) + 1)) := fun z hz ↦
    let ⟨n, hn⟩ := exists_nat_one_div_lt hz; mem_iUnion.mpr ⟨n, by simpa [one_div] using hn.le⟩
  obtain ⟨n, hn⟩ := exists_pos_setIntegral_of_iUnion hg_nn hg_int
    (fun _ ↦ measurableSet_Ici) measurableSet_Ioi hsub hg_pos
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

private theorem exists_pos_setIntegral_Ici_of_int_one {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z)
    (hf1 : ∫ z : ℝ, f₀ z = 1) (hf0 : Integrable f₀) :
    ∃ c : ℝ, 0 < ∫ z in Ici c, f₀ z := by
  have hsub : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, Ici (-(n : ℝ)) := fun z _ ↦
    let ⟨n, hn⟩ := exists_nat_ge (-z); mem_iUnion.mpr ⟨n, mem_Ici.mpr (by linarith)⟩
  obtain ⟨n, hn⟩ := exists_pos_setIntegral_of_iUnion hf_nn hf0 (fun _ ↦ measurableSet_Ici)
    MeasurableSet.univ hsub (by simp [hf1])
  exact ⟨-(n : ℝ), hn⟩

private theorem tendsto_sq_div_beta_atTop (c : ℝ) :
    Tendsto (fun β : ℝ ↦ (c / (2 * β)) ^ 2) atTop (𝓝 0) := by
  simpa using (((tendsto_inv_atTop_zero.const_mul (c / 2)).pow 2).congr fun β ↦ by ring)

end MomentHelpers

section MeanProductivityAndDispersion

/-- Exact mean productivity formula `(2.15)` at time `t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanProductivityFormula (k : ℝ) (w f₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  tiltedMoment f₀ 1 (k * t) + k⁻¹ * ((∫ z : ℝ, Real.exp (k * t * z) * w z) - ∫ z : ℝ, w z)

theorem meanProductivityFormula_def (k : ℝ) (w f₀ : ℝ → ℝ) (t : ℝ) :
    meanProductivityFormula k w f₀ t =
      tiltedMoment f₀ 1 (k * t) + k⁻¹ * ((∫ z : ℝ, Real.exp (k * t * z) * w z) - ∫ z : ℝ, w z) :=
  rfl

@[simp] theorem meanProductivityFormula_zero {k : ℝ} {w f₀ : ℝ → ℝ} (hf1 : ∫ z : ℝ, f₀ z = 1) :
    meanProductivityFormula k w f₀ 0 = meanProductivity f₀ := by
  rw [meanProductivityFormula_def, mul_zero, tiltedMoment_def, meanProductivity_def]; simp [hf1]

/-- Equation `(2.14)`: `∂_ω F(0, t) = (2π)⁻¹ ρ'(ikt) / ρ(ikt)`. -/
theorem deriv_masterFourierSol_zero {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (t : ℝ) :
    deriv (fun ω : ℂ ↦ masterFourierSol k w f₀ ω t) 0 =
      (2 * π : ℂ)⁻¹ * (deriv (masterRho k w f₀) (I * k * t) / masterRho k w f₀ (I * k * t)) := by
  have h1 : HasDerivAt (fun ω : ℂ ↦ masterRho k w f₀ (ω + I * k * t) /
        (2 * π * masterRho k w f₀ (I * k * t)))
      (deriv (masterRho k w f₀) (I * k * t) / (2 * π * masterRho k w f₀ (I * k * t))) 0 := by
    simpa using ((differentiable_masterRho (k := k) hw hf (0 + I * k * t)).hasDerivAt.comp 0
      ((hasDerivAt_id 0).add_const (I * k * t))).div_const _
  have hm := (h1.mul (by simpa using (hasDerivAt_integratingFactorW (k := k) hw 0).neg.cexp :
    HasDerivAt (fun ω : ℂ ↦ Complex.exp (-integratingFactorW k w ω)) 0 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun ω ↦ masterFourierSol_def k w f₀ ω t)
  rw [hm.deriv]; simp [div_eq_mul_inv]; ring

/-- Equation `(2.15)`: `2πi ∂_ω F(0, t) = meanProductivityFormula k w f₀ t`. -/
theorem two_pi_I_mul_deriv_masterFourierSol_zero {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ masterFourierSol k w f₀ ω t) 0 =
      ((meanProductivityFormula k w f₀ t : ℝ) : ℂ) := by
  have hF0_ne := fourierRep_I_mul_ne_zero hZ
  have hdiv : deriv (masterRho k w f₀) (I * k * t) / masterRho k w f₀ (I * k * t) =
      deriv (fourierRep f₀) (I * k * t) / fourierRep f₀ (I * k * t) +
        (2 * π / (I * k)) * (fourierRep w (I * k * t) - fourierRep w 0) := by
    rw [(hasDerivAt_masterRho (k := k) hw hf (I * k * t)).deriv, masterRho_def]
    field_simp [hF0_ne, Complex.exp_ne_zero _]
  have h1 : I * (deriv (fourierRep f₀) (I * k * t) / fourierRep f₀ (I * k * t)) =
      ((tiltedMoment f₀ 1 (k * t) : ℝ) : ℂ) := by
    have hn := I_mul_deriv_fourierRep_I_mul f₀ hf (k * t)
    have hd := two_pi_mul_fourierRep_I_mul f₀ (k * t); rw [I_mul_ofReal_mul] at hn hd
    simp only [tiltedMoment_def, pow_one]; push_cast; rw [← hn, ← hd]
    field_simp [two_pi_ne_zero_c, hF0_ne]
  have h2 : I * ((2 * π / (I * k)) * (fourierRep w (I * k * t) - fourierRep w 0)) =
      ((k⁻¹ * ((∫ z : ℝ, Real.exp (k * t * z) * w z) - ∫ z : ℝ, w z) : ℝ) : ℂ) := by
    have hw1 := two_pi_mul_fourierRep_I_mul w (k * t); rw [I_mul_ofReal_mul] at hw1
    have hw0 : (2 * π : ℂ) * fourierRep w 0 = ((∫ z : ℝ, w z : ℝ) : ℂ) := by
      rw [fourierRep_zero, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_c, one_mul]
    push_cast; rw [← hw1, ← hw0]
    field_simp [Complex.ofReal_ne_zero.mpr hk, Complex.I_ne_zero, two_pi_ne_zero_c]
  rw [deriv_masterFourierSol_zero hw hf t, show (2 * π * I : ℂ) * ((2 * π : ℂ)⁻¹ *
      (deriv (masterRho k w f₀) (I * k * t) / masterRho k w f₀ (I * k * t))) =
    I * (deriv (masterRho k w f₀) (I * k * t) / masterRho k w f₀ (I * k * t)) by
      field_simp [two_pi_ne_zero_c], hdiv, mul_add, h1, h2, meanProductivityFormula_def]
  push_cast; ring

/-- Mean productivity `(2.13)` of the recovered real solution equals `(2.15)`. -/
theorem meanProductivity_masterRealSol_eq {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0)
    (hF_int : Integrable (fun ω : ℝ ↦ masterFourierSol k w f₀ (ω : ℂ) t))
    (hf_int : Integrable (fun x : ℝ ↦ masterRealSol k w f₀ x t))
    (hxf_int : Integrable (fun x : ℝ ↦ x * masterRealSol k w f₀ x t)) :
    meanProductivity (fun x ↦ masterRealSol k w f₀ x t) = meanProductivityFormula k w f₀ t := by
  have heq := two_pi_I_mul_deriv_eq_integral_mul
    (differentiable_masterFourierSol hw hf t 0) hf_int hxf_int
    (fourierRep_masterRealSol hw hf hZ hF_int hf_int)
  rw [two_pi_I_mul_deriv_masterFourierSol_zero hk hw hf hZ] at heq
  rw [meanProductivity_def]; exact Complex.ofReal_injective heq.symm

/-- If `f₀ ≥ 0` vanishes on `[x₀, ∞)`, then every tilted mean `tiltedMoment f₀ 1 s ≤ x₀`. -/
theorem tiltedMoment_one_le_of_support_le {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z)
    (hf1 : ∫ z : ℝ, f₀ z = 1)
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {x₀ : ℝ}
    (hsupp : ∀ z : ℝ, x₀ ≤ z → f₀ z = 0) (s : ℝ) : tiltedMoment f₀ 1 s ≤ x₀ := by
  have hZ := integral_exp_mul_pos hf_nn hf1 hf s
  simp only [tiltedMoment_def, pow_one]; rw [div_le_iff₀ hZ, ← integral_const_mul]
  refine integral_mono (by simpa using integrable_pow_mul_exp_mul f₀ hf 1 s)
    ((hf s).const_mul x₀) fun z ↦ ?_
  by_cases hz : x₀ ≤ z
  · simp [hsupp z hz]
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (not_le.mp hz).le
      (mul_nonneg (Real.exp_pos _).le (hf_nn z))

/-- Under `0 < k`, `0 ≤ f₀`, `∫ f₀ = 1`, `0 ≤ w`, and `0 < ∫_{Ioi 0} w`,
`meanProductivityFormula k w f₀ t → +∞` as `t → +∞`. -/
theorem tendsto_meanProductivityFormula_atTop {k : ℝ} (hk : 0 < k) {w f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf1 : ∫ z : ℝ, f₀ z = 1)
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (hw_nn : ∀ z : ℝ, 0 ≤ w z)
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hw_pos : 0 < ∫ z in Ioi (0 : ℝ), w z) :
    Tendsto (meanProductivityFormula k w f₀) atTop atTop := by
  obtain ⟨δ, hδ, hIδ⟩ := exists_pos_setIntegral_Ici_of_pos hw_nn (by simpa using hw 0) hw_pos
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    ((((((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos hk hδ))).atTop_mul_const
      hIδ).atTop_add (tendsto_const_nhds (x := -∫ z : ℝ, w z))).const_mul_atTop
      (inv_pos.mpr hk)).atTop_add (tendsto_const_nhds (x := tiltedMoment f₀ 1 0))))
  have hm1 := monotone_tiltedMoment_one hf_nn hf1 hf (mul_nonneg hk.le ht)
  have hle := const_mul_setIntegral_le measurableSet_Ici (by simpa using hw 0) (hw (k * t))
    (fun z ↦ mul_nonneg (Real.exp_pos _).le (hw_nn z)) (c := Real.exp (k * δ * t)) fun z hz ↦ by
      rw [show k * δ * t = k * t * δ by ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mem_Ici.mp hz) (mul_nonneg hk.le ht))) (hw_nn z)
  rw [meanProductivityFormula_def]; dsimp only [Function.comp_def, id_eq]
  linarith [hm1, mul_le_mul_of_nonneg_left (sub_le_sub_right hle (∫ z : ℝ, w z))
    (inv_pos.mpr hk).le]

/-- Main Result of Section 2 (line 122): even if `f₀` is supported strictly in `(-∞, x₀)` with
`x₀ < 0`, the initial mean productivity is negative, `meanProductivityFormula → +∞`, and
mean productivity becomes strictly positive for all sufficiently large times. -/
theorem main_result_emergence_of_autocatalysis {k : ℝ} (hk : 0 < k) {w f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf1 : ∫ z : ℝ, f₀ z = 1)
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {x₀ : ℝ} (hx₀ : x₀ < 0)
    (hsupp : ∀ z : ℝ, x₀ ≤ z → f₀ z = 0) (hw_nn : ∀ z : ℝ, 0 ≤ w z)
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hw_pos : 0 < ∫ z in Ioi (0 : ℝ), w z) :
    meanProductivityFormula k w f₀ 0 < 0 ∧
      Tendsto (meanProductivityFormula k w f₀) atTop atTop ∧
      ∃ T : ℝ, ∀ t ≥ T, 0 < meanProductivityFormula k w f₀ t := by
  have htend := tendsto_meanProductivityFormula_atTop hk hf_nn hf1 hf hw_nn hw hw_pos
  have h0 : meanProductivityFormula k w f₀ 0 < 0 := by
    rw [meanProductivityFormula_def, mul_zero]
    simpa using (tiltedMoment_one_le_of_support_le hf_nn hf1 hf hsupp 0).trans_lt hx₀
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually_gt_atTop 0)
  exact ⟨h0, htend, T, hT⟩

/-- Exact dispersion formula `(2.18)` at time `t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dispersionFormula (k : ℝ) (w f₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  tiltedVariance f₀ (k * t) +
    k⁻¹ * ((∫ z : ℝ, z * Real.exp (z * k * t) * w z) - ∫ z : ℝ, z * w z)

theorem dispersionFormula_def (k : ℝ) (w f₀ : ℝ → ℝ) (t : ℝ) :
    dispersionFormula k w f₀ t = tiltedVariance f₀ (k * t) +
      k⁻¹ * ((∫ z : ℝ, z * Real.exp (z * k * t) * w z) - ∫ z : ℝ, z * w z) := rfl

/-- Equation `(2.19)`: at `t = 0`, `dispersionFormula k w f₀ 0 = dispersion f₀`. -/
@[simp] theorem dispersionFormula_zero {k : ℝ} {w f₀ : ℝ → ℝ} (hf1 : ∫ z : ℝ, f₀ z = 1) :
    dispersionFormula k w f₀ 0 = dispersion f₀ := by
  rw [dispersionFormula_def, tiltedVariance_def, tiltedMoment_def, tiltedMoment_def,
    dispersion_def, secondMoment_def, meanProductivity_def]; simp [hf1]

/-- Equation `(2.16)`: second frequency derivative of `masterFourierSol` at `ω = 0`. -/
theorem neg_two_pi_mul_second_deriv_masterFourierSol_zero {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    -(2 * π : ℂ) * iteratedDeriv 2 (fun ω : ℂ ↦ masterFourierSol k w f₀ ω t) 0 =
      -(iteratedDeriv 2 (masterRho k w f₀) (I * k * t) / masterRho k w f₀ (I * k * t) +
        (k : ℂ)⁻¹ * ((∫ z : ℝ, z * w z : ℝ) : ℂ)) := by
  let ρ := masterRho k w f₀; let c : ℂ := 2 * π * ρ (I * k * t)
  have hρ_ne : ρ (I * k * t) ≠ 0 := masterRho_I_mul_ne_zero (k := k) (w := w) hZ
  have hρd := differentiable_masterRho (k := k) hw hf
  let A : ℂ → ℂ := fun ω ↦ ρ (ω + I * k * t) / c
  let E : ℂ → ℂ := fun ω ↦ Complex.exp (-integratingFactorW k w ω)
  let Φ' : ℂ → ℂ := fun ω ↦ (2 * π / (I * k)) * (fourierRep w ω - fourierRep w 0)
  have hA1 : ∀ ω, HasDerivAt A (deriv ρ (ω + I * k * t) / c) ω := fun ω ↦ by
    simpa using
      ((hρd (ω + I * k * t)).hasDerivAt.comp ω ((hasDerivAt_id ω).add_const _)).div_const c
  have hA2 : HasDerivAt (fun ω ↦ deriv ρ (ω + I * k * t) / c)
      (iteratedDeriv 2 ρ (I * k * t) / c) 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (((hρd.deriv (0 + I * k * t)).hasDerivAt.comp 0
        ((hasDerivAt_id 0).add_const (I * k * t))).div_const c)
  have hE1 : ∀ ω, HasDerivAt E (E ω * (-Φ' ω)) ω := fun ω ↦
    ((hasDerivAt_integratingFactorW (k := k) hw ω).neg.cexp).congr_deriv
      (by simp only [Pi.neg_apply, E, Φ'])
  have hE2 : HasDerivAt (fun ω ↦ E ω * (-Φ' ω))
      (-(2 * π / (I * k)) * deriv (fourierRep w) 0) 0 := by
    have hw0 := hasDerivAt_fourierRep w hw 0
    have hΦ : HasDerivAt Φ' ((2 * π / (I * k)) * deriv (fourierRep w) 0) 0 := by
      simpa [Φ', hw0.deriv] using (hw0.sub_const (fourierRep w 0)).const_mul (2 * π / (I * k))
    exact ((hE1 0).mul hΦ.neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by simp [E, Φ', integratingFactorW_zero])
  have hF2 : HasDerivAt (deriv (fun ω' : ℂ ↦ masterFourierSol k w f₀ ω' t))
      (iteratedDeriv 2 ρ (I * k * t) / c +
        A 0 * (-(2 * π / (I * k)) * deriv (fourierRep w) 0)) 0 := by
    rw [show deriv (fun ω' : ℂ ↦ masterFourierSol k w f₀ ω' t) =
      fun ω ↦ (deriv ρ (ω + I * k * t) / c) * E ω + A ω * (E ω * (-Φ' ω)) from funext fun ω ↦ by
        rw [show (fun ω' : ℂ ↦ masterFourierSol k w f₀ ω' t) = fun ω' ↦ A ω' * E ω' from
          funext fun ω' ↦ masterFourierSol_def ..]; exact ((hA1 ω).mul (hE1 ω)).deriv]
    exact ((hA2.mul (hE1 0)).add ((hA1 0).mul hE2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by simp [E, Φ', integratingFactorW_zero])
  have hEw : -(2 * π / (I * k)) * deriv (fourierRep w) 0 =
      (k : ℂ)⁻¹ * ((∫ z : ℝ, z * w z : ℝ) : ℂ) := by
    rw [← two_pi_I_mul_deriv_fourierRep_zero w hw]
    field_simp [Complex.ofReal_ne_zero.mpr hk, Complex.I_ne_zero, two_pi_ne_zero_c]
    rw [Complex.I_sq]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hF2.deriv, hEw]
  dsimp only [ρ] at hρ_ne; dsimp only [A, c, ρ]; rw [zero_add]; field_simp [two_pi_ne_zero_c, hρ_ne]

/-- Equations `(2.17)-(2.18)`: variance expressed via second and first frequency derivatives
of `masterFourierSol` at `ω = 0`. -/
theorem dispersionFormula_eq_fourier_deriv {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    -(2 * π : ℂ) * iteratedDeriv 2 (fun ω : ℂ ↦ masterFourierSol k w f₀ ω t) 0 -
        ((2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ masterFourierSol k w f₀ ω t) 0) ^ 2 =
      ((dispersionFormula k w f₀ t : ℝ) : ℂ) := by
  let y : ℂ := I * k * t; have hF0_ne : fourierRep f₀ y ≠ 0 := fourierRep_I_mul_ne_zero hZ
  have h1 := (hasDerivAt_masterRho (k := k) hw hf y).deriv
  have h2 := (hasDerivAt_deriv_masterRho (k := k) hw hf y).deriv
  rw [show deriv (deriv (masterRho k w f₀)) y = iteratedDeriv 2 (masterRho k w f₀) y by
    rw [iteratedDeriv_succ, iteratedDeriv_one]] at h2
  have h_log2 : -(iteratedDeriv 2 (masterRho k w f₀) y / masterRho k w f₀ y -
        (deriv (masterRho k w f₀) y / masterRho k w f₀ y) ^ 2) =
      -(iteratedDeriv 2 (fourierRep f₀) y / fourierRep f₀ y -
          (deriv (fourierRep f₀) y / fourierRep f₀ y) ^ 2) -
        (2 * π / (I * k)) * deriv (fourierRep w) y := by
    rw [h2, h1, masterRho_def]
    field_simp [hF0_ne, Complex.exp_ne_zero _, Complex.ofReal_ne_zero.mpr hk, Complex.I_ne_zero]
    ring
  have hm2 : -(iteratedDeriv 2 (fourierRep f₀) y / fourierRep f₀ y) =
      ((tiltedMoment f₀ 2 (k * t) : ℝ) : ℂ) := by
    have hn := neg_two_pi_mul_second_deriv_fourierRep_I_mul f₀ hf (k * t)
    have hd := two_pi_mul_fourierRep_I_mul f₀ (k * t); rw [I_mul_ofReal_mul] at hn hd
    rw [tiltedMoment_def]; push_cast; dsimp only [y]; rw [← hn, ← hd]
    field_simp [two_pi_ne_zero_c, hF0_ne]
  have hm1 : (deriv (fourierRep f₀) y / fourierRep f₀ y) ^ 2 =
      -((tiltedMoment f₀ 1 (k * t) : ℝ) : ℂ) ^ 2 := by
    have hn := I_mul_deriv_fourierRep_I_mul f₀ hf (k * t)
    have hd := two_pi_mul_fourierRep_I_mul f₀ (k * t); rw [I_mul_ofReal_mul] at hn hd
    simp only [tiltedMoment_def, pow_one]; push_cast; dsimp only [y]; rw [← hn, ← hd]
    field_simp [two_pi_ne_zero_c, hF0_ne]; rw [Complex.I_sq]; ring
  have hw1 : -(2 * π / (I * k)) * deriv (fourierRep w) y =
      (k : ℂ)⁻¹ * ((∫ z : ℝ, z * Real.exp (z * k * t) * w z : ℝ) : ℂ) := by
    have hn := I_mul_deriv_fourierRep_I_mul w hw (k * t); rw [I_mul_ofReal_mul] at hn
    dsimp only [y]
    rw [show (fun z : ℝ ↦ z * Real.exp (z * k * t) * w z) =
      fun z : ℝ ↦ z * Real.exp (k * t * z) * w z from
        funext fun z ↦ by rw [show z * k * t = k * t * z by ring], ← hn]
    field_simp [Complex.ofReal_ne_zero.mpr hk, Complex.I_ne_zero, two_pi_ne_zero_c]
    rw [Complex.I_sq]; ring
  have h1st : (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ masterFourierSol k w f₀ ω t) 0 =
      I * (deriv (masterRho k w f₀) y / masterRho k w f₀ y) := by
    rw [deriv_masterFourierSol_zero hw hf t]; dsimp only [y]; field_simp [two_pi_ne_zero_c]
  rw [neg_two_pi_mul_second_deriv_masterFourierSol_zero hk hw hf hZ, h1st, mul_pow, Complex.I_sq]
  have halg : -((iteratedDeriv 2 (masterRho k w f₀) (I * k * t) / masterRho k w f₀ (I * k * t)) +
        (k : ℂ)⁻¹ * ((∫ z : ℝ, z * w z : ℝ) : ℂ)) -
      (-1) * (deriv (masterRho k w f₀) y / masterRho k w f₀ y) ^ 2 =
      -(iteratedDeriv 2 (masterRho k w f₀) y / masterRho k w f₀ y -
        (deriv (masterRho k w f₀) y / masterRho k w f₀ y) ^ 2) -
        (k : ℂ)⁻¹ * ((∫ z : ℝ, z * w z : ℝ) : ℂ) := by dsimp only [y]; ring
  rw [halg, h_log2, show -(iteratedDeriv 2 (fourierRep f₀) y / fourierRep f₀ y -
        (deriv (fourierRep f₀) y / fourierRep f₀ y) ^ 2) -
      (2 * π / (I * k)) * deriv (fourierRep w) y - (k : ℂ)⁻¹ * ((∫ z : ℝ, z * w z : ℝ) : ℂ) =
      -(iteratedDeriv 2 (fourierRep f₀) y / fourierRep f₀ y) +
        (deriv (fourierRep f₀) y / fourierRep f₀ y) ^ 2 +
        (-(2 * π / (I * k)) * deriv (fourierRep w) y -
          (k : ℂ)⁻¹ * ((∫ z : ℝ, z * w z : ℝ) : ℂ)) by ring,
    hm2, hm1, hw1, dispersionFormula_def, tiltedVariance_def]; push_cast; ring

/-- Dispersion `(2.16)-(2.18)` of the recovered real solution equals `dispersionFormula`. -/
theorem dispersion_masterRealSol_eq {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0)
    (hF_int : Integrable (fun ω : ℝ ↦ masterFourierSol k w f₀ (ω : ℂ) t))
    (hf_int : Integrable (fun x : ℝ ↦ masterRealSol k w f₀ x t))
    (hxf_int : Integrable (fun x : ℝ ↦ x * masterRealSol k w f₀ x t))
    (hx2f_int : Integrable (fun x : ℝ ↦ x ^ 2 * masterRealSol k w f₀ x t)) :
    dispersion (fun x ↦ masterRealSol k w f₀ x t) = dispersionFormula k w f₀ t := by
  have hinv := fourierRep_masterRealSol hw hf hZ hF_int hf_int
  have heq1 := two_pi_I_mul_deriv_eq_integral_mul
    (differentiable_masterFourierSol hw hf t 0) hf_int hxf_int hinv
  have heq2 := neg_two_pi_mul_second_deriv_eq_integral_sq_mul
    (differentiable_masterFourierSol hw hf t) hf_int hxf_int hx2f_int hinv
  have hF := dispersionFormula_eq_fourier_deriv hk hw hf hZ
  rw [heq1, heq2, ← Complex.ofReal_pow, ← Complex.ofReal_sub] at hF
  rw [dispersion_def, secondMoment_def, meanProductivity_def]; exact Complex.ofReal_injective hF

/-- Equation `(2.20)`: time derivative of `dispersionFormula k w f₀`. -/
theorem hasDerivAt_dispersionFormula {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    HasDerivAt (dispersionFormula k w f₀)
      (k * (tiltedMoment f₀ 3 (k * t) -
          3 * tiltedMoment f₀ 2 (k * t) * tiltedMoment f₀ 1 (k * t) +
          2 * (tiltedMoment f₀ 1 (k * t)) ^ 3) +
        ∫ z : ℝ, z ^ 2 * w z * Real.exp (z * k * t)) t := by
  have h1 : HasDerivAt (fun s ↦ tiltedVariance f₀ (k * s))
      (k * (tiltedMoment f₀ 3 (k * t) -
        3 * tiltedMoment f₀ 2 (k * t) * tiltedMoment f₀ 1 (k * t) +
        2 * (tiltedMoment f₀ 1 (k * t)) ^ 3)) t :=
    ((hasDerivAt_tiltedVariance f₀ hf hZ).scomp t
      ((hasDerivAt_id t).const_mul k)).congr_deriv (by rw [smul_eq_mul]; ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ k⁻¹ *
        ((∫ z : ℝ, z * Real.exp (z * k * s) * w z) - ∫ z : ℝ, z * w z))
      (∫ z : ℝ, z ^ 2 * w z * Real.exp (z * k * t)) t := by
    have hd := (((hasDerivAt_integral_pow_mul_exp_real w hw 1 (k * t)).scomp t
      ((hasDerivAt_id t).const_mul k)).sub_const (∫ z : ℝ, z * w z)).const_mul k⁻¹
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_def]; congr 1
      exact congrArg (· - _) (integral_congr_ae (ae_of_all _ fun z ↦ by
        simp only [pow_one]; rw [show k * s * z = z * k * s by ring]))
    · have hint : (∫ z : ℝ, z ^ (1 + 1) * Real.exp (k * t * z) * w z) =
          ∫ z : ℝ, z ^ 2 * w z * Real.exp (z * k * t) := integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [show (1 + 1 : ℕ) = 2 by rfl, show k * t * z = z * k * t by ring]; ring)
      rw [smul_eq_mul, hint, mul_one, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [funext (dispersionFormula_def k w f₀)]; exact h1.add h2

/-- Asymptotic dispersion growth (line 135): `dispersionFormula k w f₀ t → +∞` as `t → +∞`
whenever `0 < k`, `f₀ ≥ 0`, `∫ f₀ = 1`, `w ≥ 0`, and `0 < ∫_{Ioi 0} z w(z) dz`. -/
theorem tendsto_dispersionFormula_atTop {k : ℝ} (hk : 0 < k) {w f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf1 : ∫ z : ℝ, f₀ z = 1)
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (hw_nn : ∀ z : ℝ, 0 ≤ w z)
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hw_pos : 0 < ∫ z in Ioi (0 : ℝ), z * w z) :
    Tendsto (dispersionFormula k w f₀) atTop atTop := by
  let g : ℝ → ℝ := fun z ↦ max 0 z * w z
  have hg_int : Integrable g := (integrable_abs_pow_mul_exp_mul_abs w hw 1 0).mono'
    ((continuous_const.max continuous_id).aestronglyMeasurable.mul
      (by simpa using (hw 0).aestronglyMeasurable))
    (ae_of_all _ fun z ↦ by
      simp only [g, Real.norm_eq_abs, abs_mul, pow_one, zero_mul, Real.exp_zero, mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rcases le_total 0 z with hz | hz <;> simp [hz])
  have hg_pos : 0 < ∫ z in Ioi (0 : ℝ), g z := lt_of_lt_of_eq hw_pos
    (setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      dsimp only [g]; rw [max_eq_right (le_of_lt (mem_Ioi.mp hz))])
  obtain ⟨δ, hδ, hIδ⟩ := exists_pos_setIntegral_Ici_of_pos
    (fun z ↦ mul_nonneg (le_max_left 0 z) (hw_nn z)) hg_int hg_pos
  have hIδ' : 0 < ∫ z in Ici δ, z * w z := lt_of_lt_of_eq hIδ
    (setIntegral_congr_fun measurableSet_Ici fun z hz ↦ by
      simp [max_eq_right (hδ.le.trans (mem_Ici.mp hz))])
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    ((((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos hδ hk))).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const hIδ').const_mul_atTop
      (inv_pos.mpr hk))
  have hw1 : Integrable (fun z : ℝ ↦ z * Real.exp (z * k * t) * w z) :=
    (integrable_pow_mul_exp_mul w hw 1 (k * t)).congr
      (ae_of_all _ fun z ↦ by simp only [pow_one]; rw [show k * t * z = z * k * t by ring])
  have hw0 : Integrable (fun z : ℝ ↦ z * w z) := by simpa using integrable_pow_mul_exp_mul w hw 1 0
  have hnn : ∀ z : ℝ, 0 ≤ z * (Real.exp (z * k * t) - 1) * w z := fun z ↦ mul_nonneg (by
    rcases le_total 0 z with hz | hz
    · exact mul_nonneg hz (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    · exact mul_nonneg_of_nonpos_of_nonpos hz (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz hk.le) ht)))) (hw_nn z)
  have hle := const_mul_setIntegral_le measurableSet_Ici hw0
    ((hw1.sub hw0).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring))
    hnn (c := Real.exp (δ * k * t) - 1) fun z hz ↦ by
      have hzx : Real.exp (δ * k * t) - 1 ≤ Real.exp (z * k * t) - 1 := sub_le_sub_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mem_Ici.mp hz) hk.le) ht)) 1
      rw [show (Real.exp (δ * k * t) - 1) * (z * w z) = z * (Real.exp (δ * k * t) - 1) * w z by
        ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hzx (hδ.le.trans (mem_Ici.mp hz))) (hw_nn z)
  have hsub : ∫ z : ℝ, z * (Real.exp (z * k * t) - 1) * w z =
      (∫ z : ℝ, z * Real.exp (z * k * t) * w z) - ∫ z : ℝ, z * w z := by
    rw [← integral_sub hw1 hw0]; congr with z; ring
  rw [dispersionFormula_def, ← hsub]; dsimp only [Function.comp_def, id_eq]
  linarith [tiltedVariance_nonneg hf_nn hf1 hf (k * t),
    mul_le_mul_of_nonneg_left hle (inv_pos.mpr hk).le]

/-- Uniform bound on `|tiltedMoment f₀ n s|` for `s ≥ 1` when `f₀` is supported in `(-∞, M]`. -/
theorem abs_tiltedMoment_le_of_bounded_above {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z)
    (hf1 : ∫ z : ℝ, f₀ z = 1) (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {M : ℝ} (hsupp : ∀ z : ℝ, M < z → f₀ z = 0) (n : ℕ) :
    ∃ B : ℝ, ∀ s : ℝ, 1 ≤ s → |tiltedMoment f₀ n s| ≤ B := by
  obtain ⟨c, hIc⟩ := exists_pos_setIntegral_Ici_of_int_one hf_nn hf1 (by simpa using hf 0)
  let a : ℝ := c - 1; let R : ℝ := max |a| |M|; let I_c : ℝ := ∫ z in Ici c, f₀ z
  let C₁ : ℝ := Real.exp (-c) * ∫ z : ℝ, |z| ^ n * Real.exp (1 * z) * f₀ z
  refine ⟨C₁ / I_c + R ^ n, fun s hs ↦ ?_⟩
  have hZ := integral_exp_mul_pos hf_nn hf1 hf s
  have hZ_lb : Real.exp (s * c) * I_c ≤ ∫ z : ℝ, Real.exp (s * z) * f₀ z :=
    const_mul_setIntegral_le measurableSet_Ici (by simpa using hf 0) (hf s)
      (fun z ↦ mul_nonneg (Real.exp_pos _).le (hf_nn z)) fun z hz ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (mem_Ici.mp hz) (by linarith))) (hf_nn z)
  have hi_abs : Integrable (fun z : ℝ ↦ |z| ^ n * Real.exp (s * z) * f₀ z) :=
    (integrable_abs_pow_mul_exp_mul_abs f₀ hf n s).congr
      (ae_of_all _ fun z ↦ by dsimp only; rw [abs_of_nonneg (hf_nn z)])
  have hsplit : (∫ z in Iic a, |z| ^ n * Real.exp (s * z) * f₀ z) +
      (∫ z in Ioi a, |z| ^ n * Real.exp (s * z) * f₀ z) =
      ∫ z : ℝ, |z| ^ n * Real.exp (s * z) * f₀ z := by
    simpa [Set.compl_Iic] using integral_add_compl measurableSet_Iic hi_abs
  have hIic : ∫ z in Iic a, |z| ^ n * Real.exp (s * z) * f₀ z ≤ Real.exp (s * c) * C₁ := by
    have hi1 : Integrable (fun z : ℝ ↦
        Real.exp (s * c - c) * (|z| ^ n * Real.exp (1 * z) * f₀ z)) :=
      ((integrable_abs_pow_mul_exp_mul_abs f₀ hf n 1).congr
        (ae_of_all _ fun z ↦ by dsimp only; rw [abs_of_nonneg (hf_nn z)])).const_mul _
    refine (setIntegral_mono_on hi_abs.integrableOn hi1.integrableOn measurableSet_Iic
      fun z hz ↦ ?_).trans ((setIntegral_le_integral (s := Iic a) hi1
        (ae_of_all _ fun z ↦ by have := hf_nn z; positivity)).trans_eq
          (by rw [integral_const_mul, show Real.exp (s * c - c) = Real.exp (s * c) * Real.exp (-c)
            by rw [sub_eq_add_neg, Real.exp_add], mul_assoc]))
    have hle : s * z ≤ (s * c - c) + 1 * z := by
      have : (s - 1) * z ≤ (s - 1) * a := mul_le_mul_of_nonneg_left (mem_Iic.mp hz) (by linarith)
      dsimp only [a] at this; linarith
    calc |z| ^ n * Real.exp (s * z) * f₀ z
        ≤ |z| ^ n * Real.exp ((s * c - c) + 1 * z) * f₀ z := by gcongr; exact hf_nn z
      _ = Real.exp (s * c - c) * (|z| ^ n * Real.exp (1 * z) * f₀ z) := by rw [Real.exp_add]; ring
  have hIoi : ∫ z in Ioi a, |z| ^ n * Real.exp (s * z) * f₀ z ≤
      R ^ n * ∫ z : ℝ, Real.exp (s * z) * f₀ z := by
    refine (setIntegral_mono_on hi_abs.integrableOn ((hf s).const_mul (R ^ n)).integrableOn
      measurableSet_Ioi fun z hz ↦ ?_).trans ((setIntegral_le_integral (s := Ioi a)
        ((hf s).const_mul _) (ae_of_all _ fun z ↦ by
          dsimp [R]; have := hf_nn z; positivity)).trans_eq (integral_const_mul _ _))
    rcases le_or_gt z M with hzM | hzM
    · have hzR : |z| ≤ R := abs_le.mpr
        ⟨by linarith [mem_Ioi.mp hz, neg_le_abs a, le_max_left |a| |M|],
          hzM.trans ((le_abs_self M).trans (le_max_right |a| |M|))⟩
      rw [show R ^ n * (Real.exp (s * z) * f₀ z) = R ^ n * Real.exp (s * z) * f₀ z by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hzR n) (Real.exp_pos _).le) (hf_nn z)
    · simp [hsupp z hzM]
  have hnum : |∫ z : ℝ, z ^ n * Real.exp (s * z) * f₀ z| ≤
      ∫ z : ℝ, |z| ^ n * Real.exp (s * z) * f₀ z := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (hf_nn z)]))
  have hdiv : Real.exp (s * c) * C₁ ≤ (C₁ / I_c) * ∫ z : ℝ, Real.exp (s * z) * f₀ z := by
    have hnnC1 : 0 ≤ C₁ := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun z ↦ by
      have := hf_nn z; positivity)
    have hIc_ne : I_c ≠ 0 := hIc.ne'
    calc Real.exp (s * c) * C₁ = (C₁ / I_c) * (Real.exp (s * c) * I_c) := by field_simp [hIc_ne]
      _ ≤ (C₁ / I_c) * ∫ z : ℝ, Real.exp (s * z) * f₀ z := by gcongr
  rw [tiltedMoment_def, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  linarith [hnum, hsplit, hIic, hIoi, hdiv]

/-- If `f₀` is bounded above in support, `0 < k`, `0 ≤ w`, and `0 < ∫_{Ioi 0} w`, then
`deriv (dispersionFormula k w f₀) t → +∞` and becomes strictly positive for large `t`. -/
theorem eventually_pos_deriv_dispersionFormula_of_bounded_above {k : ℝ} (hk : 0 < k)
    {w f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf1 : ∫ z : ℝ, f₀ z = 1)
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {M : ℝ} (hf_supp : ∀ z : ℝ, M < z → f₀ z = 0) (hw_nn : ∀ z : ℝ, 0 ≤ w z)
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hw_pos : 0 < ∫ z in Ioi (0 : ℝ), w z) :
    Tendsto (deriv (dispersionFormula k w f₀)) atTop atTop ∧
      ∃ T : ℝ, ∀ t ≥ T, 0 < deriv (dispersionFormula k w f₀) t := by
  obtain ⟨B₁, hB₁⟩ := abs_tiltedMoment_le_of_bounded_above hf_nn hf1 hf hf_supp 1
  obtain ⟨B₂, hB₂⟩ := abs_tiltedMoment_le_of_bounded_above hf_nn hf1 hf hf_supp 2
  obtain ⟨B₃, hB₃⟩ := abs_tiltedMoment_le_of_bounded_above hf_nn hf1 hf hf_supp 3
  obtain ⟨δ, hδ, hIδ⟩ := exists_pos_setIntegral_Ici_of_pos hw_nn (by simpa using hw 0) hw_pos
  let B₀ : ℝ := k * (|B₃| + 3 * |B₂| * |B₁| + 2 * |B₁| ^ 3)
  have htend : Tendsto (deriv (dispersionFormula k w f₀)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (k⁻¹) |>.mono fun t ht ↦ ?_)
      (((((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos hδ hk))).const_mul_atTop
        (sq_pos_of_pos hδ)).atTop_mul_const hIδ).atTop_add
        (tendsto_const_nhds (x := -B₀))).congr fun _ ↦ add_comm _ _)
    have hkt1 : 1 ≤ k * t := (mul_inv_cancel₀ hk.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left ht hk.le)
    rw [(hasDerivAt_dispersionFormula hk.ne' hw hf
      (integral_exp_mul_pos hf_nn hf1 hf (k * t)).ne').deriv]
    have h1a := (hB₁ (k * t) hkt1).trans (le_abs_self _)
    have h2a := (hB₂ (k * t) hkt1).trans (le_abs_self _)
    have h3a := (hB₃ (k * t) hkt1).trans (le_abs_self _)
    have hle : |tiltedMoment f₀ 3 (k * t) -
        3 * tiltedMoment f₀ 2 (k * t) * tiltedMoment f₀ 1 (k * t) +
        2 * (tiltedMoment f₀ 1 (k * t)) ^ 3| ≤ |B₃| + 3 * |B₂| * |B₁| + 2 * |B₁| ^ 3 :=
      (abs_add_le _ _).trans <| add_le_add ((abs_sub _ _).trans <| add_le_add h3a <| by
        rw [abs_mul, abs_mul, abs_of_pos three_pos]; gcongr)
        (by rw [abs_mul, abs_pow, abs_of_pos two_pos]; gcongr)
    have hcub : -B₀ ≤ k * (tiltedMoment f₀ 3 (k * t) -
        3 * tiltedMoment f₀ 2 (k * t) * tiltedMoment f₀ 1 (k * t) +
        2 * (tiltedMoment f₀ 1 (k * t)) ^ 3) := by
      have hneg := neg_le_of_abs_le hle; dsimp only [B₀]; nlinarith [hk.le]
    have hiw : Integrable (fun z : ℝ ↦ z ^ 2 * w z * Real.exp (z * k * t)) :=
      (integrable_pow_mul_exp_mul w hw 2 (k * t)).congr
        (ae_of_all _ fun z ↦ by dsimp only; rw [show k * t * z = z * k * t by ring]; ring)
    have hw_lb := const_mul_setIntegral_le measurableSet_Ici (by simpa using hw 0) hiw
      (fun z ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn z)) (Real.exp_pos _).le)
      (c := δ ^ 2 * Real.exp (δ * k * t)) fun z hz ↦ by
        have hex : Real.exp (δ * k * t) ≤ Real.exp (z * k * t) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mem_Ici.mp hz) hk.le)
            (by linarith [inv_pos.mpr hk]))
        rw [show (δ ^ 2 * Real.exp (δ * k * t)) * w z = δ ^ 2 * w z * Real.exp (δ * k * t) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith [hδ.le, mem_Ici.mp hz])
          (hw_nn z)) hex (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (hw_nn z))
    dsimp only [Function.comp_def, id_eq]; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually_gt_atTop 0)
  exact ⟨htend, T, hT⟩

end MeanProductivityAndDispersion

section GaussianExample

/-- Gaussian transition kernel `(2.21)`: `w(z) = μ * gaussianDensity β 0 z`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianKernel (μ β z : ℝ) : ℝ := μ * gaussianDensity β 0 z

theorem gaussianKernel_def (μ β z : ℝ) :
    gaussianKernel μ β z = μ * gaussianDensity β 0 z := rfl

/-- Nonnegativity of `gaussianKernel` for `0 ≤ μ` and `0 ≤ β`. -/
theorem gaussianKernel_nonneg {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (z : ℝ) :
    0 ≤ gaussianKernel μ β z := mul_nonneg hμ (gaussianDensity_nonneg hβ 0 z)

/-- Exponential-moment integrability of `gaussianKernel` for `0 < β`. -/
theorem integrable_exp_mul_gaussianKernel {β : ℝ} (hβ : 0 < β) (μ a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z) * gaussianKernel μ β z) :=
  ((integrable_exp_mul_gaussianDensity hβ 0 a).const_mul μ).congr
    (ae_of_all _ fun _ ↦ by dsimp only; rw [gaussianKernel_def]; ring)

/-- Total transition rate `∫ gaussianKernel μ β = μ` for `0 < β`. -/
theorem integral_gaussianKernel {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ∫ z : ℝ, gaussianKernel μ β z = μ := by
  simp_rw [gaussianKernel_def, integral_const_mul, integral_gaussianDensity hβ 0, mul_one]

/-- Exponential moment `∫ exp(s z) gaussianKernel μ β z dz = μ exp(s^2 / (4β^2))`. -/
theorem integral_exp_mul_gaussianKernel {β : ℝ} (hβ : 0 < β) (μ s : ℝ) :
    ∫ z : ℝ, Real.exp (s * z) * gaussianKernel μ β z = μ * Real.exp (s ^ 2 / (4 * β ^ 2)) := by
  simp_rw [show ∀ z, Real.exp (s * z) * gaussianKernel μ β z =
      μ * (Real.exp (s * z) * gaussianDensity β 0 z) from
      fun _ ↦ by rw [gaussianKernel_def]; ring,
    integral_const_mul, integral_exp_mul_gaussianDensity hβ 0 s, mul_zero, zero_add]

/-- First exponential-tilted moment of `gaussianKernel`. -/
theorem integral_mul_exp_mul_gaussianKernel {β : ℝ} (hβ : 0 < β) (μ s : ℝ) :
    ∫ z : ℝ, z * Real.exp (s * z) * gaussianKernel μ β z =
      μ * (s / (2 * β ^ 2)) * Real.exp (s ^ 2 / (4 * β ^ 2)) := by
  have hm := tiltedMoment_one_gaussianDensity hβ 0 s
  simp only [tiltedMoment_def, pow_one, integral_exp_mul_gaussianDensity hβ 0 s, mul_zero,
    zero_add] at hm
  rw [div_eq_iff (Real.exp_pos _).ne'] at hm
  simp_rw [show ∀ z, z * Real.exp (s * z) * gaussianKernel μ β z =
      μ * (z * Real.exp (s * z) * gaussianDensity β 0 z) from
      fun _ ↦ by rw [gaussianKernel_def]; ring, integral_const_mul, hm]; ring

/-- Mean jump length `∫ z gaussianKernel μ β z dz = 0` for the symmetric Gaussian kernel. -/
theorem integral_mul_gaussianKernel {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ∫ z : ℝ, z * gaussianKernel μ β z = 0 := by
  simpa using integral_mul_exp_mul_gaussianKernel hβ μ 0

/-- Exact solution `(1.1)-(1.3)` for Gaussian kernel `(2.21)` and initial density `(2.22)`. -/
theorem isMasterEquationSol_masterRealSol_gaussianKernel {k α β : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) (μ X : ℝ) :
    isMasterEquationDiffKernel k (gaussianKernel μ β)
      (masterRealSol k (gaussianKernel μ β) (gaussianDensity α X)) Set.univ :=
  isMasterEquationSol_masterRealSol_gaussian hk hα (integrable_exp_mul_gaussianKernel hβ μ) X

/-- Mean productivity `(2.23)` for Gaussian kernel `(2.21)` and initial data `(2.22)`. -/
theorem meanProductivityFormula_gaussian {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k μ X t : ℝ) :
    meanProductivityFormula k (gaussianKernel μ β) (gaussianDensity α X) t =
      X + k * t / (2 * α ^ 2) + (μ / k) * (Real.exp ((k * t / (2 * β)) ^ 2) - 1) := by
  rw [meanProductivityFormula_def, tiltedMoment_one_gaussianDensity hα X (k * t),
    integral_exp_mul_gaussianKernel hβ μ (k * t), integral_gaussianKernel hβ μ,
    show (k * t) ^ 2 / (4 * β ^ 2) = (k * t / (2 * β)) ^ 2 by ring]; ring

/-- Equation `(2.24)`: dispersion for Gaussian kernel `(2.21)` and initial data `(2.22)`. -/
theorem dispersionFormula_gaussian {k α β : ℝ} (hk : k ≠ 0) (hα : 0 < α) (hβ : 0 < β)
    (μ X t : ℝ) :
    dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X) t =
      (2 * α ^ 2)⁻¹ + μ * Real.exp ((k * t / (2 * β)) ^ 2) * (t / (2 * β ^ 2)) := by
  rw [dispersionFormula_def, tiltedVariance_gaussianDensity hα X (k * t),
    show (fun z : ℝ ↦ z * Real.exp (z * k * t) * gaussianKernel μ β z) =
      fun z : ℝ ↦ z * Real.exp (k * t * z) * gaussianKernel μ β z from
        funext fun z ↦ by rw [show z * k * t = k * t * z by ring],
    integral_mul_exp_mul_gaussianKernel hβ μ (k * t), integral_mul_gaussianKernel hβ μ,
    show (k * t) ^ 2 / (4 * β ^ 2) = (k * t / (2 * β)) ^ 2 by ring]
  field_simp [hk, hβ.ne']; ring

/-- Strict monotonicity of the Gaussian dispersion `(2.24)` for `t ≥ 0` when `0 < μ, 0 < β`. -/
theorem strictMonoOn_dispersionFormula_gaussian {k α β μ : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) (hμ : 0 < μ) (X : ℝ) :
    StrictMonoOn (dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X))
      (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  rw [dispersionFormula_gaussian hk hα hβ μ X t₁, dispersionFormula_gaussian hk hα hβ μ X t₂]
  have hex : Real.exp ((k * t₁ / (2 * β)) ^ 2) ≤ Real.exp ((k * t₂ / (2 * β)) ^ 2) :=
    Real.exp_le_exp.mpr <| by
      rw [show (k * t₁ / (2 * β)) ^ 2 = (k / (2 * β)) ^ 2 * t₁ ^ 2 by ring,
        show (k * t₂ / (2 * β)) ^ 2 = (k / (2 * β)) ^ 2 * t₂ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [mem_Ici.mp ht₁]) hlt.le)
        (sq_nonneg _)
  linarith [mul_lt_mul' (mul_le_mul_of_nonneg_left hex hμ.le)
    (div_lt_div_of_pos_right hlt (by positivity : 0 < 2 * β ^ 2))
    (div_nonneg (mem_Ici.mp ht₁) (by positivity)) (mul_pos hμ (Real.exp_pos _))]

/-- Divergence of the Gaussian mean productivity `(2.23)` to `+∞` as `t → +∞`. -/
theorem tendsto_meanProductivityFormula_gaussian_atTop {k α β μ : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hβ : 0 < β) (hμ : 0 ≤ μ) (X : ℝ) :
    Tendsto (meanProductivityFormula k (gaussianKernel μ β) (gaussianDensity α X))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_)
    ((tendsto_id.const_mul_atTop (div_pos hk (by positivity : 0 < 2 * α ^ 2))).atTop_add
      (tendsto_const_nhds (x := X)))
  rw [meanProductivityFormula_gaussian hα hβ k μ X t]; dsimp only [id_eq]
  have : k / (2 * α ^ 2) * t + X = X + k * t / (2 * α ^ 2) := by ring
  linarith [mul_nonneg (div_nonneg hμ hk.le)
    (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg (k * t / (2 * β)))))]

/-- Divergence of the Gaussian dispersion `(2.24)` to `+∞` as `t → +∞`. -/
theorem tendsto_dispersionFormula_gaussian_atTop {k α β μ : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) (hμ : 0 < μ) (X : ℝ) :
    Tendsto (dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    (((tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * β ^ 2)).const_mul_atTop
      hμ).atTop_add (tendsto_const_nhds (x := (2 * α ^ 2)⁻¹)))
  rw [dispersionFormula_gaussian hk hα hβ μ X t]; dsimp only [id_eq]
  have hex := le_mul_of_one_le_right hμ.le (Real.one_le_exp (sq_nonneg (k * t / (2 * β))))
  linarith [mul_le_mul_of_nonneg_right hex (div_nonneg ht (by positivity : 0 ≤ 2 * β ^ 2))]

/-- Delta-function kernel limit `β → ∞` for `(2.23)` (line 426): mean grows purely linearly. -/
theorem tendsto_meanProductivityFormula_gaussian_beta_atTop {α : ℝ} (hα : 0 < α) (k μ X t : ℝ) :
    Tendsto (fun β : ℝ ↦ meanProductivityFormula k (gaussianKernel μ β) (gaussianDensity α X) t)
      atTop (𝓝 (X + k * t / (2 * α ^ 2))) := by
  refine Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦
    (meanProductivityFormula_gaussian hα hβ k μ X t).symm) ?_
  simpa using (tendsto_const_nhds (x := X + k * t / (2 * α ^ 2))).add
    ((((tendsto_sq_div_beta_atTop (k * t)).rexp.sub
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (μ / k)))

/-- Delta-function kernel limit `β → ∞` for `(2.24)` (line 426): dispersion stays constant. -/
theorem tendsto_dispersionFormula_gaussian_beta_atTop {k α : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    (μ X t : ℝ) :
    Tendsto (fun β : ℝ ↦ dispersionFormula k (gaussianKernel μ β) (gaussianDensity α X) t)
      atTop (𝓝 ((2 * α ^ 2)⁻¹)) := by
  have h_t : Tendsto (fun β : ℝ ↦ t / (2 * β ^ 2)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.pow 2).const_mul (t / 2)).congr fun β ↦ by ring)
  refine Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦
    (dispersionFormula_gaussian hk hα hβ μ X t).symm) ?_
  convert (tendsto_const_nhds (x := (2 * α ^ 2)⁻¹)).add
    (((tendsto_sq_div_beta_atTop (k * t)).rexp.const_mul μ).mul h_t) using 1
  simp [Real.exp_zero]

end GaussianExample

end Papers.arxiv_2501_01795
