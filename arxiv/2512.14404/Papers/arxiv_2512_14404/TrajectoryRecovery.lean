module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FlowVariational
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Spectral.MatrixSpectralGap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Trajectory Recovery and Kaszás–Haller / Grönwall Perturbation Bounds

Formalizes the trajectory-perturbation and recovery-of-dynamics results from Appendix B of
`arXiv:2512.14404v1`, including the fundamental matrix `Φ(t; s, x)`, its Cauchy–Green Gram
matrix `Mᵀ M` and spectral identity `gramMaxEigenvalue M = ‖M‖ ^ 2`, both the `L^∞` and
Cauchy–Schwarz-repaired `L²` Kaszás–Haller (2020) asymptotic perturbation bounds, the exact
non-asymptotic Alekseev `L²` flow-sensitivity bound, the SINDy specialization, and the
unconditional Grönwall trajectory-perturbation bounds.

## Main declarations

* `ode_trajectory_gronwall_bound`, `ode_trajectory_gronwall_bound_of_lipschitzWith`,
  `ode_trajectory_l2_perturbation_bound`, `ode_trajectory_l2_perturbation_bound_total`:
  unconditional Grönwall pointwise and `L²`-perturbation trajectory bounds.
* `fundamentalMatrix`, `fundamentalMatrix_def`, `clmToMatrix`, `clmGramMatrix`,
  `isHermitian_clmGramMatrix`, `gramMaxEigenvalue`, `gramMaxEigenvalue_eq_opNorm_sq`,
  `sqrt_gramMaxEigenvalue_eq_opNorm`: fundamental matrix of `x' = f(x)` and Cauchy–Green
  Gram-eigenvalue spectral identities.
* `kaszas_haller_l_infty_bound_opNorm`, `kaszas_haller_l2_bound_opNorm`,
  `kaszas_haller_l_infty_bound`, `kaszas_haller_l2_bound`: Kaszás–Haller `L^∞` and repaired `L²`
  asymptotic fundamental-matrix trajectory perturbation bounds.
* `ode_trajectory_flowSensitivity_l2_bound`, `ode_trajectory_kaszas_haller_sindy_bound`:
  non-asymptotic Alekseev `L²` flow-sensitivity bound and SINDy specialization.

## Source correspondence

* Appendix B (lines 1149–1194): all declarations in this module.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix InnerProductSpace Topology Interval NNReal

namespace Papers.arxiv_2512_14404

section GronwallRecovery

/-- Pointwise Gronwall trajectory-perturbation bound (`app:R`, lines 1154–1194): if `x₁ 0 = x₂ 0`,
`x₁' = F₁(x₁)`, `x₂' = F₂(x₂)`, `F₂` is `K`-Lipschitz along `(x₁, x₂)`, and
`‖F₁(x₁ t) - F₂(x₁ t)‖ ≤ δ` on `[0, T]`, then `‖x₁ t - x₂ t‖ ≤ gronwallBound 0 K δ t`. -/
theorem ode_trajectory_gronwall_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K δ : ℝ} {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hF₂ : ∀ t ∈ Set.Icc 0 T, ‖F₂ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖)
    (hpert : ∀ t ∈ Set.Icc 0 T, ‖F₁ (x₁ t) - F₂ (x₁ t)‖ ≤ δ) :
    ∀ t ∈ Set.Icc 0 T, ‖x₁ t - x₂ t‖ ≤ gronwallBound 0 K δ t := by
  have hcont : ContinuousOn (fun t ↦ x₁ t - x₂ t) (Set.Icc 0 T) :=
    ContinuousOn.sub (fun t ht ↦ (hx₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hx₂ t ht).continuousAt.continuousWithinAt)
  have hderiv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ x₁ s - x₂ s) (F₁ (x₁ t) - F₂ (x₂ t)) (Set.Ici t) t :=
    fun t ht ↦ ((hx₁ t (Set.Ico_subset_Icc_self ht)).sub
      (hx₂ t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 T,
      ‖F₁ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖ + δ := by
    intro t ht
    have ht' := Set.Ico_subset_Icc_self ht
    have htri : ‖F₁ (x₁ t) - F₂ (x₂ t)‖ ≤
        ‖F₁ (x₁ t) - F₂ (x₁ t)‖ + ‖F₂ (x₁ t) - F₂ (x₂ t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (F₂ (x₁ t)) _
    linarith [hpert t ht', hF₂ t ht']
  intro t ht
  simpa [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    hcont hderiv (by simp [hx₀]) hbound t ht

/-- Pointwise Gronwall trajectory-perturbation bound assuming global `LipschitzWith K F₂`. -/
theorem ode_trajectory_gronwall_bound_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T δ : ℝ} {K : ℝ≥0} {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hF₂ : LipschitzWith K F₂)
    (hpert : ∀ t ∈ Set.Icc 0 T, ‖F₁ (x₁ t) - F₂ (x₁ t)‖ ≤ δ) :
    ∀ t ∈ Set.Icc 0 T, ‖x₁ t - x₂ t‖ ≤ gronwallBound 0 (K : ℝ) δ t :=
  ode_trajectory_gronwall_bound hx₀ hx₁ hx₂
    (fun t _ ↦ by simpa [dist_eq_norm] using hF₂.dist_le_mul (x₁ t) (x₂ t)) hpert

private theorem intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b)) :
    ∫ s in a..b, |φ s * ψ s| ≤
      Real.sqrt (∫ s in a..b, φ s ^ 2) * Real.sqrt (∫ s in a..b, ψ s ^ 2) := by
  have h1 : IntervalIntegrable (fun s ↦ |φ s * ψ s|) volume a b :=
    ((hφ.mul hψ).abs.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ φ s ^ 2) volume a b :=
    ((hφ.pow 2).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have h3 : IntervalIntegrable (fun s ↦ ψ s ^ 2) volume a b :=
    ((hψ.pow 2).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  let I12 : ℝ := ∫ s in a..b, |φ s * ψ s|
  let I1 : ℝ := ∫ s in a..b, φ s ^ 2
  let I2 : ℝ := ∫ s in a..b, ψ s ^ 2
  have hpoly : ∀ r : ℝ, 0 ≤ I2 * r ^ 2 - 2 * I12 * r + I1 := by
    intro r
    have hc : ContinuousOn (fun s ↦ (|φ s| - r * |ψ s|) ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact (hφ.abs.sub (continuousOn_const.mul hψ.abs)).pow 2
    have hnn : 0 ≤ ∫ s in a..b, (|φ s| - r * |ψ s|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have heq : (fun s ↦ (|φ s| - r * |ψ s|) ^ 2) =
        fun s ↦ φ s ^ 2 - 2 * r * |φ s * ψ s| + r ^ 2 * ψ s ^ 2 := by
      ext s
      rw [sub_sq, sq_abs, mul_pow, sq_abs, abs_mul]
      ring
    have hexp : ∫ s in a..b, (|φ s| - r * |ψ s|) ^ 2 = I1 - 2 * r * I12 + r ^ 2 * I2 := by
      rw [heq, intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * r)))
        (h3.const_mul (r ^ 2)), intervalIntegral.integral_sub h2 (h1.const_mul (2 * r)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hcs : I12 ^ 2 ≤ I1 * I2 := by
    have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hI2_nn with hI2_0 | hI2_pos
    · have hp : ∀ r : ℝ, 0 ≤ -2 * I12 * r + I1 := fun r ↦ by simpa [← hI2_0] using hpoly r
      have hI12_0 : I12 = 0 := by
        by_contra hne
        have hbad := hp ((I1 + 1) / (2 * I12))
        have hval : -2 * I12 * ((I1 + 1) / (2 * I12)) + I1 = -1 := by
          field_simp [hne]
          ring
        linarith
      have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      simp [hI12_0, ← hI2_0]
    · have hbad := hpoly (I12 / I2)
      have hcalc : I2 * (I12 / I2) ^ 2 - 2 * I12 * (I12 / I2) + I1 = I1 - I12 ^ 2 / I2 := by
        field_simp [hI2_pos.ne']
        ring
      rw [hcalc] at hbad
      exact (div_le_iff₀ hI2_pos).mp (by linarith)
  have hI12_nn : 0 ≤ I12 := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ hI12_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hI1_nn, Real.sq_sqrt hI2_nn]
  exact hcs

private theorem sqrt_intervalIntegral_add_sq_le {a b : ℝ} (hab : a ≤ b)
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b)) :
    Real.sqrt (∫ s in a..b, (φ s + ψ s) ^ 2) ≤
      Real.sqrt (∫ s in a..b, φ s ^ 2) + Real.sqrt (∫ s in a..b, ψ s ^ 2) := by
  have h1 : IntervalIntegrable (fun s ↦ φ s ^ 2) volume a b :=
    ((hφ.pow 2).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ 2 * (φ s * ψ s)) volume a b :=
    (((hφ.mul hψ).const_mul 2).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have h3 : IntervalIntegrable (fun s ↦ ψ s ^ 2) volume a b :=
    ((hψ.pow 2).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hexp : ∫ s in a..b, (φ s + ψ s) ^ 2 =
      (∫ s in a..b, φ s ^ 2) + 2 * (∫ s in a..b, φ s * ψ s) + ∫ s in a..b, ψ s ^ 2 := by
    have heq : (fun s ↦ (φ s + ψ s) ^ 2) =
        fun s ↦ φ s ^ 2 + 2 * (φ s * ψ s) + ψ s ^ 2 := by
      ext s; ring
    rw [heq, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul (2 : ℝ) (fun s ↦ φ s * ψ s)]
  have hle_abs : ∫ s in a..b, φ s * ψ s ≤ ∫ s in a..b, |φ s * ψ s| :=
    intervalIntegral.integral_mono_on hab
      (((hφ.mul hψ).mono (Set.uIcc_of_le hab).le).intervalIntegrable)
      (((hφ.mul hψ).abs.mono (Set.uIcc_of_le hab).le).intervalIntegrable)
      fun s _ ↦ le_abs_self _
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hab hφ hψ
  have hsq1 : Real.sqrt (∫ s in a..b, φ s ^ 2) ^ 2 = ∫ s in a..b, φ s ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  have hsq2 : Real.sqrt (∫ s in a..b, ψ s ^ 2) ^ 2 = ∫ s in a..b, ψ s ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  calc ∫ s in a..b, (φ s + ψ s) ^ 2
      = (∫ s in a..b, φ s ^ 2) + 2 * (∫ s in a..b, φ s * ψ s) + ∫ s in a..b, ψ s ^ 2 := hexp
    _ ≤ (∫ s in a..b, φ s ^ 2) +
          2 * (Real.sqrt (∫ s in a..b, φ s ^ 2) * Real.sqrt (∫ s in a..b, ψ s ^ 2)) +
          ∫ s in a..b, ψ s ^ 2 := by gcongr; exact hle_abs.trans hcs
    _ = (Real.sqrt (∫ s in a..b, φ s ^ 2) + Real.sqrt (∫ s in a..b, ψ s ^ 2)) ^ 2 := by
        rw [add_sq, hsq1, hsq2]; ring

private theorem intervalIntegral_norm_le_sqrt_mul_sqrt_sq {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    ∫ s in a..b, |φ s| ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, φ s ^ 2) := by
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hab (continuousOn_const (c := (1 : ℝ))) hφ
  simpa [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] using hcs

private theorem gronwall_linear_bound_mul_exp {K g t : ℝ} :
    g + K * gronwallBound 0 K g t = g * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    field_simp [hK0]
    ring

/-- Integral / `L²`-perturbation trajectory bound (`app:R`, line 1191): under the same ODE
hypotheses with `0 ≤ K` and continuous vector fields along the trajectories, for every
`t ∈ Set.Icc 0 T`,
`‖x₁ t - x₂ t‖ ≤ √t * √(∫ s in 0..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) * exp (K * t)`. -/
theorem ode_trajectory_l2_perturbation_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T K : ℝ} (hK : 0 ≤ K) {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hcont₁ : ContinuousOn (fun t ↦ F₁ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₁ : ContinuousOn (fun t ↦ F₂ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₂ : ContinuousOn (fun t ↦ F₂ (x₂ t)) (Set.Icc 0 T))
    (hF₂ : ∀ t ∈ Set.Icc 0 T, ‖F₂ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x₁ t - x₂ t‖ ≤
        Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := by
  intro t₀ ht₀
  have ht₀_nn : 0 ≤ t₀ := ht₀.1
  have hsubIcc : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₀.2
  have hcont_x : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Set.Icc 0 t₀) :=
    ContinuousOn.sub (fun s hs ↦ (hx₁ s (hsubIcc hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hx₂ s (hsubIcc hs)).continuousAt.continuousWithinAt)
  have hcont_err : ContinuousOn (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖) (Set.Icc 0 t₀) :=
    ((hcont₁.mono hsubIcc).sub (hcont₂₁.mono hsubIcc)).norm
  have hcont_diff : ContinuousOn (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₂ s)‖) (Set.Icc 0 t₀) :=
    ((hcont₁.mono hsubIcc).sub (hcont₂₂.mono hsubIcc)).norm
  have hcont_normx : ContinuousOn (fun s ↦ ‖x₁ s - x₂ s‖) (Set.Icc 0 t₀) :=
    hcont_x.norm
  have hint_diff : ∀ s ∈ Set.Icc 0 t₀,
      IntervalIntegrable (fun u ↦ ‖F₁ (x₁ u) - F₂ (x₂ u)‖) volume 0 s := fun s hs ↦ by
    have hs_sub : Set.uIcc 0 s ⊆ Set.Icc 0 t₀ := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    exact (hcont_diff.mono hs_sub).intervalIntegrable
  have hB_cont : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₂ u)‖)
      (Set.Icc 0 t₀) := by
    have hint_t₀ : IntervalIntegrable (fun u ↦ ‖F₁ (x₁ u) - F₂ (x₂ u)‖) volume 0 t₀ :=
      hint_diff t₀ ⟨ht₀_nn, le_rfl⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint_t₀
      (Set.left_mem_uIcc)
    rw [Set.uIcc_of_le ht₀_nn] at hprim
    exact hprim
  have hB_deriv : ∀ s ∈ Set.Ico 0 t₀,
      HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, ‖F₁ (x₁ u) - F₂ (x₂ u)‖)
        ‖F₁ (x₁ s) - F₂ (x₂ s)‖ (Set.Ici s) s := by
    intro s hs
    have : Fact (s ∈ Set.Icc 0 t₀) := ⟨Set.Ico_subset_Icc_self hs⟩
    have hIcc : HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, ‖F₁ (x₁ u) - F₂ (x₂ u)‖)
        ‖F₁ (x₁ s) - F₂ (x₂ s)‖ (Set.Icc 0 t₀) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hint_diff s (Set.Ico_subset_Icc_self hs))
        (hcont_diff.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hcont_diff.continuousWithinAt (Set.Ico_subset_Icc_self hs))
    exact hIcc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  have hnorm_le_int : ∀ s ∈ Set.Icc 0 t₀,
      ‖x₁ s - x₂ s‖ ≤ ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₂ u)‖ := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' hcont_x ?_ ?_ hB_cont hB_deriv
      fun _ _ ↦ le_rfl
    · intro s hs
      exact ((hx₁ s (hsubIcc (Set.Ico_subset_Icc_self hs))).sub
        (hx₂ s (hsubIcc (Set.Ico_subset_Icc_self hs)))).hasDerivWithinAt
    · simp [hx₀]
  let g : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₁ u)‖
  let I : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ‖x₁ u - x₂ u‖
  have hint_err : ∀ s ∈ Set.Icc 0 t₀,
      IntervalIntegrable (fun u ↦ ‖F₁ (x₁ u) - F₂ (x₁ u)‖) volume 0 s := fun s hs ↦ by
    have hs_sub : Set.uIcc 0 s ⊆ Set.Icc 0 t₀ := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    exact (hcont_err.mono hs_sub).intervalIntegrable
  have hint_normx : ∀ s ∈ Set.Icc 0 t₀,
      IntervalIntegrable (fun u ↦ ‖x₁ u - x₂ u‖) volume 0 s := fun s hs ↦ by
    have hs_sub : Set.uIcc 0 s ⊆ Set.Icc 0 t₀ := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    exact (hcont_normx.mono hs_sub).intervalIntegrable
  have hstep_le : ∀ s ∈ Set.Icc 0 t₀, ‖x₁ s - x₂ s‖ ≤ g s + K * I s := by
    intro s hs
    have htri_int : ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₂ u)‖ ≤
        ∫ u in (0 : ℝ)..s, (‖F₁ (x₁ u) - F₂ (x₁ u)‖ + K * ‖x₁ u - x₂ u‖) := by
      refine intervalIntegral.integral_mono_on hs.1 (hint_diff s hs)
        ((hint_err s hs).add ((hint_normx s hs).const_mul K)) fun u hu ↦ ?_
      have htri : ‖F₁ (x₁ u) - F₂ (x₂ u)‖ ≤
          ‖F₁ (x₁ u) - F₂ (x₁ u)‖ + ‖F₂ (x₁ u) - F₂ (x₂ u)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ (F₂ (x₁ u)) _
      have huT : u ∈ Set.Icc 0 T := hsubIcc ⟨hu.1, hu.2.trans hs.2⟩
      linarith [hF₂ u huT]
    have hlin : ∫ u in (0 : ℝ)..s, (‖F₁ (x₁ u) - F₂ (x₁ u)‖ + K * ‖x₁ u - x₂ u‖) =
        g s + K * I s := by
      rw [intervalIntegral.integral_add (hint_err s hs) ((hint_normx s hs).const_mul K),
        intervalIntegral.integral_const_mul]
    exact (hnorm_le_int s hs).trans (htri_int.trans_eq hlin)
  have hg_mono : ∀ s ∈ Set.Icc 0 t₀, g s ≤ g t₀ := by
    intro s hs
    have hdiff : g t₀ - g s = ∫ u in s..t₀, ‖F₁ (x₁ u) - F₂ (x₁ u)‖ := by
      dsimp [g]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_err s hs)
        (by
          have hs_sub : Set.uIcc s t₀ ⊆ Set.Icc 0 t₀ := by
            rw [Set.uIcc_of_le hs.2]
            exact Set.Icc_subset_Icc_left hs.1
          exact (hcont_err.mono hs_sub).intervalIntegrable)
      linarith
    have hnn : 0 ≤ ∫ u in s..t₀, ‖F₁ (x₁ u) - F₂ (x₁ u)‖ :=
      intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _
    linarith
  have hI_cont : ContinuousOn I (Set.Icc 0 t₀) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hint_normx t₀ ⟨ht₀_nn, le_rfl⟩) Set.left_mem_uIcc
    rw [Set.uIcc_of_le ht₀_nn] at hprim
    exact hprim
  have hI_deriv : ∀ s ∈ Set.Ico 0 t₀,
      HasDerivWithinAt I ‖x₁ s - x₂ s‖ (Set.Ici s) s := by
    intro s hs
    have : Fact (s ∈ Set.Icc 0 t₀) := ⟨Set.Ico_subset_Icc_self hs⟩
    have hIcc : HasDerivWithinAt I ‖x₁ s - x₂ s‖ (Set.Icc 0 t₀) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hint_normx s (Set.Ico_subset_Icc_self hs))
        (hcont_normx.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hcont_normx.continuousWithinAt (Set.Ico_subset_Icc_self hs))
    exact hIcc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  have hI_gron : I t₀ ≤ gronwallBound 0 K (g t₀) t₀ := by
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f := I) (f' := fun s ↦ ‖x₁ s - x₂ s‖) (δ := 0) (K := K) (ε := g t₀)
      (a := 0) (b := t₀) hI_cont
      (fun s hs _ hr ↦ (hI_deriv s hs).liminf_right_slope_le hr)
      (by simp [I])
      (fun s hs ↦ by
        have h1 := hstep_le s (Set.Ico_subset_Icc_self hs)
        have h2 := hg_mono s (Set.Ico_subset_Icc_self hs)
        linarith)
      t₀ ⟨ht₀_nn, le_rfl⟩
    simpa [sub_zero] using hgron
  have hmain_g : ‖x₁ t₀ - x₂ t₀‖ ≤ g t₀ * Real.exp (K * t₀) := by
    calc ‖x₁ t₀ - x₂ t₀‖
        ≤ g t₀ + K * I t₀ := hstep_le t₀ ⟨ht₀_nn, le_rfl⟩
      _ ≤ g t₀ + K * gronwallBound 0 K (g t₀) t₀ := by
          gcongr
      _ = g t₀ * Real.exp (K * t₀) := gronwall_linear_bound_mul_exp
  have hcs : g t₀ ≤ Real.sqrt t₀ * Real.sqrt (∫ s in (0 : ℝ)..t₀, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) := by
    have hcs0 := intervalIntegral_norm_le_sqrt_mul_sqrt_sq ht₀_nn
      (φ := fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖) hcont_err
    have habs : (fun s ↦ |‖F₁ (x₁ s) - F₂ (x₁ s)‖|) = (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖) := by
      ext s
      exact abs_of_nonneg (norm_nonneg _)
    have hsq : (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) =
        (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) := rfl
    simpa only [g, sub_zero, habs, hsq] using hcs0
  calc ‖x₁ t₀ - x₂ t₀‖
      ≤ g t₀ * Real.exp (K * t₀) := hmain_g
    _ ≤ (Real.sqrt t₀ * Real.sqrt (∫ s in (0 : ℝ)..t₀, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2)) *
          Real.exp (K * t₀) := by
        gcongr

/-- Uniform `L²[0, T]` perturbation bound (`app:R`, line 1191): for every `t ∈ Set.Icc 0 T`,
`‖x₁ t - x₂ t‖ ≤ √t * √(∫ s in 0..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) * exp (K * t)`. -/
theorem ode_trajectory_l2_perturbation_bound_total {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T K : ℝ} (hK : 0 ≤ K) {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hcont₁ : ContinuousOn (fun t ↦ F₁ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₁ : ContinuousOn (fun t ↦ F₂ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₂ : ContinuousOn (fun t ↦ F₂ (x₂ t)) (Set.Icc 0 T))
    (hF₂ : ∀ t ∈ Set.Icc 0 T, ‖F₂ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x₁ t - x₂ t‖ ≤
        Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := by
  intro t ht
  have hbase := ode_trajectory_l2_perturbation_bound hK hx₀ hx₁ hx₂ hcont₁ hcont₂₁ hcont₂₂ hF₂ t ht
  have hsq_cont : ContinuousOn (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) (Set.Icc 0 T) :=
    ((hcont₁.sub hcont₂₁).norm).pow 2
  have h1 : IntervalIntegrable (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) volume 0 t := by
    refine (hsq_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have h2 : IntervalIntegrable (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) volume t T := by
    refine (hsq_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht.2]
    exact Set.Icc_subset_Icc_left ht.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ s in t..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
  have hle_int : ∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) ≤
      Real.sqrt (∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) :=
    Real.sqrt_le_sqrt hle_int
  calc ‖x₁ t - x₂ t‖
      ≤ Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := hbase
    _ ≤ Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := by
        gcongr

/-- Fundamental matrix `Φ(t; s, x) = D_x(autFlow f (t - s))(x)` of the autonomous ODE
`x' = f(x)` (`app:R`, lines 1158–1159). -/
@[expose] def fundamentalMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (t s : ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (ODE.autFlow f (t - s)) x

/-- Definitional equation for `fundamentalMatrix`. -/
theorem fundamentalMatrix_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (t s : ℝ) (x : E) :
    fundamentalMatrix f t s x = fderiv ℝ (ODE.autFlow f (t - s)) x := rfl

section GramMatrix

open scoped Matrix.Norms.L2Operator

/-- Matrix representation of a bounded linear operator on `EuclideanSpace ℝ ι`. -/
def clmToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm M

/-- Right Cauchy–Green / Gram matrix `Aᵀ * A` of
`M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι`. -/
def clmGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (clmToMatrix M)ᴴ * clmToMatrix M

/-- Hermiticity of `clmGramMatrix M`. -/
theorem isHermitian_clmGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (clmGramMatrix M).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (clmToMatrix M)

/-- Largest real eigenvalue `Λ(M)` of the Gram matrix `Mᵀ M` (`app:R`, lines 1158–1159). -/
def gramMaxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  PaperLib.Spectral.maxEigenvalue (isHermitian_clmGramMatrix M)

/-- Spectral identity: `gramMaxEigenvalue M = ‖M‖ ^ 2`. -/
theorem gramMaxEigenvalue_eq_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    gramMaxEigenvalue M = ‖M‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hM0 : M = 0 := Subsingleton.elim M 0
    simp [gramMaxEigenvalue, hM0]
  · rw [gramMaxEigenvalue,
      PaperLib.Spectral.maxEigenvalue_eq_eigenvalues₀_zero (isHermitian_clmGramMatrix M)]
    have hnorm := Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (clmToMatrix M)
    have hclm : ‖clmToMatrix M‖ = ‖M‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM (clmToMatrix M)]
      dsimp only [clmToMatrix]
      rw [StarAlgEquiv.apply_symm_apply]
    simpa [clmGramMatrix, hclm] using hnorm.symm

/-- `√(gramMaxEigenvalue M) = ‖M‖`. -/
theorem sqrt_gramMaxEigenvalue_eq_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    Real.sqrt (gramMaxEigenvalue M) = ‖M‖ := by
  rw [gramMaxEigenvalue_eq_opNorm_sq, Real.sqrt_sq (norm_nonneg M)]

end GramMatrix

private lemma hasDerivAt_autFlow_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Kf : ℝ≥0} {f : E → E} (hf_lip : LipschitzWith Kf f) (t₀ : ℝ) (x₀ : E) :
    ∀ s : ℝ, HasDerivAt (fun r ↦ ODE.autFlow f (r - t₀) x₀) (f (ODE.autFlow f (s - t₀) x₀)) s :=
  fun s ↦ by
    have hcomp :=
      (ODE.hasDerivAt_autFlow hf_lip x₀ (s - t₀)).scomp s ((hasDerivAt_id' s).sub_const t₀)
    simpa [Function.comp_def, one_smul] using hcomp

private lemma eq_autFlow_shift_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Kf : ℝ≥0} {f : E → E} (hf_lip : LipschitzWith Kf f)
    {t₀ t : ℝ} {x₀ : E} {y : ℝ → E}
    (hy0 : y t₀ = x₀) (hy : ∀ s ∈ Set.Icc t₀ t, HasDerivAt y (f (y s)) s) :
    ∀ s ∈ Set.Icc t₀ t, y s = ODE.autFlow f (s - t₀) x₀ := by
  intro s hs
  have hcont : ContinuousOn (fun r ↦ y r - ODE.autFlow f (r - t₀) x₀) (Set.Icc t₀ t) :=
    ContinuousOn.sub (fun r hr ↦ (hy r hr).continuousAt.continuousWithinAt)
      (fun r _ ↦ ((hasDerivAt_autFlow_shift hf_lip t₀ x₀ r).continuousAt).continuousWithinAt)
  have hderiv : ∀ r ∈ Set.Ico t₀ t,
      HasDerivWithinAt (fun u ↦ y u - ODE.autFlow f (u - t₀) x₀)
        (f (y r) - f (ODE.autFlow f (r - t₀) x₀)) (Set.Ici r) r := fun r hr ↦
    ((hy r (Set.Ico_subset_Icc_self hr)).sub
      (hasDerivAt_autFlow_shift hf_lip t₀ x₀ r)).hasDerivWithinAt
  have hbound : ∀ r ∈ Set.Ico t₀ t,
      ‖f (y r) - f (ODE.autFlow f (r - t₀) x₀)‖ ≤
        (Kf : ℝ) * ‖y r - ODE.autFlow f (r - t₀) x₀‖ + 0 := fun r _ ↦ by
    simpa [dist_eq_norm, add_zero] using
      hf_lip.dist_le_mul (y r) (ODE.autFlow f (r - t₀) x₀)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := 0) hcont hderiv
    (by simp [hy0]) hbound s hs
  rw [gronwallBound_ε0_δ0] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

private lemma kaszas_haller_trivial_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Kf Kg : ℝ≥0} {f g : E → E}
    (hf_lip : LipschitzWith Kf f) (hg_lip : LipschitzWith Kg g)
    {t₀ t ε : ℝ} (ht : t₀ ≤ t) {x₀ : E} {x0 xε : ℝ → E}
    (hx00 : x0 t₀ = x₀) (hxε0 : xε t₀ = x₀)
    (hx0 : ∀ s ∈ Set.Icc t₀ t, HasDerivAt x0 (f (x0 s)) s)
    (hxε : ∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s)
    (htriv : t₀ = t ∨ sSup ((fun s ↦ ‖g (ODE.autFlow f (s - t₀) x₀)‖) '' Set.Icc t₀ t) = 0) :
    xε t - x0 t = 0 := by
  let xStar : ℝ → E := fun s ↦ ODE.autFlow f (s - t₀) x₀
  have hx0_eq : ∀ s ∈ Set.Icc t₀ t, x0 s = xStar s :=
    eq_autFlow_shift_of_hasDerivAt hf_lip hx00 hx0
  rcases htriv with rfl | hM0
  · rw [hxε0, hx00, sub_self]
  · have hxStar_cont : Continuous xStar :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_autFlow_shift hf_lip t₀ x₀ s).continuousAt
    have hM_bdd : BddAbove ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t) :=
      (isCompact_Icc.image (hg_lip.continuous.comp hxStar_cont).norm).bddAbove
    have hg0 : ∀ s ∈ Set.Icc t₀ t, g (xStar s) = 0 := fun s hs ↦
      norm_le_zero_iff.mp (hM0 ▸ le_csSup hM_bdd ⟨s, hs, rfl⟩)
    have hcont : ContinuousOn (fun s ↦ xε s - xStar s) (Set.Icc t₀ t) :=
      ContinuousOn.sub (fun s hs ↦ (hxε s hs).continuousAt.continuousWithinAt)
        hxStar_cont.continuousOn
    have hderiv : ∀ s ∈ Set.Ico t₀ t,
        HasDerivWithinAt (fun u ↦ xε u - xStar u)
          ((f (xε s) + ε • g (xε s)) - (f (xStar s) + ε • g (xStar s))) (Set.Ici s) s :=
      fun s hs ↦ by
        have hd := (hxε s (Set.Ico_subset_Icc_self hs)).sub
          (hasDerivAt_autFlow_shift hf_lip t₀ x₀ s)
        convert hd.hasDerivWithinAt using 1
        rw [hg0 s (Set.Ico_subset_Icc_self hs), smul_zero, add_zero]
    have hbound : ∀ s ∈ Set.Ico t₀ t,
        ‖(f (xε s) + ε • g (xε s)) - (f (xStar s) + ε • g (xStar s))‖ ≤
          ((Kf : ℝ) + |ε| * (Kg : ℝ)) * ‖xε s - xStar s‖ + 0 := fun s _ ↦ by
      have heq : (f (xε s) + ε • g (xε s)) - (f (xStar s) + ε • g (xStar s)) =
          (f (xε s) - f (xStar s)) + ε • (g (xε s) - g (xStar s)) := by
        simp only [smul_sub]; abel
      have hf_d := hf_lip.dist_le_mul (xε s) (xStar s)
      have hg_d := hg_lip.dist_le_mul (xε s) (xStar s)
      simp only [dist_eq_norm] at hf_d hg_d
      rw [heq, add_zero]
      calc ‖(f (xε s) - f (xStar s)) + ε • (g (xε s) - g (xStar s))‖
          ≤ ‖f (xε s) - f (xStar s)‖ + ‖ε • (g (xε s) - g (xStar s))‖ := norm_add_le _ _
        _ ≤ (Kf : ℝ) * ‖xε s - xStar s‖ + |ε| * ((Kg : ℝ) * ‖xε s - xStar s‖) := by
            rw [norm_smul, Real.norm_eq_abs]; gcongr
        _ = ((Kf : ℝ) + |ε| * (Kg : ℝ)) * ‖xε s - xStar s‖ := by ring
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := 0) hcont hderiv
      (by simp [xStar, hxε0]) hbound t (Set.right_mem_Icc.mpr ht)
    rw [gronwallBound_ε0_δ0] at hgron
    have hεeq := sub_eq_zero.mp (norm_le_zero_iff.mp hgron)
    rw [hεeq, hx0_eq t (Set.right_mem_Icc.mpr ht), sub_self]

private lemma sub_autFlow_eq_integral_fundamentalMatrix {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Kf : ℝ≥0} {f g : E → E}
    (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f) (hg_cont : Continuous g)
    {t₀ t ε : ℝ} (ht : t₀ ≤ t) {x₀ : E} {xε : ℝ → E}
    (hxε0 : xε t₀ = x₀)
    (hxε : ∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s) :
    xε t - ODE.autFlow f (t - t₀) x₀ =
      ε • ∫ s in t₀..t, fundamentalMatrix f t s (xε s) (g (xε s)) := by
  let T : ℝ := t - t₀
  have hT : 0 ≤ T := sub_nonneg.mpr ht
  let γ : ℝ → E := fun τ ↦ xε (t₀ + τ)
  let γ' : ℝ → E := fun τ ↦ f (γ τ) + ε • g (γ τ)
  have hγ_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt γ (γ' τ) τ := fun τ hτ ↦ by
    have htτ : t₀ + τ ∈ Set.Icc t₀ t := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := (hxε (t₀ + τ) htτ).scomp τ ((hasDerivAt_id' τ).const_add t₀)
    simpa [γ, γ', Function.comp_def, one_smul] using hd
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
    fun τ hτ ↦ (hγ_deriv τ hτ).continuousAt.continuousWithinAt
  have hγ'_cont : ContinuousOn γ' (Set.Icc 0 T) :=
    (hf_lip.continuous.comp_continuousOn hγ_cont).add
      (continuousOn_const.smul (hg_cont.comp_continuousOn hγ_cont))
  have hγ'_int : IntegrableOn γ' (Set.Icc 0 T) := hγ'_cont.integrableOn_compact isCompact_Icc
  have hγ'_ii : IntervalIntegrable γ' volume 0 T :=
    (Set.uIcc_of_le hT ▸ hγ'_cont).intervalIntegrable
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T :=
    (Set.uIcc_of_le hT ▸ hγ_cont).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun τ hτ ↦
        hγ_deriv τ ⟨(min_eq_left hT ▸ hτ.1.1.le), (max_eq_right hT ▸ hτ.1.2.le)⟩) hγ'_ii
  have hγ_ae : ∀ᵐ τ ∂volume.restrict (Set.Icc 0 T), HasDerivAt γ (γ' τ) τ :=
    (ae_restrict_mem measurableSet_Icc).mono hγ_deriv
  have halek := ODE.sub_autFlow_eq_integral_fderiv hf_cd hf_lip hT hγ_ac hγ'_int hγ_ae
  have hγ0 : γ 0 = x₀ := by simp [γ, hxε0]
  have hγT : γ T = xε t := by simp [γ, T]
  rw [hγ0, hγT] at halek
  have heq : (fun τ ↦ fderiv ℝ (ODE.autFlow f (T - τ)) (γ τ) (γ' τ - f (γ τ))) =
      fun τ ↦ ε • fundamentalMatrix f t (τ + t₀) (xε (τ + t₀)) (g (xε (τ + t₀))) := by
    ext τ
    have hdiff : γ' τ - f (γ τ) = ε • g (γ τ) := by simp [γ']
    have hsub : T - τ = t - (τ + t₀) := by dsimp [T]; ring
    rw [hdiff, ContinuousLinearMap.map_smul, fundamentalMatrix_def, hsub]
    simp [γ, add_comm]
  rw [halek, heq, intervalIntegral.integral_smul]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s ↦ fundamentalMatrix f t s (xε s) (g (xε s))) t₀ (a := 0) (b := T)
  rw [zero_add, show T + t₀ = t by dsimp [T]; ring] at hshift
  rw [hshift]

private lemma kaszas_haller_approx_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Kf Kg : ℝ≥0} {f g : E → E}
    (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f) (hg_lip : LipschitzWith Kg g)
    {t₀ t : ℝ} (ht : t₀ < t) (x₀ : E) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hMinf : 0 < sSup ((fun s ↦ ‖g (ODE.autFlow f (s - t₀) x₀)‖) '' Set.Icc t₀ t)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ xε : ℝ → E,
      xε t₀ = x₀ →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s) →
      ∀ s ∈ Set.Icc t₀ t,
        ‖fundamentalMatrix f t s (xε s)‖ ≤
          ‖fundamentalMatrix f t s (ODE.autFlow f (s - t₀) x₀)‖ + η₁ ∧
        ‖g (xε s)‖ ≤ ‖g (ODE.autFlow f (s - t₀) x₀)‖ + η₂ := by
  let xStar : ℝ → E := fun s ↦ ODE.autFlow f (s - t₀) x₀
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_autFlow_shift hf_lip t₀ x₀ s).continuousAt
  let F : ℝ × E → (E →L[ℝ] E) := fun p ↦ fundamentalMatrix f t p.1 p.2
  have hF_cont : Continuous F :=
    (ODE.continuous_fderiv_autFlow_joint hf_cd hf_lip).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hcover : ∀ s₀ : ℝ, ∃ ρ > 0, ∃ r₀ > 0,
      (∀ s y, |s - s₀| < r₀ → ‖y - xStar s₀‖ < r₀ → ‖F (s, y) - F (s₀, xStar s₀)‖ < η₁ / 2) ∧
      (∀ s, |s - s₀| < ρ → |s - s₀| < r₀ ∧ ‖xStar s - xStar s₀‖ < r₀ / 2) := by
    intro s₀
    obtain ⟨r₀, hr₀, hF_ball⟩ := Metric.continuousAt_iff.mp
      (hF_cont.continuousAt (x := (s₀, xStar s₀))) (η₁ / 2) (half_pos hη₁)
    obtain ⟨ρ₁, hρ₁, hx_ball⟩ := Metric.continuousAt_iff.mp
      (hxStar_cont.continuousAt (x := s₀)) (r₀ / 2) (half_pos hr₀)
    refine ⟨min r₀ ρ₁, lt_min hr₀ hρ₁, r₀, hr₀, ?_, ?_⟩
    · intro s y hs hy
      have hdist : dist (s, y) (s₀, xStar s₀) < r₀ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        exact max_lt hs hy
      simpa [dist_eq_norm] using hF_ball hdist
    · intro s hs
      have hx' := hx_ball (by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hx'
      exact ⟨hs.trans_le (min_le_left _ _), hx'⟩
  choose ρ hρ_pos r₀ hr₀_pos hF_ball hx_ball using hcover
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover (fun s₀ ↦ Metric.ball s₀ (ρ s₀))
    (fun _ ↦ Metric.isOpen_ball) fun s _ ↦ Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hρ_pos s)⟩
  have hS_ne : S.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hS_cov (Set.left_mem_Icc.mpr ht.le)) with ⟨s₀, hs₀, _⟩
    exact ⟨s₀, hs₀⟩
  let rΦ : ℝ := S.inf' hS_ne fun s₀ ↦ r₀ s₀ / 2
  have hrΦ_pos : 0 < rΦ := (Finset.lt_inf'_iff hS_ne).mpr fun s₀ _ ↦ half_pos (hr₀_pos s₀)
  let r : ℝ := min rΦ (η₂ / (Kg + 1))
  have hr_pos : 0 < r := lt_min hrΦ_pos (div_pos hη₂ (by positivity))
  let M_inf : ℝ := sSup ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t)
  have hM_bdd : BddAbove ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t) :=
    (isCompact_Icc.image (hg_lip.continuous.comp hxStar_cont).norm).bddAbove
  let T_len : ℝ := t - t₀
  have hT_pos : 0 < T_len := sub_pos.mpr ht
  let K : ℝ := (Kf + Kg : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  let C_G : ℝ := if K = 0 then T_len + 1 else (Real.exp (K * T_len) - 1) / K + 1
  have hCG_pos : 0 < C_G := by
    dsimp [C_G]
    split_ifs with hK0
    · linarith
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
      have hexp : 0 ≤ Real.exp (K * T_len) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
      have hdiv : 0 ≤ (Real.exp (K * T_len) - 1) / K := div_nonneg hexp hK_pos.le
      linarith
  refine ⟨min (1 : ℝ) (r / (M_inf * C_G)), lt_min one_pos (div_pos hr_pos (mul_pos hMinf hCG_pos)),
    ?_⟩
  intro ε hε_nn hε_lt xε hxε0 hxε s hs
  have hε_le1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  let F₂ : E → E := fun y ↦ f y + ε • g y
  have hF₂_lip : LipschitzWith (Kf + Kg) F₂ := by
    intro y₁ y₂
    have hf_d := hf_lip.dist_le_mul y₁ y₂
    have hg_d := hg_lip.dist_le_mul y₁ y₂
    simp only [edist_dist, dist_eq_norm] at hf_d hg_d ⊢
    have htri : ‖F₂ y₁ - F₂ y₂‖ ≤ K * ‖y₁ - y₂‖ := by
      have heq : F₂ y₁ - F₂ y₂ = (f y₁ - f y₂) + ε • (g y₁ - g y₂) := by
        simp only [F₂, smul_sub]
        abel
      calc ‖F₂ y₁ - F₂ y₂‖
          ≤ ‖f y₁ - f y₂‖ + ‖ε • (g y₁ - g y₂)‖ := heq ▸ norm_add_le _ _
        _ ≤ (Kf : ℝ) * ‖y₁ - y₂‖ + ε * ((Kg : ℝ) * ‖y₁ - y₂‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε_nn]
            gcongr
        _ ≤ (Kf : ℝ) * ‖y₁ - y₂‖ + 1 * ((Kg : ℝ) * ‖y₁ - y₂‖) := by gcongr
        _ = K * ‖y₁ - y₂‖ := by dsimp [K]; ring
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg (Kf + Kg))]
    exact ENNReal.ofReal_le_ofReal (by simpa [K] using htri)
  have hcont : ContinuousOn (fun u ↦ xStar u - xε u) (Set.Icc t₀ t) :=
    ContinuousOn.sub hxStar_cont.continuousOn
      (fun u hu ↦ (hxε u hu).continuousAt.continuousWithinAt)
  have hderiv : ∀ u ∈ Set.Ico t₀ t,
      HasDerivWithinAt (fun v ↦ xStar v - xε v) (f (xStar u) - F₂ (xε u)) (Set.Ici u) u :=
    fun u hu ↦ ((hasDerivAt_autFlow_shift hf_lip t₀ x₀ u).sub
      (hxε u (Set.Ico_subset_Icc_self hu))).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico t₀ t,
      ‖f (xStar u) - F₂ (xε u)‖ ≤ K * ‖xStar u - xε u‖ + ε * M_inf := by
    intro u hu
    have hu_icc := Set.Ico_subset_Icc_self hu
    have htri : ‖f (xStar u) - F₂ (xε u)‖ ≤
        ‖f (xStar u) - F₂ (xStar u)‖ + ‖F₂ (xStar u) - F₂ (xε u)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (F₂ (xStar u)) _
    have h1 : ‖f (xStar u) - F₂ (xStar u)‖ ≤ ε * M_inf := by
      have heq : f (xStar u) - F₂ (xStar u) = -(ε • g (xStar u)) := by simp [F₂]
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε_nn]
      gcongr
      exact le_csSup hM_bdd ⟨u, hu_icc, rfl⟩
    have h2 : ‖F₂ (xStar u) - F₂ (xε u)‖ ≤ K * ‖xStar u - xε u‖ := by
      simpa [dist_eq_norm, K] using hF₂_lip.dist_le_mul (xStar u) (xε u)
    linarith
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := ε * M_inf)
    hcont hderiv (by simp [xStar, hxε0]) hbound s hs
  have hgron_t : gronwallBound 0 K (ε * M_inf) (s - t₀) ≤
      gronwallBound 0 K (ε * M_inf) T_len :=
    gronwallBound_mono le_rfl (mul_nonneg hε_nn hMinf.le) hK_nn (sub_le_sub_right hs.2 t₀)
  have hgron_CG : gronwallBound 0 K (ε * M_inf) T_len ≤ ε * M_inf * C_G := by
    dsimp [C_G]
    split_ifs with hK0
    · rw [hK0, gronwallBound_K0]
      dsimp only
      nlinarith [mul_nonneg hε_nn hMinf.le]
    · rw [gronwallBound_of_K_ne_0 hK0]
      dsimp only
      have hmul : 0 * Real.exp (K * T_len) + (ε * M_inf) / K * (Real.exp (K * T_len) - 1) =
          (ε * M_inf) * ((Real.exp (K * T_len) - 1) / K) := by ring
      rw [hmul]
      nlinarith [mul_nonneg hε_nn hMinf.le]
  have hdist_r : ‖xε s - xStar s‖ < r := by
    have hlt_r : ε * M_inf * C_G < r := by
      have h1 : ε < r / (M_inf * C_G) := hε_lt.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (mul_pos hMinf hCG_pos)).mp h1
      linarith
    rw [norm_sub_rev]
    exact (hgron.trans hgron_t).trans_lt (hgron_CG.trans_lt hlt_r)
  have hdist_rΦ : ‖xε s - xStar s‖ < rΦ := hdist_r.trans_le (min_le_left _ _)
  rcases Set.mem_iUnion₂.mp (hS_cov hs) with ⟨s₀, hs₀_mem, hs_ball⟩
  obtain ⟨hs_r₀, hx_r₀⟩ := hx_ball s₀ s (by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball)
  have hΦ_star : ‖F (s, xStar s) - F (s₀, xStar s₀)‖ < η₁ / 2 :=
    hF_ball s₀ s (xStar s) hs_r₀ (hx_r₀.trans (half_lt_self (hr₀_pos s₀)))
  have hΦ_eps : ‖F (s, xε s) - F (s₀, xStar s₀)‖ < η₁ / 2 := by
    refine hF_ball s₀ s (xε s) hs_r₀ ?_
    have hrΦ_le : rΦ ≤ r₀ s₀ / 2 := Finset.inf'_le (fun u ↦ r₀ u / 2) hs₀_mem
    have htri : ‖xε s - xStar s₀‖ ≤ ‖xε s - xStar s‖ + ‖xStar s - xStar s₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (xStar s) _
    linarith [hdist_rΦ.trans_le hrΦ_le]
  have hΦ_diff : ‖fundamentalMatrix f t s (xε s) - fundamentalMatrix f t s (xStar s)‖ ≤ η₁ := by
    have htri : ‖F (s, xε s) - F (s, xStar s)‖ ≤
        ‖F (s, xε s) - F (s₀, xStar s₀)‖ + ‖F (s, xStar s) - F (s₀, xStar s₀)‖ := by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (F (s, xε s)) (F (s₀, xStar s₀))
        (F (s, xStar s))
    linarith
  have hg_diff : ‖g (xε s) - g (xStar s)‖ ≤ η₂ := by
    have h1 : ‖g (xε s) - g (xStar s)‖ ≤ (Kg : ℝ) * ‖xε s - xStar s‖ := by
      simpa [dist_eq_norm] using hg_lip.dist_le_mul (xε s) (xStar s)
    have h2 : ‖xε s - xStar s‖ < η₂ / (Kg + 1) := hdist_r.trans_le (min_le_right _ _)
    have h3 : (Kg : ℝ) * (η₂ / (Kg + 1)) ≤ η₂ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2.le Kg.coe_nonneg).trans h3)
  refine ⟨?_, ?_⟩
  · have htri : ‖fundamentalMatrix f t s (xε s)‖ ≤
        ‖fundamentalMatrix f t s (xStar s)‖ +
          ‖fundamentalMatrix f t s (xε s) - fundamentalMatrix f t s (xStar s)‖ := by
      simpa [norm_sub_rev] using norm_le_norm_add_norm_sub'
        (fundamentalMatrix f t s (xε s)) (fundamentalMatrix f t s (xStar s))
    linarith
  · have htri : ‖g (xε s)‖ ≤ ‖g (xStar s)‖ + ‖g (xε s) - g (xStar s)‖ := by
      simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (g (xε s)) (g (xStar s))
    linarith

/-- Kaszás–Haller (2020) `L^∞` fundamental-matrix trajectory perturbation bound in operator norm
(`app:R`, lines 1154–1159, footnote 1): for any `δ > 0`, there exists `ε₀ > 0` such that for
all `0 ≤ ε < ε₀` and trajectories `x0, xε` on `[t₀, t]`,
`‖xε t - x0 t‖ ≤ ε * ((∫ s in t₀..t, ‖Φ(t; s, x0 s)‖) + δ) * sup_{s ∈ [t₀, t]} ‖g (x0 s)‖`. -/
theorem kaszas_haller_l_infty_bound_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Kf Kg : ℝ≥0} {f g : E → E}
    (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f) (hg_lip : LipschitzWith Kg g)
    (t₀ t : ℝ) (ht : t₀ ≤ t) (x₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ x0 xε : ℝ → E,
      x0 t₀ = x₀ → xε t₀ = x₀ →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt x0 (f (x0 s)) s) →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s) →
      ‖xε t - x0 t‖ ≤
        ε * ((∫ s in t₀..t, ‖fundamentalMatrix f t s (x0 s)‖) + δ) *
          sSup ((fun s ↦ ‖g (x0 s)‖) '' Set.Icc t₀ t) := by
  let xStar : ℝ → E := fun s ↦ ODE.autFlow f (s - t₀) x₀
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_autFlow_shift hf_lip t₀ x₀ s).continuousAt
  let M_inf : ℝ := sSup ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t)
  have hM_bdd : BddAbove ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t) :=
    (isCompact_Icc.image (hg_lip.continuous.comp hxStar_cont).norm).bddAbove
  have hM_nn : 0 ≤ M_inf :=
    le_trans (norm_nonneg _) (le_csSup hM_bdd ⟨t₀, Set.left_mem_Icc.mpr ht, rfl⟩)
  by_cases htrivial : t₀ = t ∨ M_inf = 0
  · refine ⟨1, one_pos, fun ε hε _ x0 xε hx00 hxε0 hx0 hxε ↦ ?_⟩
    have hx0_eq := eq_autFlow_shift_of_hasDerivAt hf_lip hx00 hx0
    have hMinf_eq : sSup ((fun s ↦ ‖g (x0 s)‖) '' Set.Icc t₀ t) = M_inf := by
      congr 1; ext y; simp only [Set.mem_image]
      constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by rw [hx0_eq s hs]⟩
    have hlhs0 := kaszas_haller_trivial_sub_eq_zero hf_lip hg_lip ht hx00 hxε0 hx0 hxε htrivial
    rw [hlhs0, norm_zero, hMinf_eq]
    have hΦ_nn : 0 ≤ ∫ s in t₀..t, ‖fundamentalMatrix f t s (x0 s)‖ :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
    exact mul_nonneg (mul_nonneg hε (by linarith)) hM_nn
  · push Not at htrivial
    have ht_lt : t₀ < t := lt_of_le_of_ne ht htrivial.1
    have hM_pos : 0 < M_inf := lt_of_le_of_ne hM_nn (Ne.symm htrivial.2)
    have hΦ_cont : Continuous (fun s ↦ ‖fundamentalMatrix f t s (xStar s)‖) :=
      ((ODE.continuous_fderiv_autFlow_joint hf_cd hf_lip).comp
        ((continuous_const.sub continuous_id).prodMk hxStar_cont)).norm
    let P1 : ℝ := ∫ s in t₀..t, ‖fundamentalMatrix f t s (xStar s)‖
    let T_len : ℝ := t - t₀
    have hT_pos : 0 < T_len := sub_pos.mpr ht_lt
    let η₁ : ℝ := δ / (2 * T_len)
    let η₂ : ℝ := δ * M_inf / (2 * (P1 + δ / 2))
    have hP1_nn : 0 ≤ P1 := intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
    have hη₁_pos : 0 < η₁ := div_pos hδ (by positivity)
    have hη₂_pos : 0 < η₂ := div_pos (mul_pos hδ hM_pos) (by linarith)
    obtain ⟨ε₀, hε₀_pos, happrox⟩ :=
      kaszas_haller_approx_exists hf_cd hf_lip hg_lip ht_lt x₀ hη₁_pos hη₂_pos hM_pos
    refine ⟨ε₀, hε₀_pos, fun ε hε_nn hε_lt x0 xε hx00 hxε0 hx0 hxε ↦ ?_⟩
    have hx0_eq := eq_autFlow_shift_of_hasDerivAt hf_lip hx00 hx0
    have hΦ_eq : ∫ s in t₀..t, ‖fundamentalMatrix f t s (x0 s)‖ = P1 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; rw [hx0_eq s hs]
    have hMinf_eq : sSup ((fun s ↦ ‖g (x0 s)‖) '' Set.Icc t₀ t) = M_inf := by
      congr 1; ext y; simp only [Set.mem_image]
      constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by rw [hx0_eq s hs]⟩
    have halek := sub_autFlow_eq_integral_fundamentalMatrix hf_cd hf_lip hg_lip.continuous ht
      hxε0 hxε
    rw [← hx0_eq t (Set.right_mem_Icc.mpr ht)] at halek
    have hxε_c : ContinuousOn xε (Set.Icc t₀ t) :=
      fun s hs ↦ (hxε s hs).continuousAt.continuousWithinAt
    have hΦε : ContinuousOn (fun s ↦ fundamentalMatrix f t s (xε s)) (Set.Icc t₀ t) :=
      (ODE.continuous_fderiv_autFlow_joint hf_cd hf_lip).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk hxε_c)
    have hint_c : ContinuousOn (fun s ↦ ‖fundamentalMatrix f t s (xε s)‖ * ‖g (xε s)‖)
        (Set.Icc t₀ t) := hΦε.norm.mul (hg_lip.continuous.comp_continuousOn hxε_c).norm
    have hnorm : ‖xε t - x0 t‖ ≤
        ε * ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ * ‖g (xε s)‖ := by
      rw [halek, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε_nn]
      gcongr
      calc ‖∫ s in t₀..t, fundamentalMatrix f t s (xε s) (g (xε s))‖
          ≤ ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s) (g (xε s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ * ‖g (xε s)‖ := by
            refine intervalIntegral.integral_mono_on ht
              (((hΦε.clm_apply (hg_lip.continuous.comp_continuousOn hxε_c)).norm.mono
                (Set.uIcc_of_le ht).le).intervalIntegrable)
              ((hint_c.mono (Set.uIcc_of_le ht).le).intervalIntegrable)
              fun s _ ↦ ContinuousLinearMap.le_opNorm _ _
    have hpt := happrox ε hε_nn hε_lt xε hxε0 hxε
    have hint_prod : ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ * ‖g (xε s)‖ ≤
        ∫ s in t₀..t, (‖fundamentalMatrix f t s (xStar s)‖ + η₁) * (M_inf + η₂) := by
      refine intervalIntegral.integral_mono_on ht
        ((hint_c.mono (Set.uIcc_of_le ht).le).intervalIntegrable)
        ((((hΦ_cont.continuousOn.add continuousOn_const).mul continuousOn_const).mono
          (Set.uIcc_of_le ht).le).intervalIntegrable) fun s hs ↦ ?_
      have hΦs := (hpt s hs).1
      have hgs_star : ‖g (xStar s)‖ ≤ M_inf := le_csSup hM_bdd ⟨s, hs, rfl⟩
      have hgs : ‖g (xε s)‖ ≤ M_inf + η₂ := by
        have h2 : ‖g (xε s)‖ ≤ ‖g (xStar s)‖ + η₂ := (hpt s hs).2
        linarith
      exact mul_le_mul hΦs hgs (norm_nonneg _)
        (by linarith [norm_nonneg (fundamentalMatrix f t s (xStar s))])
    have hconst : ∫ s in t₀..t, (‖fundamentalMatrix f t s (xStar s)‖ + η₁) * (M_inf + η₂) =
        (P1 + δ) * M_inf := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_add (hΦ_cont.intervalIntegrable t₀ t) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hη1 : (t - t₀) * η₁ = δ / 2 := by dsimp [η₁, T_len]; field_simp [hT_pos.ne']
      have hη2 : (P1 + δ / 2) * η₂ = δ / 2 * M_inf := by
        dsimp [η₂]; field_simp [(by linarith : P1 + δ / 2 ≠ 0)]
      dsimp [P1] at hη2 ⊢
      calc ((∫ s in t₀..t, ‖fundamentalMatrix f t s (xStar s)‖) + (t - t₀) * η₁) * (M_inf + η₂)
          = (P1 + δ / 2) * (M_inf + η₂) := by rw [hη1]
        _ = (P1 + δ / 2) * M_inf + (P1 + δ / 2) * η₂ := by ring
        _ = (P1 + δ / 2) * M_inf + δ / 2 * M_inf := by rw [hη2]
        _ = (P1 + δ) * M_inf := by ring
    rw [hΦ_eq, hMinf_eq]
    calc ‖xε t - x0 t‖
        ≤ ε * ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ * ‖g (xε s)‖ := hnorm
      _ ≤ ε * ((P1 + δ) * M_inf) := by gcongr; exact hint_prod.trans_eq hconst
      _ = ε * (P1 + δ) * M_inf := by ring

/-- Cauchy–Schwarz-repaired `L²` Kaszás–Haller fundamental-matrix perturbation bound in operator
norm (`app:R`, Eq. (B.1) repaired):
`‖xε t - x0 t‖ ≤ ε * (√(∫ s in t₀..t, ‖Φ(t; s, x0 s)‖^2) + δ) * √(∫ s in t₀..t, ‖g (x0 s)‖^2)`.
-/
theorem kaszas_haller_l2_bound_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Kf Kg : ℝ≥0} {f g : E → E}
    (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f) (hg_lip : LipschitzWith Kg g)
    (t₀ t : ℝ) (ht : t₀ ≤ t) (x₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ x0 xε : ℝ → E,
      x0 t₀ = x₀ → xε t₀ = x₀ →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt x0 (f (x0 s)) s) →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s) →
      ‖xε t - x0 t‖ ≤
        ε * (Real.sqrt (∫ s in t₀..t, ‖fundamentalMatrix f t s (x0 s)‖ ^ 2) + δ) *
          Real.sqrt (∫ s in t₀..t, ‖g (x0 s)‖ ^ 2) := by
  let xStar : ℝ → E := fun s ↦ ODE.autFlow f (s - t₀) x₀
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_autFlow_shift hf_lip t₀ x₀ s).continuousAt
  let M_inf : ℝ := sSup ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t)
  have hM_bdd : BddAbove ((fun s ↦ ‖g (xStar s)‖) '' Set.Icc t₀ t) :=
    (isCompact_Icc.image (hg_lip.continuous.comp hxStar_cont).norm).bddAbove
  have hM_nn : 0 ≤ M_inf :=
    le_trans (norm_nonneg _) (le_csSup hM_bdd ⟨t₀, Set.left_mem_Icc.mpr ht, rfl⟩)
  by_cases htrivial : t₀ = t ∨ M_inf = 0
  · refine ⟨1, one_pos, fun ε hε _ x0 xε hx00 hxε0 hx0 hxε ↦ ?_⟩
    have hlhs0 := kaszas_haller_trivial_sub_eq_zero hf_lip hg_lip ht hx00 hxε0 hx0 hxε htrivial
    rw [hlhs0, norm_zero]
    exact mul_nonneg (mul_nonneg hε (add_nonneg (Real.sqrt_nonneg _) hδ.le)) (Real.sqrt_nonneg _)
  · push Not at htrivial
    have ht_lt : t₀ < t := lt_of_le_of_ne ht htrivial.1
    have hM_pos : 0 < M_inf := lt_of_le_of_ne hM_nn (Ne.symm htrivial.2)
    have hΦ_cont : Continuous (fun s ↦ ‖fundamentalMatrix f t s (xStar s)‖) :=
      ((ODE.continuous_fderiv_autFlow_joint hf_cd hf_lip).comp
        ((continuous_const.sub continuous_id).prodMk hxStar_cont)).norm
    have hg_cont : Continuous (fun s ↦ ‖g (xStar s)‖) :=
      (hg_lip.continuous.comp hxStar_cont).norm
    let P2 : ℝ := Real.sqrt (∫ s in t₀..t, ‖fundamentalMatrix f t s (xStar s)‖ ^ 2)
    let G2 : ℝ := Real.sqrt (∫ s in t₀..t, ‖g (xStar s)‖ ^ 2)
    have hP2_nn : 0 ≤ P2 := Real.sqrt_nonneg _
    have hG2_pos : 0 < G2 := by
      obtain ⟨smax, hsmax_mem, hsmax_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hg_cont.continuousOn
      have hsmax_eq : ‖g (xStar smax)‖ = M_inf :=
        le_antisymm (le_csSup hM_bdd ⟨smax, hsmax_mem, rfl⟩)
          (csSup_le ⟨_, ⟨t₀, Set.left_mem_Icc.mpr ht, rfl⟩⟩ fun y ⟨u, hu, hy⟩ ↦
            hy ▸ hsmax_max hu)
      have hint_pos : 0 < ∫ s in t₀..t, ‖g (xStar s)‖ ^ 2 := by
        simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          ht_lt continuousOn_const (hg_cont.pow 2).continuousOn
          (fun s _ ↦ sq_nonneg _)
          ⟨smax, hsmax_mem, by dsimp; rw [hsmax_eq]; exact sq_pos_of_pos hM_pos⟩
      exact Real.sqrt_pos.mpr hint_pos
    let sT : ℝ := Real.sqrt (t - t₀)
    have hsT_pos : 0 < sT := Real.sqrt_pos.mpr (sub_pos.mpr ht_lt)
    let η₁ : ℝ := δ / (2 * sT)
    let η₂ : ℝ := δ * G2 / (2 * (P2 + δ / 2) * sT)
    have hη₁_pos : 0 < η₁ := div_pos hδ (by positivity)
    have hη₂_pos : 0 < η₂ := div_pos (mul_pos hδ hG2_pos) (by positivity)
    obtain ⟨ε₀, hε₀_pos, happrox⟩ :=
      kaszas_haller_approx_exists hf_cd hf_lip hg_lip ht_lt x₀ hη₁_pos hη₂_pos hM_pos
    refine ⟨ε₀, hε₀_pos, fun ε hε_nn hε_lt x0 xε hx00 hxε0 hx0 hxε ↦ ?_⟩
    have hx0_eq := eq_autFlow_shift_of_hasDerivAt hf_lip hx00 hx0
    have hΦ_eq : ∫ s in t₀..t, ‖fundamentalMatrix f t s (x0 s)‖ ^ 2 =
        ∫ s in t₀..t, ‖fundamentalMatrix f t s (xStar s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; rw [hx0_eq s hs]
    have hg_eq : ∫ s in t₀..t, ‖g (x0 s)‖ ^ 2 = ∫ s in t₀..t, ‖g (xStar s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; rw [hx0_eq s hs]
    have halek := sub_autFlow_eq_integral_fundamentalMatrix hf_cd hf_lip hg_lip.continuous ht
      hxε0 hxε
    rw [← hx0_eq t (Set.right_mem_Icc.mpr ht)] at halek
    have hxε_c : ContinuousOn xε (Set.Icc t₀ t) :=
      fun s hs ↦ (hxε s hs).continuousAt.continuousWithinAt
    have hΦε : ContinuousOn (fun s ↦ fundamentalMatrix f t s (xε s)) (Set.Icc t₀ t) :=
      (ODE.continuous_fderiv_autFlow_joint hf_cd hf_lip).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk hxε_c)
    have hΦε_c : ContinuousOn (fun s ↦ ‖fundamentalMatrix f t s (xε s)‖) (Set.Icc t₀ t) :=
      hΦε.norm
    have hgε_c : ContinuousOn (fun s ↦ ‖g (xε s)‖) (Set.Icc t₀ t) :=
      (hg_lip.continuous.comp_continuousOn hxε_c).norm
    have hnorm : ‖xε t - x0 t‖ ≤
        ε * (Real.sqrt (∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ ^ 2) *
          Real.sqrt (∫ s in t₀..t, ‖g (xε s)‖ ^ 2)) := by
      rw [halek, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε_nn]
      gcongr
      calc ‖∫ s in t₀..t, fundamentalMatrix f t s (xε s) (g (xε s))‖
          ≤ ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s) (g (xε s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in t₀..t, |‖fundamentalMatrix f t s (xε s)‖ * ‖g (xε s)‖| := by
            refine intervalIntegral.integral_mono_on ht
              (((hΦε.clm_apply (hg_lip.continuous.comp_continuousOn hxε_c)).norm.mono
                (Set.uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable)
              (((hΦε_c.mul hgε_c).abs.mono (Set.uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable)
              fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.sqrt (∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ ^ 2) *
              Real.sqrt (∫ s in t₀..t, ‖g (xε s)‖ ^ 2) :=
            intervalIntegral_mul_le_sqrt_mul_sqrt ht hΦε_c hgε_c
    have hpt := happrox ε hε_nn hε_lt xε hxε0 hxε
    have hΦ_l2 : Real.sqrt (∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ ^ 2) ≤ P2 + δ / 2 := by
      have hle_sq : ∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ ^ 2 ≤
          ∫ s in t₀..t, (‖fundamentalMatrix f t s (xStar s)‖ + η₁) ^ 2 := by
        refine intervalIntegral.integral_mono_on ht
          (((hΦε_c.pow 2).mono (Set.uIcc_of_le ht).le).intervalIntegrable)
          ((((hΦ_cont.continuousOn.add continuousOn_const).pow 2).mono
            (Set.uIcc_of_le ht).le).intervalIntegrable) fun s hs ↦ ?_
        have hnn1 : 0 ≤ ‖fundamentalMatrix f t s (xε s)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖fundamentalMatrix f t s (xStar s)‖ := norm_nonneg _
        exact sq_le_sq' (by linarith [(hpt s hs).1]) (hpt s hs).1
      have hmink := sqrt_intervalIntegral_add_sq_le ht hΦ_cont.continuousOn
        (continuousOn_const (c := η₁))
      have hconst : Real.sqrt (∫ s in t₀..t, η₁ ^ 2) = δ / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, Real.sqrt_mul (sub_nonneg.mpr ht_lt.le),
          Real.sqrt_sq hη₁_pos.le]
        dsimp [η₁, sT]; field_simp [hsT_pos.ne']
      exact (Real.sqrt_le_sqrt hle_sq).trans (hmink.trans_eq (congrArg (P2 + ·) hconst))
    have hg_l2 : Real.sqrt (∫ s in t₀..t, ‖g (xε s)‖ ^ 2) ≤ G2 + η₂ * sT := by
      have hle_sq : ∫ s in t₀..t, ‖g (xε s)‖ ^ 2 ≤ ∫ s in t₀..t, (‖g (xStar s)‖ + η₂) ^ 2 := by
        refine intervalIntegral.integral_mono_on ht
          (((hgε_c.pow 2).mono (Set.uIcc_of_le ht).le).intervalIntegrable)
          ((((hg_cont.continuousOn.add continuousOn_const).pow 2).mono
            (Set.uIcc_of_le ht).le).intervalIntegrable) fun s hs ↦ ?_
        have hnn1 : 0 ≤ ‖g (xε s)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖g (xStar s)‖ := norm_nonneg _
        exact sq_le_sq' (by linarith [(hpt s hs).2]) (hpt s hs).2
      have hmink := sqrt_intervalIntegral_add_sq_le ht hg_cont.continuousOn
        (continuousOn_const (c := η₂))
      have hconst : Real.sqrt (∫ s in t₀..t, η₂ ^ 2) = η₂ * sT := by
        rw [intervalIntegral.integral_const, smul_eq_mul, Real.sqrt_mul (sub_nonneg.mpr ht_lt.le),
          Real.sqrt_sq hη₂_pos.le, mul_comm]
      exact (Real.sqrt_le_sqrt hle_sq).trans (hmink.trans_eq (congrArg (G2 + ·) hconst))
    have halg : (P2 + δ / 2) * (G2 + η₂ * sT) = (P2 + δ) * G2 := by
      have hη2 : (P2 + δ / 2) * (η₂ * sT) = δ / 2 * G2 := by
        dsimp [η₂]; field_simp [(by linarith : P2 + δ / 2 ≠ 0), hsT_pos.ne']
      calc (P2 + δ / 2) * (G2 + η₂ * sT)
          = (P2 + δ / 2) * G2 + (P2 + δ / 2) * (η₂ * sT) := by ring
        _ = (P2 + δ / 2) * G2 + δ / 2 * G2 := by rw [hη2]
        _ = (P2 + δ) * G2 := by ring
    rw [hΦ_eq, hg_eq]
    calc ‖xε t - x0 t‖
        ≤ ε * (Real.sqrt (∫ s in t₀..t, ‖fundamentalMatrix f t s (xε s)‖ ^ 2) *
            Real.sqrt (∫ s in t₀..t, ‖g (xε s)‖ ^ 2)) := hnorm
      _ ≤ ε * ((P2 + δ / 2) * (G2 + η₂ * sT)) := by gcongr
      _ = ε * (P2 + δ) * G2 := by rw [halg]; ring

/-- Kaszás–Haller (2020) `L^∞` fundamental-matrix Gram-eigenvalue trajectory bound (`app:R`,
lines 1154–1159, footnote 1): on `EuclideanSpace ℝ ι`, for any `δ > 0`, there exists `ε₀ > 0`
such that for all `0 ≤ ε < ε₀` and trajectories `x0, xε` on `[t₀, t]`,
`‖xε t - x0 t‖ ≤ ε * ((∫ s in t₀..t, √(gramMaxEigenvalue (Φ(t; s, x0 s)))) + δ) * sup ‖g(x0 s)‖`. -/
theorem kaszas_haller_l_infty_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {Kf Kg : ℝ≥0}
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f) (hg_lip : LipschitzWith Kg g)
    (t₀ t : ℝ) (ht : t₀ ≤ t) (x₀ : EuclideanSpace ℝ ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ x0 xε : ℝ → EuclideanSpace ℝ ι,
      x0 t₀ = x₀ → xε t₀ = x₀ →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt x0 (f (x0 s)) s) →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s) →
      ‖xε t - x0 t‖ ≤
        ε * ((∫ s in t₀..t, Real.sqrt (gramMaxEigenvalue (fundamentalMatrix f t s (x0 s)))) + δ) *
          sSup ((fun s ↦ ‖g (x0 s)‖) '' Set.Icc t₀ t) := by
  simpa only [sqrt_gramMaxEigenvalue_eq_opNorm] using
    kaszas_haller_l_infty_bound_opNorm hf_cd hf_lip hg_lip t₀ t ht x₀ hδ

/-- Cauchy–Schwarz-repaired `L²` Kaszás–Haller fundamental-matrix Gram-eigenvalue trajectory bound
(`app:R`, Eq. (B.1) repaired): on `EuclideanSpace ℝ ι`, for any `δ > 0`, there
exists `ε₀ > 0` such that for all `0 ≤ ε < ε₀`,
`‖xε t - x0 t‖ ≤ ε * (√(∫ s in t₀..t, Λ_s^t(x0 s)) + δ) * √(∫ s in t₀..t, ‖g (x0 s)‖^2)`. -/
theorem kaszas_haller_l2_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {Kf Kg : ℝ≥0}
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith Kf f) (hg_lip : LipschitzWith Kg g)
    (t₀ t : ℝ) (ht : t₀ ≤ t) (x₀ : EuclideanSpace ℝ ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ x0 xε : ℝ → EuclideanSpace ℝ ι,
      x0 t₀ = x₀ → xε t₀ = x₀ →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt x0 (f (x0 s)) s) →
      (∀ s ∈ Set.Icc t₀ t, HasDerivAt xε (f (xε s) + ε • g (xε s)) s) →
      ‖xε t - x0 t‖ ≤
        ε * (Real.sqrt (∫ s in t₀..t, gramMaxEigenvalue (fundamentalMatrix f t s (x0 s))) + δ) *
          Real.sqrt (∫ s in t₀..t, ‖g (x0 s)‖ ^ 2) := by
  simpa only [gramMaxEigenvalue_eq_opNorm_sq] using
    kaszas_haller_l2_bound_opNorm hf_cd hf_lip hg_lip t₀ t ht x₀ hδ

/-- Non-asymptotic Alekseev `L²` flow-sensitivity trajectory bound (`app:R`, lines 1175–1189):
comparing `x₁' = F₁(x₁)` and `x₂' = F₂(x₂)` with `x₁ 0 = x₂ 0 = p`, for all `t ∈ [0, T]`,
`‖x₂ t - x₁ t‖ ≤ √(ODE.flowSensitivity t F₁) * √(∫ s in 0..t, ‖F₂ (x₂ s) - F₁ (x₂ s)‖^2)`. -/
theorem ode_trajectory_flowSensitivity_l2_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {Kf : ℝ≥0} {p : E}
    {F₁ F₂ : E → E} {x₁ x₂ : ℝ → E}
    (hF₁_cd : ContDiff ℝ 1 F₁) (hF₁_lip : LipschitzWith Kf F₁)
    (hF₂_cont : ContinuousOn (fun s ↦ F₂ (x₂ s)) (Set.Icc 0 T))
    (hx₁0 : x₁ 0 = p) (hx₂0 : x₂ 0 = p)
    (hx₁ : ∀ s ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ s)) s)
    (hx₂ : ∀ s ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ s)) s) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x₂ t - x₁ t‖ ≤
        Real.sqrt (ODE.flowSensitivity t F₁) *
          Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₂ (x₂ s) - F₁ (x₂ s)‖ ^ 2) := by
  intro t ht
  have hx₁_eq := eq_autFlow_shift_of_hasDerivAt hF₁_lip hx₁0 hx₁ t ht
  simp only [sub_zero] at hx₁_eq
  rw [hx₁_eq]
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hx₂_c : ContinuousOn x₂ (Set.Icc 0 t) :=
    fun s hs ↦ (hx₂ s (hsub hs)).continuousAt.continuousWithinAt
  have hx₂'_c : ContinuousOn (fun s ↦ F₂ (x₂ s)) (Set.Icc 0 t) := hF₂_cont.mono hsub
  have hx₂'_int : IntegrableOn (fun s ↦ F₂ (x₂ s)) (Set.Icc 0 t) :=
    hx₂'_c.integrableOn_compact isCompact_Icc
  have hx₂'_ii : IntervalIntegrable (fun s ↦ F₂ (x₂ s)) volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hx₂'_c).intervalIntegrable
  have hx₂_ac : AbsolutelyContinuousOnInterval x₂ 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hx₂_c).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun s hs ↦ hx₂ s (hsub
        ⟨(min_eq_left ht.1 ▸ hs.1.1.le), (max_eq_right ht.1 ▸ hs.1.2.le)⟩)) hx₂'_ii
  have hx₂_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), HasDerivAt x₂ (F₂ (x₂ s)) s :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hx₂ s (hsub hs)
  have hres_sq : IntegrableOn (fun s ↦ ‖F₂ (x₂ s) - F₁ (x₂ s)‖ ^ 2) (Set.Icc 0 t) :=
    ((hx₂'_c.sub (hF₁_lip.continuous.comp_continuousOn hx₂_c)).norm.pow 2).integrableOn_compact
      isCompact_Icc
  have hsq := ODE.norm_sub_autFlow_sq_le_flowSensitivity_mul hF₁_cd hF₁_lip ht.1
    hx₂_ac hx₂'_int hx₂_ae hres_sq
  rw [hx₂0] at hsq
  have hfs_nn : 0 ≤ ODE.flowSensitivity t F₁ := ODE.flowSensitivity_nonneg ht.1 F₁
  rw [← Real.sqrt_mul hfs_nn]
  exact Real.le_sqrt_of_sq_le hsq

/-- Repaired SINDy trajectory bound (`app:R`, lines 1175–1186): specializing
`kaszas_haller_l2_bound` to `f = F₁` and `F₂ = F₁ + ε g` on `[0, T]` with initial condition
`x₁ 0 = x₂ 0 = p`, for each `t ∈ [0, T]` and `δ > 0` there is `ε₀ > 0` such that for `0 ≤ ε < ε₀`,
`‖x₁ t - x₂ t‖ ≤ ε * (√(∫ s in 0..t, Λ_s^t(x₁ s)) + δ) * √(∫ s in 0..T, ‖g (x₁ s)‖^2)`. -/
theorem ode_trajectory_kaszas_haller_sindy_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ) {Kf Kg : ℝ≥0} (p : EuclideanSpace ℝ ι)
    {F₁ g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF₁_cd : ContDiff ℝ 1 F₁) (hF₁_lip : LipschitzWith Kf F₁) (hg_lip : LipschitzWith Kg g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ ι,
      x₁ 0 = p → x₂ 0 = p →
      (∀ s ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ s)) s) →
      (∀ s ∈ Set.Icc 0 T, HasDerivAt x₂ (F₁ (x₂ s) + ε • g (x₂ s)) s) →
      ‖x₁ t - x₂ t‖ ≤
        ε * (Real.sqrt (∫ s in (0 : ℝ)..t, gramMaxEigenvalue (fundamentalMatrix F₁ t s (x₁ s))) +
          δ) *
          Real.sqrt (∫ s in (0 : ℝ)..T, ‖g (x₁ s)‖ ^ 2) := by
  obtain ⟨ε₀, hε₀_pos, hkh⟩ := kaszas_haller_l2_bound hF₁_cd hF₁_lip hg_lip 0 t ht.1 p hδ
  refine ⟨ε₀, hε₀_pos, fun ε hε_nn hε_lt x₁ x₂ hx₁0 hx₂0 hx₁ hx₂ ↦ ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hbase := hkh ε hε_nn hε_lt x₁ x₂ hx₁0 hx₂0
    (fun s hs ↦ hx₁ s (hsub hs)) (fun s hs ↦ hx₂ s (hsub hs))
  rw [norm_sub_rev]
  have hx₁_c : ContinuousOn x₁ (Set.Icc 0 T) :=
    fun s hs ↦ (hx₁ s hs).continuousAt.continuousWithinAt
  have hg_sq_c : ContinuousOn (fun s ↦ ‖g (x₁ s)‖ ^ 2) (Set.Icc 0 T) :=
    ((hg_lip.continuous.comp_continuousOn hx₁_c).norm).pow 2
  have h1 : IntervalIntegrable (fun s ↦ ‖g (x₁ s)‖ ^ 2) volume 0 t :=
    (hg_sq_c.mono (Set.uIcc_of_le ht.1 ▸ hsub)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ ‖g (x₁ s)‖ ^ 2) volume t T :=
    (hg_sq_c.mono (Set.uIcc_of_le ht.2 ▸ Set.Icc_subset_Icc_left ht.1)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ s in t..T, ‖g (x₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
  have hle_sqrt : Real.sqrt (∫ s in (0 : ℝ)..t, ‖g (x₁ s)‖ ^ 2) ≤
      Real.sqrt (∫ s in (0 : ℝ)..T, ‖g (x₁ s)‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_left hle_sqrt
    (mul_nonneg hε_nn (add_nonneg (Real.sqrt_nonneg _) hδ.le)))

end GronwallRecovery

end Papers.arxiv_2512_14404
