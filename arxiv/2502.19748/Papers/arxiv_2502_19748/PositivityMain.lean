module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19748.CharacteristicExistence
public import Papers.arxiv_2502_19748.CharacteristicUniqueness
public import Papers.arxiv_2502_19748.ContinuousConvergence
public import Papers.arxiv_2502_19748.ModelReductions
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.LeftRight

/-!
# Positivity, Main Theorem, Regularity Along Characteristics, and Table 2 Witness

This module formalizes Section 3.3 (Theorem 1: `thm1` and `thm1_strict_pos_trapezoid` prove
numerical convergence under `ContinuousOn B_tilde (Ici 0)` and `ContinuousOn μ_B (Ici 0)` via
`ContinuousConvergence` with guaranteed non-vacuous commensurable horizons, while
`thm1_oh_convergence_repair` and `thm1_strict_pos_trapezoid_oh_repair` recover the `O(h)` error
rate and dyadic discrepancy bound under `IsPiecewiseSmoothOn B_tilde` and
`IsPiecewiseSmoothOn μ_B`, plus the remark on `C¹` smoothness along characteristics and jump
propagation), Appendices A.7–A.8 (Lemma A.7 and trapezoidal strict positivity of the predator age
density), explicit counterexamples to unqualified positivity and the non-degenerate
positive-prey/positive-birth Section 5 DDE discrepancy witness
`exists_characteristicSolution_compiledDdeMaturationFlux_ne`,
and a joint intended-domain witness for Table 2 of Luis Suarez, Maria K. Cameron, William F.
Fagan, and Doron Levy, *A predator-prey model with age-structured role reversal*
(`arXiv:2502.19748v2`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ## Automatic Existence-Domain Matching and Continuity -/

private lemma isCharacteristicSolution_mono_time {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star T' : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT' : T' ≤ T_star) :
    IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T' B_tilde μ_B u₀ x u :=
  (isCharacteristicSolution_iff ..).mpr ⟨fun _ ht ↦ hsol.integrableOn ⟨ht.1, ht.2.trans hT'⟩,
    fun _ ht ↦ (hsol.hasDerivWithinAt_prey ⟨ht.1, ht.2.trans hT'⟩).mono (Icc_subset_Icc_right hT'),
    fun _ hτ₀ _ ht ↦ (hsol.hasDerivWithinAt_initialCohort hτ₀ ⟨ht.1, ht.2.trans hT'⟩).mono
      (Icc_subset_Icc_right hT'), fun _ ht₀ _ ht ↦ (hsol.hasDerivWithinAt_renewalCohort
      ⟨ht₀.1, ht₀.2.trans hT'⟩ ⟨ht.1, ht.2.trans hT'⟩).mono (Icc_subset_Icc_right hT'),
    fun _ ht ↦ hsol.renewal_boundary ⟨ht.1, ht.2.trans hT'⟩, hsol.prey_init,
    fun _ hτ ↦ hsol.predator_init hτ⟩

/-- Every characteristic solution `(x, u)` on `[0, T_star]` agrees with a local existence
solution constructed with a continuous renewal boundary, giving continuity of `y₁`, `y₂`, and
`t ↦ u t 0` on `(0, T_star]` and its right limit at `0⁺`. -/
theorem isCharacteristicSolution_eq_reconstruct_and_renewal_cont
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) :
    ContinuousOn (fun t ↦ juvenilePop τ_star (u t)) (Icc 0 T_star) ∧
      ContinuousOn (fun t ↦ adultPop τ_star (u t)) (Icc 0 T_star) ∧
      (0 < T_star → ContinuousOn (fun t ↦ u t 0) (Ioc 0 T_star) ∧
        Tendsto (fun t ↦ u t 0) (𝓝[>] 0)
          (𝓝 (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ))) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨?_, ?_, fun h ↦ absurd h (lt_irrefl 0)⟩ <;> exact fun _ ht ↦ by
      rw [Icc_self] at ht ⊢; rw [mem_singleton_iff.mp ht]; exact continuousWithinAt_singleton
  obtain ⟨R₀, _, hR₀⟩ :=
    exists_yNorm_bound_of_isCharacteristicSolution hsol hμB hB_bdd hτ0 hu₀_supp hT
  have hR_lt : |x₀| + (∫ τ in Ici 0, |u₀ τ|) < 2 * R₀ + 1 := by
    have h0 := hR₀ 0 ⟨le_rfl, hT⟩; rw [← hsol.prey_init, setIntegral_congr_fun measurableSet_Ici
      fun _ hτ ↦ congrArg abs (hsol.predator_init hτ).symm]; linarith
  obtain ⟨x_ex, u_ex, hTex_Icc, _, hsol_ex, _, _, hTex_eq, hcont_ex⟩ :=
    lemma_existence r a s b k g ζ μ_M ρ ν τ_star x₀ T_star (2 * R₀ + 1) τ_0max B_tilde μ_B u₀
      hT hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd hR_lt
  have hTex_full : cylinderExitTime T_star (2 * R₀ + 1) x_ex u_ex = T_star := by
    by_contra hne
    obtain ⟨_, hx_ex, hu_ex⟩ := characteristicSolution_unique (isCharacteristicSolution_mono_time
      hsol hTex_Icc.2) hsol_ex hTex_Icc.1 hτ_star hτ0 hu₀_supp hμB hB_meas hB_bdd
    have := hTex_eq (lt_of_le_of_ne hTex_Icc.2 hne)
    rw [← hx_ex _ ⟨hTex_Icc.1, le_rfl⟩, setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦
      congrArg abs (hu_ex _ ⟨hTex_Icc.1, le_rfl⟩ τ hτ).symm] at this; linarith [hR₀ _ hTex_Icc]
  rw [hTex_full] at hsol_ex hcont_ex
  obtain ⟨_, _, hu_eq⟩ :=
    characteristicSolution_unique hsol hsol_ex hT hτ_star hτ0 hu₀_supp hμB hB_meas hB_bdd
  have hcont_u0 : ContinuousOn (fun t ↦ u t 0) (Ioc 0 T_star) :=
    (hcont_ex hT_pos).1.congr fun t ht ↦ hu_eq t ⟨ht.1.le, ht.2⟩ 0 le_rfl
  have htend_u0 : Tendsto (fun t ↦ u t 0) (𝓝[>] 0)
      (𝓝 (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ)) := (hcont_ex hT_pos).2.congr'
    (eventuallyEq_of_mem (inter_mem_nhdsWithin (Ioi 0) (Iic_mem_nhds hT_pos))
      fun t ht ↦ (hu_eq t ⟨ht.1.le, ht.2⟩ 0 le_rfl).symm)
  let b_cont : ℝ → ℝ :=
    fun t ↦ if t = 0 then ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ else u t 0
  have hb_eq : EqOn b_cont (fun t ↦ u t 0) (Ioc 0 T_star) := fun _ hs ↦ ite_eq_right hs.1.ne'
  have hb_cont : ContinuousOn b_cont (Icc 0 T_star) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [← insert_left_Ioc hT, continuousWithinAt_insert_self]
      dsimp only [ContinuousWithinAt]; rw [show b_cont 0 = _ from ite_eq_left rfl]
      exact (htend_u0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun _ hs ↦ (hb_eq hs).symm)
    · exact ((hcont_u0 t ⟨ht_pos, ht.2⟩).congr (fun _ hs ↦ hb_eq hs) (hb_eq
        ⟨ht_pos, ht.2⟩)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Ioi 0, isOpen_Ioi, ht_pos, fun _ h ↦ ⟨h.1, h.2.2⟩⟩)
  have hrp_eq : ∀ t ∈ Icc 0 T_star, ∀ τ ≥ 0,
      u t τ = reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b_cont t τ := fun t ht τ hτ ↦ by
    rw [eq_reconstructPredator_of_isCharacteristicSolution hsol hμB ht hτ,
      reconstructPredator_apply, reconstructPredator_apply]
    split_ifs with _ hτt <;> [rfl;
      exact congrArg (· * _) (hb_eq ⟨sub_pos.mpr hτt, (sub_le_self t hτ).trans ht.2⟩).symm; rfl]
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  refine ⟨(continuousOn_juvenilePop_reconstructPredator g μ_M ρ ν τ_star hT hτ0 hu₀_smooth hu₀_supp
      hx_cont hb_cont hμB).congr (g := fun t ↦ juvenilePop τ_star (u t)) fun t ht ↦ by
        simp only [juvenilePop_apply]; exact setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦
          hrp_eq t ht τ hτ.1,
    (continuousOn_adultPop_reconstructPredator g μ_M ρ ν τ_star hT hτ_star hτ0 hu₀_smooth hu₀_supp
      hx_cont hb_cont hμB).congr (g := fun t ↦ adultPop τ_star (u t)) fun t ht ↦ by
        simp only [adultPop_apply]; exact setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦
          hrp_eq t ht τ (hτ_star.trans hτ), fun _ ↦ ⟨hcont_u0, htend_u0⟩⟩

/-! ## Appendix A.7: Prey Positivity -/

private lemma eq_mul_exp_integral_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T) {y q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 T)) (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (q t * y t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t = y 0 * Real.exp (∫ s in 0..t, q s) := by
  let q_ext : ℝ → ℝ := fun s ↦ q (max 0 (min T s))
  have hq_eq : ∀ s ∈ Icc 0 T, q_ext s = q s :=
    fun _ hs ↦ by dsimp [q_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hq_cont : Continuous q_ext := hq.comp_continuous (continuous_const.max
    (continuous_const.min continuous_id)) fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hG_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt
      (fun σ ↦ y σ * Real.exp (-∫ σ' in 0..σ, q_ext σ')) 0 (Icc 0 T) s := fun s hs ↦ by
    have hF := (intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 s)
      (hq_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hq_cont.continuousAt).neg.exp
    rw [hq_eq s hs] at hF; exact ((hy s hs).mul hF.hasDerivWithinAt).congr_deriv (by ring)
  have hG_eq : y t * Real.exp (-∫ σ in 0..t, q_ext σ) = y 0 := by
    simpa [sub_eq_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' hG_deriv (fun _ _ ↦ norm_zero.le) t ht
  have hFt : (∫ σ in 0..t, q_ext σ) = ∫ s in 0..t, q s := intervalIntegral.integral_congr
    fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; exact hq_eq s ⟨hs.1, hs.2.trans ht.2⟩
  rw [← hFt, ← hG_eq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Integrating-factor representation `x t = x₀ * exp(∫₀ᵗ f(x(σ), u(σ)) dσ)` on `[0, T_star]`. -/
theorem prey_eq_init_mul_exp {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) :
    ContinuousOn (fun t ↦ preyGrowthRate r a s b τ_star (x t) (u t)) (Icc 0 T_star) ∧
      ∀ t ∈ Icc 0 T_star,
        x t = x₀ * Real.exp (∫ σ in 0..t, preyGrowthRate r a s b τ_star (x σ) (u σ)) := by
  obtain ⟨hj_cont, ha_cont, _⟩ := isCharacteristicSolution_eq_reconstruct_and_renewal_cont
    hsol hT hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd
  have hf_cont : ContinuousOn (fun t ↦ preyGrowthRate r a s b τ_star (x t) (u t)) (Icc 0 T_star) :=
    (funext fun _ ↦ preyGrowthRate_apply ..) ▸ ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_prey_of_isCharacteristicSolution hsol))).add
        (continuousOn_const.mul hj_cont)).sub (continuousOn_const.mul ha_cont)
  exact ⟨hf_cont, fun t ht ↦ hsol.prey_init ▸ eq_mul_exp_integral_of_hasDerivWithinAt hT hf_cont
    (fun _ hσ ↦ (hsol.hasDerivWithinAt_prey hσ).congr_deriv (by rw [preyRhs_apply, mul_comm])) ht⟩

/-- Positivity of the prey trajectory `x t > 0` on `[0, T_star]` whenever `x₀ > 0`. -/
theorem lemma_x_pos {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hx₀ : 0 < x₀) :
    ∀ t ∈ Icc 0 T_star, 0 < x t := fun t ht ↦
  (prey_eq_init_mul_exp hsol hT hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd).2 t ht ▸
    mul_pos hx₀ (Real.exp_pos _)

/-- Logarithmic prey state `z t = Real.log (x t)` satisfies `z' = f(e^z, u)` on `[0, T_star]`. -/
theorem hasDerivWithinAt_log_prey {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hx₀ : 0 < x₀) :
    let z : ℝ → ℝ := fun t ↦ Real.log (x t)
    z 0 = Real.log x₀ ∧ (∀ t ∈ Icc 0 T_star, x t = Real.exp (z t)) ∧
      (∀ t ∈ Icc 0 T_star, HasDerivWithinAt z
        (preyGrowthRate r a s b τ_star (Real.exp (z t)) (u t)) (Icc 0 T_star) t) := by
  have hx_pos := lemma_x_pos hsol hT hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd hx₀
  refine ⟨by dsimp only; rw [hsol.prey_init], fun t ht ↦ (Real.exp_log (hx_pos t ht)).symm,
    fun t ht ↦ ((Real.hasDerivAt_log (hx_pos t ht).ne').comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt_prey ht)).congr_deriv (by dsimp only; rw [preyRhs_apply,
        Real.exp_log (hx_pos t ht), ← mul_assoc, inv_mul_cancel₀ (hx_pos t ht).ne', one_mul])⟩

/-! ## Predator Nonnegativity and Appendix A.8 Trapezoidal Positivity -/

private lemma integrableOn_birthRate_mul_local {k ζ : ℝ} (ν τ_star : ℝ) {B₀ x : ℝ}
    {B_tilde u : ℝ → ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (hζ : 0 ≤ ζ)
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hu : IntegrableOn u (Ici 0) volume) :
    IntegrableOn (fun τ ↦ birthRate k ζ ν τ_star B_tilde x τ * u τ) (Ici 0) volume := by
  refine Integrable.mono' (hu.norm.const_mul (k * x + B₀ * (1 - Real.exp (-ζ * x))))
    ((((((contDiff_smoothAdultIndicator ν τ_star (n := 0)).continuous.aestronglyMeasurable.const_mul
      (k * x)).add (hB_meas.mul_const (1 - Real.exp (-ζ * x)))).congr
        (Eventually.of_forall fun _ ↦ (birthRate_apply ..).symm))).mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [Real.norm_eq_abs, abs_mul, birthRate_apply]
  have hsub : 0 ≤ 1 - Real.exp (-ζ * x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hk hx), abs_of_nonneg (smoothAdultIndicator_nonneg ..)]
    exact mul_le_of_le_one_right (mul_nonneg hk hx) (smoothAdultIndicator_le_one ..)
  · rw [abs_mul, abs_of_nonneg hsub]; exact mul_le_mul_of_nonneg_right (hB_bdd τ hτ) hsub

private lemma continuousOn_deathRate_comp {α : Type*} [TopologicalSpace α]
    (g μ_M ρ ν τ_star : ℝ) {μ_B : ℝ → ℝ} {x β : α → ℝ} {S : Set α} (hx : ContinuousOn x S)
    (hβ : ContinuousOn β S) (hβ0 : ∀ p ∈ S, 0 ≤ β p) (hμB : ContinuousOn μ_B (Ici 0)) :
    ContinuousOn (fun p ↦ deathRate g μ_M ρ ν τ_star μ_B (x p) (β p)) S :=
  (funext fun _ ↦ deathRate_apply ..) ▸ (((continuousOn_const.mul hx).mul
    ((contDiff_smoothJuvenileIndicator ν τ_star (n := 0)).continuous.comp_continuousOn hβ)).add
      (hμB.comp hβ hβ0)).add (continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hx)))

private lemma renewal_nonneg_Icc {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ0 : 0 ≤ τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hk : 0 ≤ k) (hζ : 0 ≤ ζ)
    (hB_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ B_tilde τ) (hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ)
    (hx_nn : ∀ t ∈ Icc 0 T_star, 0 ≤ x t) : ∀ t ∈ Icc 0 T_star, 0 ≤ u t 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht; rw [le_antisymm ht.2 ht.1, hsol.predator_init le_rfl]; exact hu₀_nn 0 ⟨le_rfl, hτ0⟩
  obtain ⟨R, hR_nn, hR⟩ :=
    exists_yNorm_bound_of_isCharacteristicSolution hsol hμB hB_bdd hτ0 hu₀_supp hT
  obtain ⟨D_raw, hD⟩ := (isCompact_Icc.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T_star))).exists_bound_of_continuousOn
    (continuousOn_deathRate_comp g μ_M ρ ν τ_star ((continuousOn_prey_of_isCharacteristicSolution
      hsol).comp continuousOn_fst fun _ h ↦ h.1) continuousOn_snd (fun _ h ↦ h.2.1) hμB)
  let B₀ := max hB_bdd.choose 0; let D := max D_raw 0; let B_max := k * R + B₀
  let E_max := Real.exp (D * T_star); let m : ℝ → ℝ := fun t ↦ max 0 (-u t 0)
  have hB₀ : ∀ τ ≥ 0, |B_tilde τ| ≤ B₀ :=
    fun τ hτ ↦ (hB_bdd.choose_spec τ hτ).trans (le_max_left _ _)
  have hu0_int := intervalIntegrable_renewal_of_isCharacteristicSolution hsol hμB hT_pos
  have hm_int : IntervalIntegrable m volume 0 T_star := (funext fun t ↦ (le_total (-u t 0) 0).elim
    (fun h ↦ by dsimp [m]; rw [max_eq_left h, abs_of_nonpos h]; ring)
    (fun h ↦ by dsimp [m]; rw [max_eq_right h, abs_of_nonneg h]; ring) : m = fun t ↦
      (-u t 0 + |-u t 0|) / 2) ▸ ((hu0_int.neg).add hu0_int.neg.abs).div_const 2
  have hm_volt : ∀ t ∈ Icc 0 T_star, m t ≤ (B_max * E_max) * ∫ s in 0..t, m s := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [show m 0 = 0 from max_eq_left (neg_nonpos.mpr (hsol.predator_init le_rfl ▸ hu₀_nn 0
        ⟨le_rfl, hτ0⟩)), intervalIntegral.integral_same, mul_zero]
    let f : ℝ → ℝ := fun τ ↦ birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ
    have hf_int := integrableOn_birthRate_mul_local ν τ_star (hx_nn t ht) hk hζ hB_meas hB₀
      (hsol.integrableOn ht)
    have hsplit : ∫ τ in Ici 0, f τ = (∫ τ in Ico 0 t, f τ) + ∫ τ in Ici t, f τ := by
      rw [← Ico_union_Ici_eq_Ici ht.1, setIntegral_union (Set.disjoint_left.mpr fun _
        (h1 : _ ∈ Ico 0 t) (h2 : _ ∈ Ici t) ↦ not_lt_of_ge h2 h1.2) measurableSet_Ici
        (hf_int.mono_set Ico_subset_Ici_self) (hf_int.mono_set (Ici_subset_Ici.mpr ht.1))]
    have hIci_nn : 0 ≤ ∫ τ in Ici t, f τ := setIntegral_nonneg measurableSet_Ici fun τ hτ ↦
      mul_nonneg (birthRate_nonneg ν τ_star hk hζ (hx_nn t ht) (hB_nn τ (ht.1.trans hτ))) <| by
        rw [← add_sub_cancel t τ, initialCohort_eq_exp hsol hμB (sub_nonneg.mpr hτ) ht]
        exact mul_nonneg ((le_or_gt (τ - t) τ_0max).elim (fun h ↦ hu₀_nn _
          ⟨sub_nonneg.mpr hτ, h⟩) fun h ↦ (hu₀_supp _ h).ge) (Real.exp_pos _).le
    have hm_t : IntervalIntegrable m volume 0 t :=
      hm_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
    have hm_sub : IntervalIntegrable (fun τ ↦ m (t - τ)) volume 0 t := by
      simpa [sub_self, sub_zero] using (hm_t.comp_sub_left t).symm
    have hle_Ico : ∫ τ in Ico 0 t, -(B_max * E_max) * m (t - τ) ≤ ∫ τ in Ico 0 t, f τ := by
      refine setIntegral_mono_on (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (hm_sub.const_mul (-(B_max * E_max)))).congr_set_ae Ico_ae_eq_Ioc)
        (hf_int.mono_set Ico_subset_Ici_self) measurableSet_Ico fun τ hτ ↦ ?_
      have htτ : t - τ ∈ Ioc 0 t := ⟨sub_pos.mpr hτ.2, sub_le_self t hτ.1⟩
      have hren := renewalCohort_eq_exp hsol hμB ⟨htτ.1, htτ.2.trans ht.2⟩ ⟨htτ.2, ht.2⟩
      rw [show t - (t - τ) = τ by ring] at hren
      have hbr_le : birthRate k ζ ν τ_star B_tilde (x t) τ ≤ B_max := birthRate_apply .. ▸
        add_le_add ((mul_le_of_le_one_right (mul_nonneg hk (hx_nn t ht))
          (smoothAdultIndicator_le_one ..)).trans (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hR t ht).1) hk)) ((mul_le_of_le_one_right (hB_nn τ hτ.1)
              (sub_le_self _ (Real.exp_pos _).le)).trans ((le_abs_self _).trans (hB₀ τ hτ.1)))
      have hexp_le : Real.exp (-∫ s in (t - τ)..t,
          deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ))) ≤ E_max := by
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := D)
          (f := fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ))) fun s hs ↦ by
            rw [uIoc_of_le htτ.2] at hs; exact (hD (s, s - (t - τ))
              ⟨⟨htτ.1.le.trans hs.1.le, hs.2.trans ht.2⟩, ⟨sub_nonneg.mpr hs.1.le,
              by linarith [hs.2, ht.2, htτ.1]⟩⟩).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htτ.2)] at hint
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hint.trans
          (mul_le_mul_of_nonneg_left (by linarith [htτ.1, ht.2]) (le_max_right _ _))))
      rw [neg_mul]; refine neg_le.mp ?_
      dsimp [f]; rw [hren, ← mul_assoc, mul_right_comm _ (u (t - τ) 0) _, ← mul_neg]
      exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (mul_nonneg (birthRate_nonneg ν τ_star hk
        hζ (hx_nn t ht) (hB_nn τ hτ.1)) (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hbr_le hexp_le (Real.exp_pos _).le (by dsimp [B_max]; positivity))
        (le_max_left _ _))
    refine max_le (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ le_max_left _ _)) ?_
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left m t,
      sub_self, sub_zero] at hle_Ico
    rw [neg_le, hsol.renewal_boundary ⟨ht_pos, ht.2⟩]; linarith
  have hm_zero := eq_zero_of_volterra_integral_le hT (by positivity) (fun _ _ ↦ le_max_left _ _)
    (fun t ht ↦ max_le hR_nn ((neg_le_abs _).trans (hR t ht).2.1)) hm_int hm_volt
  intro t ht; linarith [hm_zero t ht, le_max_right (0 : ℝ) (-u t 0)]

/-- Nonnegativity of the predator age density `u t τ ≥ 0` on `[0, T_star] × [0, ∞)` when
initial data, prey trajectory, and base birth rate are nonnegative. -/
theorem lemma_u_nonneg {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ0 : 0 ≤ τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hk : 0 ≤ k) (hζ : 0 ≤ ζ)
    (hB_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ B_tilde τ) (hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ)
    (hx_nn : ∀ t ∈ Icc 0 T_star, 0 ≤ x t) : ∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u t τ := by
  have hu0_nn := renewal_nonneg_Icc hsol hT hτ0 hu₀_supp hμB hB_meas hB_bdd hk hζ hB_nn hu₀_nn hx_nn
  intro t ht τ hτ; rcases lt_or_ge τ t with hlt | hge
  · have htτ : t - τ ∈ Ioc 0 T_star := ⟨sub_pos.mpr hlt, (sub_le_self t hτ).trans ht.2⟩
    rw [← show t - (t - τ) = τ by ring, renewalCohort_eq_exp hsol hμB htτ
      ⟨sub_le_self t hτ, ht.2⟩]
    exact mul_nonneg (hu0_nn (t - τ) ⟨htτ.1.le, htτ.2⟩) (Real.exp_pos _).le
  · rw [← add_sub_cancel t τ, initialCohort_eq_exp hsol hμB (sub_nonneg.mpr hge) ht]
    exact mul_nonneg ((le_or_gt (τ - t) τ_0max).elim (fun h ↦ hu₀_nn _ ⟨sub_nonneg.mpr hge, h⟩)
      fun h ↦ (hu₀_supp _ h).ge) (Real.exp_pos _).le

/-- Appendix A.8 trapezoidal strict positivity: if `u₀ > 0` on `[0, τ_0max)`, `x > 0` on
`[0, T_star]`, and either `k > 0` or `ζ > 0 ∧ B_tilde > 0`, then `u t τ > 0` on the trapezoid
`{(t, τ) | t ∈ [0, T_star] ∧ τ ∈ [0, τ_0max + t)}`. -/
theorem lemma_u_pos_trapezoid {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0_pos : 0 < τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hu₀_pos : ∀ τ ∈ Ico 0 τ_0max, 0 < u₀ τ) (hx_pos : ∀ t ∈ Icc 0 T_star, 0 < x t)
    (hk : 0 ≤ k) (hζ_nn : 0 ≤ ζ) (hB_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ B_tilde τ)
    (hpos_src : 0 < k ∨ (0 < ζ ∧ ∀ τ : ℝ, 0 ≤ τ → 0 < B_tilde τ)) :
    ∀ t ∈ Icc 0 T_star, ∀ τ ∈ Ico 0 (maxAge τ_0max t), 0 < u t τ := by
  have hinit_pos : ∀ t ∈ Icc 0 T_star, ∀ τ ∈ Ico t (maxAge τ_0max t), 0 < u t τ := fun t ht τ hτ ↦
    by rw [← add_sub_cancel t τ, initialCohort_eq_exp hsol hμB (sub_nonneg.mpr hτ.1) ht]; exact
      mul_pos (hu₀_pos _ ⟨sub_nonneg.mpr hτ.1, by linarith [maxAge_apply τ_0max t ▸ hτ.2]⟩)
        (Real.exp_pos _)
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht τ hτ; rw [le_antisymm ht.2 ht.1] at hτ ⊢; exact hinit_pos 0 ⟨le_rfl, le_rfl⟩ τ hτ
  have hB₀ : ∀ τ ≥ 0, |B_tilde τ| ≤ max hB_bdd.choose 0 :=
    fun τ hτ ↦ (hB_bdd.choose_spec τ hτ).trans (le_max_left _ _)
  have hbirth_pos : ∀ t ∈ Icc 0 T_star, (∀ τ ∈ Ioo 0 (maxAge τ_0max t), 0 < u t τ) →
      0 < ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ := fun t ht hu_trap ↦ by
    have hf_ae_nn : 0 ≤ᵐ[volume.restrict (Ici 0)]
        fun τ ↦ birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae (ae_iff.mpr (by simp) :
        ∀ᵐ τ : ℝ ∂volume, τ ≠ 0), ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ τ : ℝ ∂volume,
        τ ≠ t + τ_0max)] with τ hτ_ge hτ_0 hτ_m
      exact mul_nonneg (birthRate_nonneg ν τ_star hk hζ_nn (hx_pos t ht).le (hB_nn τ hτ_ge))
        ((lt_or_gt_of_ne hτ_m).elim (fun _ ↦ (hu_trap τ ⟨lt_of_le_of_ne hτ_ge hτ_0.symm, by
          rwa [maxAge_apply, add_comm]⟩).le) fun _ ↦ (predator_eq_zero_of_gt_maxAge hsol hμB
            hτ0_pos.le hu₀_supp ht (by rw [maxAge_apply]; linarith)).ge)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hf_ae_nn (integrableOn_birthRate_mul_local ν τ_star
      (hx_pos t ht).le hk hζ_nn hB_meas hB₀ (hsol.integrableOn ht))]
    refine (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos, maxAge_apply]; linarith [ht.1] :
      0 < volume (Ioo 0 (maxAge τ_0max t))).trans_le (measure_mono fun τ hτ ↦ ⟨(mul_pos
      (hpos_src.elim (fun hk_pos ↦ birthRate_pos_of_k_pos ν τ_star hk_pos hζ_nn (hx_pos t ht)
        (hB_nn τ hτ.1.le)) fun ⟨hζ_pos, hB_pos⟩ ↦ birthRate_pos_of_B_tilde_pos ν τ_star hk hζ_pos
        (hx_pos t ht) (hB_pos τ hτ.1.le)) (hu_trap τ hτ)).ne', hτ.1.le⟩)
  have h_ren := (isCharacteristicSolution_eq_reconstruct_and_renewal_cont hsol hT hτ_star hτ0_pos.le
    hu₀_smooth hu₀_supp hμB hB_meas hB_bdd).2.2 hT_pos
  have hu_bdr_pos : ∀ t ∈ Ioc 0 T_star, 0 < u t 0 := by
    by_contra hneg; push Not at hneg
    let S : Set ℝ := {s ∈ Ioc 0 T_star | u s 0 ≤ 0}; let t₀ := sInf S
    have hS : S.Nonempty := hneg; have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
    let L₀ := ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ
    have hL₀_pos : 0 < L₀ := (hsol.prey_init ▸ hbirth_pos 0 ⟨le_rfl, hT⟩ fun τ hτ ↦ by
      rw [hsol.predator_init hτ.1.le]; exact hu₀_pos τ ⟨hτ.1.le, hτ.2.trans_eq (maxAge_zero _)⟩
      ).trans_eq (setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by rw [hsol.predator_init hτ])
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_ren.2 (L₀ / 2) (half_pos hL₀_pos)
    have ht₀_Ioc : t₀ ∈ Ioc 0 T_star := ⟨hδ_pos.trans_le (le_csInf hS fun s hs ↦ by
      by_contra hlt; push Not at hlt
      have hdist := hδ hs.1.1 (by simpa [Real.dist_eq, abs_of_pos hs.1.1] using hlt)
      rw [Real.dist_eq] at hdist; linarith [neg_le_abs (u s 0 - L₀), abs_lt.mp hdist, hs.2]),
      (csInf_le hS_bdd hS.some_mem).trans hS.some_mem.1.2⟩
    obtain ⟨seq, _, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf hS hS_bdd
    have ht₀_le0 : u t₀ 0 ≤ 0 := le_of_tendsto ((h_ren.1 t₀ ht₀_Ioc).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim <| Eventually.of_forall
        fun n ↦ (hseq_mem n).1) (Eventually.of_forall fun n ↦ (hseq_mem n).2)
    have h_gt0 := hbirth_pos t₀ ⟨ht₀_Ioc.1.le, ht₀_Ioc.2⟩ fun τ hτ ↦ (lt_or_ge τ t₀).elim
      (fun hlt ↦ by have hs : t₀ - τ ∈ Ioo 0 t₀ := ⟨sub_pos.mpr hlt, sub_lt_self t₀ hτ.1⟩
                    rw [← show t₀ - (t₀ - τ) = τ by ring, renewalCohort_eq_exp hsol hμB
                      ⟨hs.1, hs.2.le.trans ht₀_Ioc.2⟩ ⟨hs.2.le, ht₀_Ioc.2⟩]
                    exact mul_pos (by_contra fun hs_le ↦ not_le_of_gt hs.2 (csInf_le hS_bdd
                      ⟨⟨hs.1, hs.2.le.trans ht₀_Ioc.2⟩, not_lt.mp hs_le⟩)) (Real.exp_pos _))
      fun hge ↦ hinit_pos t₀ ⟨ht₀_Ioc.1.le, ht₀_Ioc.2⟩ τ ⟨hge, hτ.2⟩
    rw [← hsol.renewal_boundary ht₀_Ioc] at h_gt0; linarith
  intro t ht τ hτ; rcases lt_or_ge τ t with hlt | hge
  · have htτ : t - τ ∈ Ioc 0 T_star := ⟨sub_pos.mpr hlt, (sub_le_self t hτ.1).trans ht.2⟩
    rw [← show t - (t - τ) = τ by ring, renewalCohort_eq_exp hsol hμB htτ
      ⟨sub_le_self t hτ.1, ht.2⟩]; exact mul_pos (hu_bdr_pos (t - τ) htτ) (Real.exp_pos _)
  · exact hinit_pos t ht τ ⟨hge, hτ.2⟩

/-! ## Section 3.3: Main Theorem, Sharp Repair, and Counterexamples -/

private lemma exists_rat_commensurable_horizon {T_exit τ_star τ_0max : ℝ}
    (hT : 0 < T_exit) (hτ_star : 0 < τ_star) (hτ0 : 0 ≤ τ_0max) :
    ∃ T_star ∈ Ioc 0 T_exit,
      ∀ h_max : ℝ, 0 < h_max →
        ∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧
          (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
          0 < n ∧ (n : ℝ) * h ≤ T_star := by
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (div_lt_div_of_pos_right (lt_add_of_pos_right τ_0max hT) hτ_star)
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := (div_nonneg hτ0 hτ_star.le).trans_lt hq_lo
  have hq_pos : 0 < q := Rat.cast_pos.mp hq_real_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let p : ℕ := q.num.natAbs
  let d : ℕ := q.den
  have hp_pos : 0 < p := Int.natAbs_pos.mpr hnum_pos.ne'
  have hd_pos : 0 < d := q.den_pos
  have hp_eq : (p : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hq_eq : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
    rw [Rat.cast_def, ← hp_eq, Int.cast_natCast]
  let T_star : ℝ := (q : ℝ) * τ_star - τ_0max
  have hT_pos : 0 < T_star := sub_pos.mpr ((div_lt_iff₀ hτ_star).mp hq_lo)
  have hT_lt : T_star < T_exit := by
    have h1 := (lt_div_iff₀ hτ_star).mp hq_hi
    dsimp [T_star]; linarith
  refine ⟨T_star, ⟨hT_pos, hT_lt.le⟩, fun h_max hh_max ↦ ?_⟩
  obtain ⟨k_m, hk_m⟩ := exists_nat_one_div_lt (div_pos (lt_min hh_max hT_pos) hτ_star)
  let m : ℕ := k_m + 1
  let h : ℝ := τ_star / ((m * d : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.succ_pos k_m
  have hmd_pos : 0 < m * d := Nat.mul_pos hm_pos hd_pos
  have hh_pos : 0 < h := div_pos hτ_star (Nat.cast_pos.mpr hmd_pos)
  have hh_le_min : h ≤ min h_max T_star := by
    have hm_le : (m : ℝ) ≤ ((m * d : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right m hd_pos
    have h1 : h ≤ τ_star / (m : ℝ) :=
      div_le_div_of_nonneg_left hτ_star.le (Nat.cast_pos.mpr hm_pos) hm_le
    have h2 : τ_star / (m : ℝ) < min h_max T_star := by
      have hkm : 1 / (m : ℝ) < min h_max T_star / τ_star := by
        dsimp [m]; push_cast; exact hk_m
      have hmul := mul_lt_mul_of_pos_left hkm hτ_star
      rwa [mul_one_div, mul_div_cancel₀ _ hτ_star.ne'] at hmul
    exact h1.trans h2.le
  refine ⟨h, m * d, m * p, 1, hh_pos, hh_le_min.trans (min_le_left _ _),
    Nat.mul_pos hm_pos hp_pos, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hmd_pos.ne'), ?_,
    Nat.zero_lt_one, by simpa using hh_le_min.trans (min_le_right _ _)⟩
  dsimp [h]; rw [maxAge_apply]; dsimp [T_star]; rw [hq_eq]; push_cast
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  field_simp; ring

private lemma isPiecewiseSmoothOn_mono_right {f : ℝ → ℝ} {d b : ℝ}
    (hd : 0 ≤ d) (hdb : d ≤ b) (hf : IsPiecewiseSmoothOn f 0 b) :
    IsPiecewiseSmoothOn f 0 d := by
  classical
  rw [isPiecewiseSmoothOn_iff]; intro _
  obtain ⟨⟨M, hM⟩, P, h0P, hbP, hPs, hPadj⟩ := (isPiecewiseSmoothOn_iff f 0 b).mp hf (hd.trans hdb)
  let P' : Finset ℝ := insert d (P.filter (· ≤ d))
  have h0P' : (0 : ℝ) ∈ P' := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h0P, hd⟩)
  have hdP' : d ∈ P' := Finset.mem_insert_self d _
  have hPs' : ∀ p ∈ P', p ∈ Icc 0 d := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hd, le_rfl⟩
    · obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
      exact ⟨(hPs p hpP).1, hpd⟩
  refine ⟨⟨M, fun x hx ↦ hM x ⟨hx.1, hx.2.trans hdb⟩⟩, P', h0P', hdP', hPs', ?_⟩
  intro u huP' v hvP' huv hadj'
  have hv_le_d : v ≤ d := (hPs' v hvP').2
  have hu_lt_d : u < d := huv.trans_le hv_le_d
  have huP : u ∈ P := by
    rcases Finset.mem_insert.mp huP' with rfl | huP'
    · exact absurd hu_lt_d (lt_irrefl _)
    · exact (Finset.mem_filter.mp huP').1
  by_cases hvP : v ∈ P
  · have hadj : ∀ w ∈ P, ¬ (u < w ∧ w < v) := fun w hwP ⟨huw, hwv⟩ ↦
      hadj' w (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwP, hwv.le.trans hv_le_d⟩))
        ⟨huw, hwv⟩
    exact hPadj u huP v hvP huv hadj
  · have hvd : v = d := by
      rcases Finset.mem_insert.mp hvP' with rfl | hvP'
      · rfl
      · exact absurd (Finset.mem_filter.mp hvP').1 hvP
    subst v
    have hdb_lt : d < b := lt_of_le_of_ne hdb fun he ↦ hvP (he ▸ hbP)
    let S : Finset ℝ := P.filter (d < ·)
    have hS : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbP, hdb_lt⟩⟩
    obtain ⟨hv₀P, hdv₀⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hadj : ∀ w ∈ P, ¬ (u < w ∧ w < S.min' hS) := fun w hwP ⟨huw, hwv₀⟩ ↦ by
      rcases le_or_gt w d with hwd | hdw
      · have hwd_lt : w < d := lt_of_le_of_ne hwd fun he ↦ hvP (he ▸ hwP)
        exact hadj' w (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwP, hwd⟩)) ⟨huw, hwd_lt⟩
      · exact not_lt_of_ge (Finset.min'_le S w (Finset.mem_filter.mpr ⟨hwP, hdw⟩)) hwv₀
    obtain ⟨g, hgC1, hfg⟩ := hPadj u huP (S.min' hS) hv₀P (hu_lt_d.trans hdv₀) hadj
    exact ⟨g, hgC1.mono (Icc_subset_Icc_right hdv₀.le), hfg.mono (Ioo_subset_Ioo_right hdv₀.le)⟩

/-- Section 3.3 Theorem 1: existence, uniqueness, prey positivity, predator
nonnegativity, compact age support on `[0, T_star]` with guaranteed commensurable horizons,
and global convergence and dyadic Cauchy convergence in `PreyPredatorSpace` under continuity
alone of `B_tilde` and `μ_B`. -/
theorem thm1 {r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max : ℝ} {B_tilde μ_B u₀ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ_star : 0 < τ_star) (hζ : 0 < ζ) (hx₀ : 0 < x₀) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) (hk : 0 ≤ k)
    (hB_cont : ContinuousOn B_tilde (Ici 0)) (hB_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < B_tilde τ)
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) :
    0 < ν → 0 < ρ → 0 < r → 0 < a → 0 < s → 0 < b → 0 < μ_M → 0 ≤ g →
    (∀ τ : ℝ, 0 ≤ τ → 0 < μ_B τ) →
    ∃ T_star ∈ Icc 0 T, (0 < T → 0 < T_star) ∧ ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
      (∀ x₂ u₂,
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂ →
          (∀ t ∈ Icc 0 T_star, yNorm x u x₂ u₂ t = 0) ∧ (∀ t ∈ Icc 0 T_star, x t = x₂ t) ∧
            (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u t τ = u₂ t τ)) ∧
      (∀ t ∈ Icc 0 T_star, 0 < x t) ∧ (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u t τ) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t < τ → u t τ = 0) ∧
      (0 < T_star →
        (∀ h_max : ℝ, 0 < h_max →
          ∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧
            (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
            0 < n ∧ (n : ℝ) * h ≤ T_star) ∧
        (∀ ε > 0, ∃ h_max : ℝ, 0 < h_max ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
            ∀ n : ℕ, (n : ℝ) * h ≤ T_star →
              ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ ε) ∧
        (∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₂ →
          (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
          ∀ ⦃n : ℕ⦄, (n : ℝ) * h ≤ T_star →
            Tendsto (fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))))
              atTop
              (𝓝 (exactStateLp (maxAge τ_0max T_star)
                (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) ∧
            CauchySeq (fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n)))))) := by
  intro _ _ _ _ _ _ _ _ _
  obtain ⟨x, u, hTex_Icc, hTex_pos, hsol_ex, _, _, _, _⟩ := lemma_existence_of_continuousOn
    r a s b k g ζ μ_M ρ ν τ_star x₀ T (|x₀| + (∫ τ in Ici 0, |u₀ τ|) + 1) τ_0max B_tilde μ_B u₀
    hT hτ_star.le hτ0 hu₀_smooth hu₀_supp hμB_cont hB_cont hB_bdd (by linarith)
  obtain ⟨T_star, hTstar_le, hTstar_nn, hTstar_pos, hcomm⟩ :
      ∃ T_star : ℝ, T_star ≤ cylinderExitTime T (|x₀| + (∫ τ in Ici 0, |u₀ τ|) + 1) x u ∧
        0 ≤ T_star ∧ (0 < T → 0 < T_star) ∧
        (0 < T_star → ∀ h_max : ℝ, 0 < h_max →
          ∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧
            (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
            0 < n ∧ (n : ℝ) * h ≤ T_star) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact ⟨0, hTex_Icc.1, le_rfl, fun h ↦ absurd h (lt_irrefl 0),
        fun h ↦ absurd h (lt_irrefl 0)⟩
    · obtain ⟨T_star, hIoc, hcomm⟩ :=
        exists_rat_commensurable_horizon (hTex_pos hT_pos) hτ_star hτ0
      exact ⟨T_star, hIoc.2, hIoc.1.le, fun _ ↦ hIoc.1, fun _ ↦ hcomm⟩
  have hsol := isCharacteristicSolution_mono_time hsol_ex hTstar_le
  have hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)) :=
    hB_cont.aestronglyMeasurable measurableSet_Ici
  have hx_pos := lemma_x_pos hsol hTstar_nn hτ_star.le hτ0 hu₀_smooth hu₀_supp
    hμB_cont hB_meas hB_bdd hx₀
  exact ⟨T_star, ⟨hTstar_nn, hTstar_le.trans hTex_Icc.2⟩, hTstar_pos, x, u, hsol,
    fun _ _ hsol₂ ↦ lemma_unique hsol hsol₂ hTstar_nn hτ_star.le hτ0 hu₀_supp hB_cont hμB_cont
      hB_bdd, hx_pos, lemma_u_nonneg hsol hTstar_nn hτ0 hu₀_supp hμB_cont
      hB_meas hB_bdd hk hζ.le (fun τ hτ ↦ (hB_pos τ hτ).le)
      hu₀_nn fun t ht ↦ (hx_pos t ht).le, fun _ ht _ hτ ↦
      predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp ht hτ,
    fun hTs_pos ↦ ⟨hcomm hTs_pos, eulerTrajectory_continuous_convergence hTs_pos hτ_star.le hτ0
      hu₀_smooth hu₀_supp hB_cont hB_bdd hμB_cont hsol,
      fun {h N₁ N₂} hh hN₂ hN1τ hN2τ {n} hn ↦ tendsto_dyadic_eulerTrajectory_of_continuous
        hTs_pos hτ_star.le hτ0 hu₀_smooth hu₀_supp hB_cont hB_bdd
        hμB_cont hsol hh hN₂ hN1τ hN2τ hn⟩⟩

/-- Sharp trapezoidal positivity repair of Theorem 1: assuming `0 < τ_0max` and `u₀ > 0` on
`[0, τ_0max)`, `u t τ > 0` on `{(t, τ) | t ∈ [0, T_star], τ ∈ [0, maxAge τ_0max t)}`, vanishes
for `maxAge τ_0max t ≤ τ` whenever `u₀` vanishes on `[τ_0max, ∞)`, and satisfies continuous
numerical convergence and dyadic Cauchy convergence in `PreyPredatorSpace`. -/
theorem thm1_strict_pos_trapezoid {r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max : ℝ}
    {B_tilde μ_B u₀ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ_star : 0 < τ_star) (hζ : 0 < ζ) (hx₀ : 0 < x₀) (hτ0_pos : 0 < τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) (hu₀_pos : ∀ τ ∈ Ico 0 τ_0max, 0 < u₀ τ) (hk : 0 ≤ k)
    (hB_cont : ContinuousOn B_tilde (Ici 0)) (hB_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < B_tilde τ)
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) :
    0 < ν → 0 < ρ → 0 < r → 0 < a → 0 < s → 0 < b → 0 < μ_M → 0 ≤ g →
    (∀ τ : ℝ, 0 ≤ τ → 0 < μ_B τ) →
    ∃ T_star ∈ Icc 0 T, (0 < T → 0 < T_star) ∧ ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
      (∀ x₂ u₂,
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂ →
          (∀ t ∈ Icc 0 T_star, yNorm x u x₂ u₂ t = 0) ∧ (∀ t ∈ Icc 0 T_star, x t = x₂ t) ∧
            (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u t τ = u₂ t τ)) ∧
      (∀ t ∈ Icc 0 T_star, 0 < x t) ∧ (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u t τ) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ ∈ Ico 0 (maxAge τ_0max t), 0 < u t τ) ∧
      ((∀ τ, τ_0max ≤ τ → u₀ τ = 0) →
        ∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t ≤ τ → u t τ = 0) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t < τ → u t τ = 0) ∧
      (0 < T_star →
        (∀ h_max : ℝ, 0 < h_max →
          ∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧
            (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
            0 < n ∧ (n : ℝ) * h ≤ T_star) ∧
        (∀ ε > 0, ∃ h_max : ℝ, 0 < h_max ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
            ∀ n : ℕ, (n : ℝ) * h ≤ T_star →
              ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ ε) ∧
        (∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₂ →
          (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
          ∀ ⦃n : ℕ⦄, (n : ℝ) * h ≤ T_star →
            Tendsto (fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))))
              atTop
              (𝓝 (exactStateLp (maxAge τ_0max T_star)
                (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) ∧
            CauchySeq (fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n)))))) := by
  intro hν hρ hr ha hs hb hμM hg hμB_pos
  obtain ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, huniq, hx_pos, hu_nn, hsupp, hconv⟩ :=
    thm1 hT hτ_star hζ hx₀ hτ0_pos.le hu₀_smooth hu₀_supp hu₀_nn hk hB_cont hB_pos hB_bdd hμB_cont
      hν hρ hr ha hs hb hμM hg hμB_pos
  exact ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, huniq, hx_pos, hu_nn, lemma_u_pos_trapezoid hsol
    hTs_Icc.1 hτ_star.le hτ0_pos hu₀_smooth hu₀_supp hμB_cont
    (hB_cont.aestronglyMeasurable measurableSet_Ici) hB_bdd hu₀_pos hx_pos hk hζ.le (fun τ hτ ↦
      (hB_pos τ hτ).le) (Or.inr ⟨hζ, hB_pos⟩), fun hu₀_ge _ ht _ hτ ↦
    predator_eq_zero_of_ge_maxAge hsol hμB_cont hτ0_pos.le hu₀_ge ht hτ, hsupp,
    hconv⟩

/-- Sharp `O(h)` convergence repair of Theorem 1: adding `IsPiecewiseSmoothOn B_tilde 0 (maxAge
τ_0max T)` and `IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T)` yields non-vacuous commensurable
horizons, the uniform `O(h)` Forward-Euler error bound, dyadic `O(h)` Cauchy discrepancy, and
dyadic convergence in `PreyPredatorSpace`. -/
theorem thm1_oh_convergence_repair {r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max : ℝ}
    {B_tilde μ_B u₀ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ_star : 0 < τ_star) (hζ : 0 < ζ) (hx₀ : 0 < x₀) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) (hk : 0 ≤ k)
    (hB_cont : ContinuousOn B_tilde (Ici 0)) (hB_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < B_tilde τ)
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) :
    0 < ν → 0 < ρ → 0 < r → 0 < a → 0 < s → 0 < b → 0 < μ_M → 0 ≤ g →
    (∀ τ : ℝ, 0 ≤ τ → 0 < μ_B τ) →
    IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T) →
    IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T) →
    ∃ T_star ∈ Icc 0 T, (0 < T → 0 < T_star) ∧ ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
      (∀ x₂ u₂,
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂ →
          (∀ t ∈ Icc 0 T_star, yNorm x u x₂ u₂ t = 0) ∧ (∀ t ∈ Icc 0 T_star, x t = x₂ t) ∧
            (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u t τ = u₂ t τ)) ∧
      (∀ t ∈ Icc 0 T_star, 0 < x t) ∧ (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u t τ) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t < τ → u t τ = 0) ∧
      (0 < T_star →
        (∀ h_max : ℝ, 0 < h_max →
          ∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧
            (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
            0 < n ∧ (n : ℝ) * h ≤ T_star) ∧
        (∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
            ∀ n : ℕ, (n : ℝ) * h ≤ T_star →
              ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h) ∧
        (∃ h_max C : ℝ, 0 < h_max ∧ 0 ≤ C ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → ∀ (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_star),
            ∀ n p : ℕ, (n : ℝ) * h ≤ T_star →
              let approx := fun q : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
                (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
                  (2 ^ q * N₂) x₀ u₀ (2 ^ q * n))
                (piecewiseLinearAge (h / 2 ^ q) (2 ^ q * N₂)
                  (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
                    (2 ^ q * N₂) x₀ u₀ (2 ^ q * n)))
              approx 0 = hN2τ ▸
                eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n ∧
              ‖approx p - approx 0‖ ≤ C * h) ∧
        (∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₂ →
          (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
          ∀ ⦃n : ℕ⦄, (n : ℝ) * h ≤ T_star →
            let approx := fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n)))
            Tendsto approx atTop (𝓝 (exactStateLp (maxAge τ_0max T_star)
              (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) ∧ CauchySeq approx)) := by
  intro hν hρ hr ha hs hb hμM hg hμB_pos hB_sm hμB_sm
  obtain ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, huniq, hx_pos, hu_nn, hsupp, hconv⟩ :=
    thm1 hT hτ_star hζ hx₀ hτ0 hu₀_smooth hu₀_supp hu₀_nn hk hB_cont hB_pos hB_bdd hμB_cont
      hν hρ hr ha hs hb hμM hg hμB_pos
  refine ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, huniq, hx_pos, hu_nn, hsupp, fun hT_pos ↦ ?_⟩
  have hmax_nn : 0 ≤ maxAge τ_0max T_star := by rw [maxAge_apply]; linarith [hτ0, hTs_Icc.1]
  have hmax_le : maxAge τ_0max T_star ≤ maxAge τ_0max T := by
    rw [maxAge_apply, maxAge_apply]; linarith [hTs_Icc.2]
  have hB_sm' := isPiecewiseSmoothOn_mono_right hmax_nn hmax_le hB_sm
  have hμB_sm' := isPiecewiseSmoothOn_mono_right hmax_nn hmax_le hμB_sm
  exact ⟨(hconv hT_pos).1,
    eulerTrajectory_convergence_rate hT_pos hτ_star.le hτ0 hu₀_smooth hu₀_supp hB_sm'
      hμB_cont hμB_sm' hsol,
    eulerTrajectory_dyadic_cauchy hT_pos hτ_star.le hτ0 hu₀_smooth hu₀_supp hB_sm'
      hμB_cont hμB_sm' hsol,
    fun {h N₁ N₂} hh hN₂ hN1τ hN2τ {n} hn ↦ tendsto_dyadic_eulerTrajectory hT_pos hτ_star.le hτ0
      hu₀_smooth hu₀_supp hB_sm' hμB_cont hμB_sm' hsol hh hN₂ hN1τ hN2τ hn⟩

/-- Sharp trapezoidal positivity and `O(h)` convergence repair of Theorem 1: combines
trapezoidal strict positivity (`0 < u t τ` for `τ < maxAge τ_0max t`) with the uniform `O(h)`
error bound, dyadic `O(h)` Cauchy discrepancy, and dyadic convergence under `IsPiecewiseSmoothOn`
for `B_tilde` and `μ_B`. -/
theorem thm1_strict_pos_trapezoid_oh_repair {r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max : ℝ}
    {B_tilde μ_B u₀ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ_star : 0 < τ_star) (hζ : 0 < ζ) (hx₀ : 0 < x₀) (hτ0_pos : 0 < τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) (hu₀_pos : ∀ τ ∈ Ico 0 τ_0max, 0 < u₀ τ) (hk : 0 ≤ k)
    (hB_cont : ContinuousOn B_tilde (Ici 0)) (hB_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < B_tilde τ)
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) :
    0 < ν → 0 < ρ → 0 < r → 0 < a → 0 < s → 0 < b → 0 < μ_M → 0 ≤ g →
    (∀ τ : ℝ, 0 ≤ τ → 0 < μ_B τ) →
    IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T) →
    IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T) →
    ∃ T_star ∈ Icc 0 T, (0 < T → 0 < T_star) ∧ ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
      (∀ x₂ u₂,
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂ →
          (∀ t ∈ Icc 0 T_star, yNorm x u x₂ u₂ t = 0) ∧ (∀ t ∈ Icc 0 T_star, x t = x₂ t) ∧
            (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u t τ = u₂ t τ)) ∧
      (∀ t ∈ Icc 0 T_star, 0 < x t) ∧ (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u t τ) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ ∈ Ico 0 (maxAge τ_0max t), 0 < u t τ) ∧
      ((∀ τ, τ_0max ≤ τ → u₀ τ = 0) →
        ∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t ≤ τ → u t τ = 0) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t < τ → u t τ = 0) ∧
      (0 < T_star →
        (∀ h_max : ℝ, 0 < h_max →
          ∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧
            (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
            0 < n ∧ (n : ℝ) * h ≤ T_star) ∧
        (∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
            ∀ n : ℕ, (n : ℝ) * h ≤ T_star →
              ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h) ∧
        (∃ h_max C : ℝ, 0 < h_max ∧ 0 ≤ C ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → ∀ (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_star),
            ∀ n p : ℕ, (n : ℝ) * h ≤ T_star →
              let approx := fun q : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
                (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
                  (2 ^ q * N₂) x₀ u₀ (2 ^ q * n))
                (piecewiseLinearAge (h / 2 ^ q) (2 ^ q * N₂)
                  (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ q) (2 ^ q * N₁)
                    (2 ^ q * N₂) x₀ u₀ (2 ^ q * n)))
              approx 0 = hN2τ ▸
                eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n ∧
              ‖approx p - approx 0‖ ≤ C * h) ∧
        (∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₂ →
          (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
          ∀ ⦃n : ℕ⦄, (n : ℝ) * h ≤ T_star →
            let approx := fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n)))
            Tendsto approx atTop (𝓝 (exactStateLp (maxAge τ_0max T_star)
              (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) ∧ CauchySeq approx)) := by
  intro hν hρ hr ha hs hb hμM hg hμB_pos hB_sm hμB_sm
  obtain ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, huniq, hx_pos, hu_nn, hsupp, hconv⟩ :=
    thm1_oh_convergence_repair hT hτ_star hζ hx₀ hτ0_pos.le hu₀_smooth hu₀_supp hu₀_nn hk hB_cont
      hB_pos hB_bdd hμB_cont hν hρ hr ha hs hb hμM hg hμB_pos hB_sm hμB_sm
  exact ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, huniq, hx_pos, hu_nn, lemma_u_pos_trapezoid hsol
    hTs_Icc.1 hτ_star.le hτ0_pos hu₀_smooth hu₀_supp hμB_cont
    (hB_cont.aestronglyMeasurable measurableSet_Ici) hB_bdd hu₀_pos hx_pos hk hζ.le (fun τ hτ ↦
      (hB_pos τ hτ).le) (Or.inr ⟨hζ, hB_pos⟩), fun hu₀_ge _ ht _ hτ ↦
    predator_eq_zero_of_ge_maxAge hsol hμB_cont hτ0_pos.le hu₀_ge ht hτ, hsupp,
    hconv⟩

/-- Genuine-carrier counterexample to unqualified strict positivity in Theorem 1: with `u₀ ≡ 0`,
all standing hypotheses hold and `u' t τ = 0` for every solution on `[0, T_star] ⊆ [0, 1]`. -/
theorem thm1_counterexample_zero_u0 :
    let r : ℝ := 1; let a : ℝ := 1; let s : ℝ := 1; let b : ℝ := 1; let k : ℝ := 1
    let g : ℝ := 1; let ζ : ℝ := 1; let μ_M : ℝ := 1; let ρ : ℝ := 1; let ν : ℝ := 1
    let τ_star : ℝ := 1; let x₀ : ℝ := 0.5; let T : ℝ := 1; let τ_0max : ℝ := 1
    let B_tilde : ℝ → ℝ := fun _ ↦ 1; let μ_B : ℝ → ℝ := fun _ ↦ 1; let u₀ : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun t ↦ r * x₀ / (a * x₀ + (r - a * x₀) * Real.exp (-r * t))
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (0 ≤ T ∧ 0 < τ_star ∧ 0 < ζ ∧ 0 < ν ∧ 0 < ρ ∧ 0 < x₀ ∧ 0 ≤ τ_0max ∧
      IsPiecewiseSmoothOn u₀ 0 τ_0max ∧ (∀ τ, τ_0max < τ → u₀ τ = 0) ∧
      (∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) ∧ 0 < r ∧ 0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < μ_M ∧ 0 ≤ k ∧
      0 ≤ g ∧ Continuous B_tilde ∧ (∀ τ ≥ 0, 0 < B_tilde τ) ∧ (∃ B₀, ∀ τ ≥ 0, |B_tilde τ| ≤ B₀) ∧
      Continuous μ_B ∧ (∀ τ ≥ 0, 0 < μ_B τ)) ∧
    IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T B_tilde μ_B u₀ x u ∧
    (∀ T_star ∈ Icc 0 T, ∀ (x' : ℝ → ℝ) (u' : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x' u' →
        ∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u' t τ = 0) := by
  intro r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max B_tilde μ_B u₀ x u
  have hx_eq : x = fun ξ ↦ (1 + Real.exp (-ξ))⁻¹ := funext fun ξ ↦ by
    dsimp [x, r, a, x₀]; have := (add_pos zero_lt_one (Real.exp_pos (-ξ))).ne'; field_simp; ring
  have hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T B_tilde μ_B u₀ x u :=
    (isCharacteristicSolution_iff ..).mpr ⟨fun _ _ ↦ integrableOn_zero, fun t _ ↦
      (show preyRhs r a s b τ_star (x t) (u t) = Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 by
        rw [preyRhs_apply, preyGrowthRate_apply, juvenilePop_apply, adultPop_apply, hx_eq]
        dsimp [u, r, a]; rw [integral_zero, integral_zero]
        have := (add_pos zero_lt_one (Real.exp_pos (-t))).ne'; field_simp; ring) ▸ hx_eq ▸
        ((((hasDerivAt_neg t).exp).const_add 1).inv (by positivity)
          |>.congr_deriv (by ring)).hasDerivWithinAt,
      fun _ _ t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv (by simp [u]),
      fun _ _ t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv (by simp [u]),
      fun _ _ ↦ by simp [u], by dsimp [x, r, a, x₀]; norm_num, fun _ _ ↦ rfl⟩
  refine ⟨⟨zero_le_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    zero_le_one, IsPiecewiseSmoothOn.const 0 0 1, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_le_one, zero_le_one, continuous_const,
    fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ by norm_num⟩, continuous_const, fun _ _ ↦ zero_lt_one⟩,
    hsol, fun _ hTs _ _ hsol' t ht τ hτ ↦ ((lemma_unique (τ_0max := 1)
    (isCharacteristicSolution_mono_time hsol hTs.2) hsol' hTs.1 zero_le_one zero_le_one
    (fun _ _ ↦ rfl) continuous_const.continuousOn continuous_const.continuousOn
    ⟨1, fun _ _ ↦ by norm_num⟩).2.2 t ht τ hτ).symm⟩

/-- Genuine-carrier counterexample showing strict positivity fails outside the trapezoid
`τ < maxAge τ_0max t` for `u₀ τ = if τ < 1 then (1 - τ)^2 else 0`. -/
theorem thm1_counterexample_outside_trapezoid :
    let u₀ : ℝ → ℝ := fun τ ↦ if τ < 1 then (1 - τ) ^ 2 else 0
    IsPiecewiseSmoothOn u₀ 0 1 ∧ (∀ τ, 1 < τ → u₀ τ = 0) ∧
      (∀ τ ∈ Icc 0 1, 0 ≤ u₀ τ) ∧ (∀ τ ∈ Ico 0 1, 0 < u₀ τ) ∧ (∀ τ, 1 ≤ τ → u₀ τ = 0) ∧
      (∃ T_star ∈ Ioc (0 : ℝ) 1, ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
        IsCharacteristicSolution 1 1 1 1 1 1 1 1 1 1 1 1 T_star (fun _ ↦ 1) (fun _ ↦ 1) u₀ x u ∧
        (∀ t ∈ Icc 0 T_star, ∀ τ ∈ Ico 0 (maxAge 1 t), 0 < u t τ)) ∧
      (∀ {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ} {B_tilde μ_B x : ℝ → ℝ} {u : ℝ → ℝ → ℝ},
        ContinuousOn μ_B (Ici 0) → 0 ≤ T_star →
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u →
        ∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge 1 t ≤ τ → u t τ = 0) := by
  intro u₀
  have hu₀_sm : IsPiecewiseSmoothOn u₀ 0 1 := IsPiecewiseSmoothOn.of_contDiffOn
    (((contDiffOn_const (c := (1 : ℝ)).sub contDiffOn_id).pow 2).congr fun τ hτ ↦
      (lt_or_eq_of_le hτ.2).elim (fun h ↦ ite_eq_left h) fun h ↦ by
        dsimp [u₀]; rw [h, ite_eq_right (lt_irrefl 1)]; norm_num)
  have hu₀_ge : ∀ τ, 1 ≤ τ → u₀ τ = 0 := fun _ h ↦ ite_eq_right h.not_gt
  have hu₀_nn : ∀ τ ∈ Icc 0 1, 0 ≤ u₀ τ := fun _ _ ↦ by dsimp [u₀]; split_ifs <;> positivity
  have hu₀_pos : ∀ τ ∈ Ico 0 1, 0 < u₀ τ :=
    fun _ h ↦ by dsimp [u₀]; rw [ite_eq_left h.2]; exact sq_pos_of_pos (sub_pos.mpr h.2)
  obtain ⟨T_star, hTs_Icc, hTs_pos, x, u, hsol, _, _, _, hu_trap, _, _, _⟩ :=
    thm1_strict_pos_trapezoid zero_le_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one hu₀_sm
      (fun _ h ↦ hu₀_ge _ h.le) hu₀_nn hu₀_pos zero_le_one continuous_const.continuousOn
      (fun _ _ ↦ zero_lt_one) ⟨1, fun _ _ ↦ by norm_num⟩ continuous_const.continuousOn
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      zero_le_one fun _ _ ↦ zero_lt_one
  exact ⟨hu₀_sm, fun _ h ↦ hu₀_ge _ h.le, hu₀_nn, hu₀_pos, hu₀_ge, ⟨T_star,
    ⟨hTs_pos zero_lt_one, hTs_Icc.2⟩, x, u, hsol, hu_trap⟩, fun hμB _ hsol' _ ht _ hτ ↦
    predator_eq_zero_of_ge_maxAge hsol' hμB zero_le_one hu₀_ge ht hτ⟩

/-! ## Section 3.3 Remark: Smoothness Along Characteristics and Jump Propagation -/

private lemma contDiffOn_cohort_aux {a T : ℝ} (haT : a < T) {y q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc a T))
    (hderiv : ∀ t ∈ Icc a T, HasDerivWithinAt y (-q t * y t) (Icc a T) t) :
    ContDiffOn ℝ 1 y (Icc a T) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc haT)).mpr ⟨fun t ht ↦
    (hderiv t ht).differentiableWithinAt, (hq.neg.mul fun t ht ↦
      (hderiv t ht).continuousWithinAt).congr fun t ht ↦
      (hderiv t ht).derivWithin (uniqueDiffOn_Icc haT _ ht)⟩

/-- For `0 < T_star`, `x` is `C¹` on `[0, T_star]`. -/
theorem contDiffOn_prey_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 < T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) :
    ContDiffOn ℝ 1 x (Icc 0 T_star) := by
  have hderiv_cont : ContinuousOn (fun t ↦ preyRhs r a s b τ_star (x t) (u t)) (Icc 0 T_star) :=
    (show (fun t ↦ preyRhs r a s b τ_star (x t) (u t)) = _ from funext fun _ ↦
      preyRhs_apply ..) ▸ (continuousOn_prey_of_isCharacteristicSolution hsol).mul
      (prey_eq_init_mul_exp hsol hT.le hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd).1
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr ⟨fun _ ht ↦
    (hsol.hasDerivWithinAt_prey ht).differentiableWithinAt, hderiv_cont.congr fun _ ht ↦
      (hsol.hasDerivWithinAt_prey ht).derivWithin (uniqueDiffOn_Icc hT _ ht)⟩

/-- For `0 < T_star` and `0 ≤ τ₀`, `u` is `C¹` along `t ↦ u t (t + τ₀)` on `[0, T_star]`. -/
theorem contDiffOn_initialCohort {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ₀ : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 < T_star) (hμB : ContinuousOn μ_B (Ici 0)) (hτ₀ : 0 ≤ τ₀) :
    ContDiffOn ℝ 1 (fun t ↦ u t (t + τ₀)) (Icc 0 T_star) :=
  contDiffOn_cohort_aux hT (continuousOn_deathRate_comp g μ_M ρ ν τ_star
    (continuousOn_prey_of_isCharacteristicSolution hsol) (continuousOn_id.add continuousOn_const)
    (fun _ ht ↦ add_nonneg ht.1 hτ₀) hμB) fun _ ht ↦ hsol.hasDerivWithinAt_initialCohort hτ₀ ht

/-- For `t₀ ∈ (0, T_star]`, `u` is `C¹` along `t ↦ u t (t - t₀)` on `[t₀, T_star]`. -/
theorem contDiffOn_renewalCohort {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star t₀ : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (ht₀ : t₀ ∈ Ioc 0 T_star) :
    ContDiffOn ℝ 1 (fun t ↦ u t (t - t₀)) (Icc t₀ T_star) := by
  rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
  · rw [Icc_self]; exact fun _ (ht : _ = t₀) ↦ ht ▸ contDiffWithinAt_singleton
  exact contDiffOn_cohort_aux hlt (continuousOn_deathRate_comp g μ_M ρ ν τ_star
    ((continuousOn_prey_of_isCharacteristicSolution hsol).mono (Icc_subset_Icc_left ht₀.1.le))
    (continuousOn_id.sub continuousOn_const) (fun _ ht ↦ sub_nonneg.mpr ht.1) hμB)
    fun _ ht ↦ hsol.hasDerivWithinAt_renewalCohort ht₀ ht

private lemma continuous_deathRate_ext_comp (g μ_M ρ ν τ_star T_star : ℝ) {μ_B x : ℝ → ℝ}
    (hT : 0 ≤ T_star) (hx : ContinuousOn x (Icc 0 T_star)) (hμB : ContinuousOn μ_B (Ici 0)) :
    Continuous (fun p : ℝ × ℝ ↦
      deathRate g μ_M ρ ν τ_star μ_B (x (max 0 (min T_star p.1))) (max 0 p.2)) :=
  continuousOn_univ.mp <| continuousOn_deathRate_comp g μ_M ρ ν τ_star
    ((hx.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩).comp continuous_fst).continuousOn
    (continuous_const.max continuous_snd).continuousOn (fun _ _ ↦ le_max_left _ _) hμB

private lemma tendsto_exp_neg_param {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (a b τ₀ : ℝ) :
    Tendsto (fun τ ↦ Real.exp (-∫ s in a..b, Φ (τ, s))) (𝓝 τ₀)
      (𝓝 (Real.exp (-∫ s in a..b, Φ (τ₀, s)))) :=
  (Real.continuous_exp.comp
    (contDiff_zero.mp (contDiff_zero.mpr hΦ).parametric_intervalIntegral).neg).continuousAt

private lemma tendsto_renewal_diag_mortality {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hμB : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t : ℝ} (ht : t ∈ Ioc 0 T_star) : Tendsto (fun τ ↦ Real.exp (-∫ s in (t - τ)..t,
      deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ)))) (𝓝[<] t)
      (𝓝 (Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) s))) := by
  let q_ext : ℝ → ℝ → ℝ := fun s a ↦
    deathRate g μ_M ρ ν τ_star μ_B (x (max 0 (min T_star s))) (max 0 a)
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * q_ext ((t - p.1) + p.1 * p.2) (p.1 * p.2)
  have heq : ∀ τ ∈ Icc 0 t, (∫ y in (0 : ℝ)..1, F (τ, y)) = ∫ s in (t - τ)..t,
      deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ)) := fun τ hτ ↦ by
    rw [show (fun y ↦ F (τ, y)) = fun y ↦ τ * (fun s ↦ q_ext s (s - (t - τ))) ((t - τ) + τ * y)
        from funext fun _ ↦ by dsimp [F]; rw [add_sub_cancel_left],
      intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (fun s ↦ q_ext s (s - (t - τ))) τ (t - τ),
      mul_zero, add_zero, mul_one, sub_add_cancel]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (sub_le_self t hτ.1)] at hs; dsimp [q_ext]
      rw [min_eq_right (hs.2.trans ht.2), max_eq_right ((sub_nonneg.mpr hτ.2).trans hs.1),
        max_eq_right (sub_nonneg.mpr hs.1)]
  have hF : Continuous F := continuous_fst.mul ((continuous_deathRate_ext_comp g μ_M ρ ν τ_star
    T_star (ht.1.le.trans ht.2) (continuousOn_prey_of_isCharacteristicSolution hsol) hμB).comp
      (((continuous_const.sub continuous_fst).add (continuous_fst.mul continuous_snd)).prodMk
        (continuous_fst.mul continuous_snd)))
  simpa [heq t ⟨ht.1.le, le_rfl⟩] using ((tendsto_exp_neg_param hF 0 1 t).mono_left
    nhdsWithin_le_nhds).congr' (eventuallyEq_of_mem (inter_mem_nhdsWithin (Iio t)
      (Ici_mem_nhds ht.1)) fun _ hτ ↦ congrArg (fun z ↦ Real.exp (-z)) (heq _ ⟨hτ.2, hτ.1.le⟩))

private lemma tendsto_init_mortality {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hμB : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t τ_j : ℝ} (ht : t ∈ Icc 0 T_star) (hτj : 0 ≤ τ_j) : Tendsto (fun τ ↦ Real.exp (-∫ s in 0..t,
      deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t)))) (𝓝[Ici t] (t + τ_j))
      (𝓝 (Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ_j)))) := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    deathRate g μ_M ρ ν τ_star μ_B (x (max 0 (min T_star p.2))) (max 0 (p.2 + (p.1 - t)))
  have heq : ∀ τ ≥ t, (∫ s in 0..t, G (τ, s)) = ∫ s in 0..t,
      deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t)) := fun τ hτ ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; dsimp [G]
      rw [min_eq_right (hs.2.trans ht.2), max_eq_right hs.1, max_eq_right (by linarith [hs.1])]
  have hG : Continuous G := (continuous_deathRate_ext_comp g μ_M ρ ν τ_star T_star (ht.1.trans
    ht.2) (continuousOn_prey_of_isCharacteristicSolution hsol) hμB).comp (continuous_snd.prodMk
      (continuous_snd.add (continuous_fst.sub continuous_const)))
  simpa [heq (t + τ_j) (by linarith)] using ((tendsto_exp_neg_param hG 0 t (t + τ_j)).mono_left
    nhdsWithin_le_nhds).congr' (eventuallyEq_of_mem (self_mem_nhdsWithin (s := Ici t))
      fun τ (hτ : t ≤ τ) ↦ congrArg (fun z ↦ Real.exp (-z)) (heq τ hτ))

private lemma tendsto_init_side {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_j L : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {S T : Set ℝ} (hμB : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hτj : 0 ≤ τ_j) (hL : Tendsto u₀ (𝓝[T] τ_j) (𝓝 L)) {t : ℝ} (ht : t ∈ Icc 0 T_star)
    (hS_ge : ∀ τ ∈ S, t ≤ τ) (hST : ∀ τ ∈ S, τ - t ∈ T) : Tendsto (u t) (𝓝[S] (t + τ_j))
      (𝓝 (L * Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ_j)))) := by
  have hsub : Tendsto (fun τ : ℝ ↦ τ - t) (𝓝[S] (t + τ_j)) (𝓝[T] τ_j) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((((continuous_sub_right t).tendsto
      (t + τ_j)).mono_left nhdsWithin_le_nhds).mono_right (by rw [add_sub_cancel_left]))
      (eventually_of_mem self_mem_nhdsWithin hST)
  refine ((hL.comp hsub).mul ((tendsto_init_mortality hμB hsol ht hτj).mono_left
    (nhdsWithin_mono _ hS_ge))).congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_)
  have h := initialCohort_eq_exp hsol hμB (τ₀ := τ - t) (sub_nonneg.mpr (hS_ge τ hτ)) ht
  rw [add_sub_cancel] at h; exact h.symm

/-- Left limit along `τ → t⁻` at the main diagonal `t = τ` (`t ∈ (0, T_star]`). -/
theorem tendsto_mainDiagonal_left {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 < T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) {t : ℝ} (ht : t ∈ Ioc 0 T_star) :
    Tendsto (u t) (𝓝[<] t)
      (𝓝 ((∫ σ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ σ * u₀ σ) *
        Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) s))) := by
  obtain ⟨_, _, h_ren⟩ := isCharacteristicSolution_eq_reconstruct_and_renewal_cont
    hsol hT.le hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd
  have hsub : Tendsto (fun τ : ℝ ↦ t - τ) (𝓝[<] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (sub_self t ▸
      tendsto_const_nhds.sub (tendsto_id.mono_right nhdsWithin_le_nhds))
      (eventually_of_mem self_mem_nhdsWithin fun _ (hτ : _ < t) ↦ sub_pos.mpr hτ)
  refine (((h_ren hT).2.comp hsub).mul (tendsto_renewal_diag_mortality hμB hsol ht)).congr'
    (eventuallyEq_of_mem (inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds ht.1)) fun τ hτ ↦ by
      have h := renewalCohort_eq_exp hsol hμB ⟨sub_pos.mpr hτ.1,
        by linarith [mem_Ioi.mp hτ.2, ht.2]⟩ ⟨by linarith [mem_Ioi.mp hτ.2], ht.2⟩
      rw [show t - (t - τ) = τ by ring] at h; exact h.symm)

/-- Right limit along `τ → t⁺` at `t = τ` when `u₀` has right limit `L₀` at `0⁺`. -/
theorem tendsto_mainDiagonal_right {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star L₀ : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hu₀_right : Tendsto u₀ (𝓝[>] 0) (𝓝 L₀))
    {t : ℝ} (ht : t ∈ Icc 0 T_star) :
    Tendsto (u t) (𝓝[>] t)
      (𝓝 (L₀ * Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) s))) := by
  simpa only [add_zero] using tendsto_init_side (S := Ioi (t + 0)) hμB hsol le_rfl hu₀_right ht
    (fun _ (h : t + 0 < _) ↦ by linarith) fun _ (h : t + 0 < _) ↦ lt_sub_iff_add_lt'.mpr h

/-- Continuity criterion along `t = τ` (`t ∈ (0, T_star]`): if `u₀` is right-continuous at `0`,
`u t` is continuous at `τ = t` iff `u₀ 0 = ∫_[0, ∞) B(x₀, τ) u₀(τ) dτ`. -/
theorem continuousAt_mainDiagonal_iff {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hT : 0 < T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hu₀_right : Tendsto u₀ (𝓝[>] 0) (𝓝 (u₀ 0))) {t : ℝ} (ht : t ∈ Ioc 0 T_star) :
    ContinuousAt (u t) t ↔
      u₀ 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ := by
  have hu_diag : u t t = u₀ 0 * Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) s) :=
    by simpa using initialCohort_eq_exp hsol hμB le_rfl ⟨ht.1.le, ht.2⟩
  have hleft :=
    tendsto_mainDiagonal_left hsol hT hτ_star hτ0 hu₀_smooth hu₀_supp hμB hB_meas hB_bdd ht
  rw [continuousAt_iff_continuous_left'_right']
  exact ⟨fun ⟨hc, _⟩ ↦ mul_right_cancel₀ (Real.exp_pos _).ne' (hu_diag ▸ tendsto_nhds_unique hc
    hleft), fun hc ↦ ⟨(hu_diag ▸ hc ▸ hleft : Tendsto (u t) (𝓝[<] t) (𝓝 (u t t))),
      (hu_diag ▸ tendsto_mainDiagonal_right hsol hμB hu₀_right ⟨ht.1.le, ht.2⟩ :
        Tendsto (u t) (𝓝[>] t) (𝓝 (u t t)))⟩⟩

/-- Jump propagation along `τ = t + τ_j`: if `u₀` has distinct left/right limits `L_minus ≠ L_plus`
at `τ_j > 0`, then `u t` has distinct left/right limits at `t + τ_j` and is discontinuous there for
all `t ∈ [0, T_star]`. -/
theorem jump_along_initCharacteristic
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_j L_minus L_plus : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hτj : 0 < τ_j)
    (hL_minus : Tendsto u₀ (𝓝[<] τ_j) (𝓝 L_minus)) (hL_plus : Tendsto u₀ (𝓝[>] τ_j) (𝓝 L_plus))
    (hne : L_minus ≠ L_plus) {t : ℝ} (ht : t ∈ Icc 0 T_star) :
    let S := Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ_j))
    Tendsto (u t) (𝓝[<] (t + τ_j)) (𝓝 (L_minus * S)) ∧
      Tendsto (u t) (𝓝[>] (t + τ_j)) (𝓝 (L_plus * S)) ∧ ¬ ContinuousAt (u t) (t + τ_j) := by
  have htend_left := nhdsWithin_inter_of_mem (nhdsWithin_le_nhds
    (Ioi_mem_nhds (lt_add_of_pos_right t hτj))) ▸ tendsto_init_side (S := Ioi t ∩ Iio (t + τ_j))
    hμB hsol hτj.le hL_minus ht (fun _ h ↦ h.1.le) fun _ h ↦ sub_lt_iff_lt_add'.mpr h.2
  have htend_right := tendsto_init_side (S := Ioi (t + τ_j)) hμB hsol hτj.le hL_plus ht
    (fun _ (h : t + τ_j < _) ↦ by linarith) fun _ (h : t + τ_j < _) ↦ lt_sub_iff_add_lt'.mpr h
  refine ⟨htend_left, htend_right, fun hc ↦ hne <| mul_right_cancel₀ (Real.exp_pos _).ne' <|
    (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) htend_left).symm.trans
      (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) htend_right)⟩

/-! ## Table 2 Joint Intended-Domain Witness -/

/-- Joint intended-domain witness for Table 2: proves local existence on `(0, T_star]`,
uniqueness, prey positivity, trapezoidal predator strict positivity, compact age support,
discontinuity propagation along `t = τ` and `t = τ - 1`, and non-vacuous `O(h)` Forward-Euler
error bound and dyadic convergence in `PreyPredatorSpace`. -/
theorem table2_intendedDomain_witness :
    let r : ℝ := 0.4; let a : ℝ := 0.01; let s : ℝ := 0.2; let b : ℝ := 0.8
    let k : ℝ := 0.3; let g : ℝ := 0.2; let ζ : ℝ := 10; let μ_M : ℝ := 1
    let ρ : ℝ := 5; let ν : ℝ := 100; let τ_star : ℝ := 1; let x₀ : ℝ := 0.5
    let T : ℝ := 1; let τ_0max : ℝ := 30; let u₀ : ℝ → ℝ := twoStageInitAge 0.1 0.05 1 30
    let B_tilde : ℝ → ℝ := cutoffBaseBirth 0.05 0.1 1; let μ_B : ℝ → ℝ := expBaseDeath 0.4 0.1 30
    ∃ T_star ∈ Ioc 0 T, ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
      (∀ x₂ u₂,
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂ →
          (∀ t ∈ Icc 0 T_star, x t = x₂ t) ∧
            (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u t τ = u₂ t τ)) ∧
      (∀ t ∈ Icc 0 T_star, 0 < x t) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ ∈ Ico 0 (maxAge τ_0max t), 0 < u t τ) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, maxAge τ_0max t < τ → u t τ = 0) ∧
      (∀ t ∈ Ioc 0 T_star, ¬ ContinuousAt (u t) t) ∧
      (∀ t ∈ Icc 0 T_star, ¬ ContinuousAt (u t) (t + 1)) ∧
      ((∃ h_max A : ℝ, 0 < h_max ∧ 0 ≤ A ∧
          (∃ (h : ℝ) (N₁ N₂ n : ℕ), 0 < h ∧ h ≤ h_max ∧ 0 < N₂ ∧ N₁ ≤ N₂ ∧
            (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T_star ∧
            0 < n ∧ (n : ℝ) * h ≤ T_star) ∧
          ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
            (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
            ∀ n : ℕ, (n : ℝ) * h ≤ T_star →
              ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
                exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ A * h) ∧
        (∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₂ →
          (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_star →
          ∀ ⦃n : ℕ⦄, (n : ℝ) * h ≤ T_star →
            Tendsto (fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_star)
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
              (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
                (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
                  (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))))
              atTop
              (𝓝 (exactStateLp (maxAge τ_0max T_star)
                (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))))) := by
  intro r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max u₀ B_tilde μ_B
  have hu₀_sm : IsPiecewiseSmoothOn u₀ 0 τ_0max :=
    isPiecewiseSmoothOn_twoStageInitAge 0.1 0.05 zero_le_one (by norm_num) le_rfl
  have hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0 := fun _ hτ ↦ by dsimp [u₀]; rw [twoStageInitAge_apply,
    ite_eq_right fun m ↦ m.2.not_ge (by linarith), ite_eq_right fun m ↦ m.2.not_gt hτ]
  have hu₀_pos : ∀ τ ∈ Ico 0 τ_0max, 0 < u₀ τ := fun τ hτ ↦ by
    dsimp [u₀]; rw [twoStageInitAge_apply]; split_ifs with h1 h2 <;> norm_num
    exact (lt_or_ge τ 1).elim (fun h ↦ h1 ⟨hτ.1, h⟩) (fun h ↦ h2 ⟨h, hτ.2.le⟩)
  have hμB : ContinuousOn μ_B (Ici 0) := ((funext fun τ ↦ expBaseDeath_apply .. :
    μ_B = fun τ ↦ 0.4 * Real.exp (0.1 * (τ - 30))) ▸ by fun_prop : Continuous μ_B).continuousOn
  have hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)) :=
    (funext fun τ ↦ cutoffBaseBirth_apply .. : B_tilde = fun τ ↦ if τ < 1 then 0 else
      0.05 * (Real.exp (-0.1 * (τ - 1)) + 1)) ▸
      (Measurable.ite measurableSet_Iio measurable_const (by fun_prop)).aestronglyMeasurable
  have hB_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ B_tilde τ :=
    fun _ _ ↦ by dsimp [B_tilde]; rw [cutoffBaseBirth_apply]; split_ifs <;> positivity
  have hB_le : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ 0.1 := fun τ _ ↦ by
    dsimp [B_tilde]; rw [cutoffBaseBirth_apply]; split_ifs with h; · norm_num
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [not_lt.mp h] : -0.1 * (τ - 1) ≤ 0)]
  have hBb : ∃ B₀ : ℝ, ∀ τ ≥ 0, |B_tilde τ| ≤ B₀ := ⟨0.1, hB_le⟩
  obtain ⟨x, u, hTs_Icc, hTs_pos, hsol, _, _, _, _⟩ := lemma_existence r a s b k g ζ μ_M ρ ν
    τ_star x₀ T (|x₀| + (∫ τ in Ici 0, |u₀ τ|) + 1) τ_0max B_tilde μ_B u₀ zero_le_one zero_le_one
    (by norm_num) hu₀_sm hu₀_supp hμB hB_meas hBb (by linarith)
  obtain ⟨k_q, hk_q⟩ := exists_nat_one_div_lt (hTs_pos zero_lt_one)
  let q : ℕ := k_q + 1
  let T_star : ℝ := 1 / (q : ℝ)
  have hq_pos : 0 < q := Nat.succ_pos k_q
  have hTstar_pos : 0 < T_star := by dsimp [T_star]; positivity
  have hTstar_le_exit : T_star ≤ cylinderExitTime T (|x₀| + (∫ τ in Ici 0, |u₀ τ|) + 1) x u := by
    dsimp [T_star, q]; rw [Nat.cast_add, Nat.cast_one]; exact hk_q.le
  have hsol' : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u :=
    isCharacteristicSolution_mono_time hsol hTstar_le_exit
  have hx_pos := lemma_x_pos hsol' hTstar_pos.le zero_le_one (by norm_num) hu₀_sm hu₀_supp hμB
    hB_meas hBb (by norm_num)
  have hu_trap := lemma_u_pos_trapezoid hsol' hTstar_pos.le zero_le_one (by norm_num) hu₀_sm
    hu₀_supp hμB hB_meas hBb hu₀_pos hx_pos (by norm_num) (by norm_num) hB_nn
    (Or.inl (by norm_num))
  have hu0_0 : u₀ 0 = 0.1 := by dsimp [u₀]; rw [twoStageInitAge_apply]; norm_num
  have hu₀_right0 : Tendsto u₀ (𝓝[>] 0) (𝓝 (u₀ 0)) := hu0_0.symm ▸ tendsto_const_nhds.congr'
    (eventuallyEq_of_mem (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)) fun _ h ↦ by
      dsimp [u₀]; rw [twoStageInitAge_apply, ite_eq_left ⟨h.1.le, h.2⟩])
  have h_incompat : u₀ 0 ≠ ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ := by
    have hf_int := integrableOn_birthRate_mul_local ν τ_star (k := k) (ζ := ζ) (x := x₀)
      (by norm_num) (by norm_num) (by norm_num) hB_meas hB_le <| (hsol'.integrableOn
        ⟨le_rfl, hTstar_pos.le⟩).congr_fun (fun _ hτ ↦ hsol'.predator_init hτ) measurableSet_Ici
    have hf_low : ∀ τ ∈ Icc (1 : ℝ) 30,
        (3 / 800 : ℝ) ≤ birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ := fun τ hτ ↦ by
      have hu_val : u₀ τ = 1 / 20 := by dsimp [u₀]; rw [twoStageInitAge_apply,
        ite_eq_right fun m ↦ m.2.not_ge hτ.1, ite_eq_left hτ]; norm_num
      have hφ : (1 / 2 : ℝ) ≤ smoothAdultIndicator ν τ_star τ := by
        rw [smoothAdultIndicator_apply, le_div_iff₀ (by positivity)]
        linarith [Real.exp_le_one_iff.mpr (by dsimp [ν, τ_star]; nlinarith [hτ.1] :
          -ν * (τ - τ_star) ≤ 0)]
      rw [birthRate_apply, hu_val]; dsimp [k, x₀]; nlinarith [hB_nn τ (zero_le_one.trans hτ.1),
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num [ζ] : -ζ * 0.5 ≤ 0))]
    have hmono := (setIntegral_mono_on (integrableOn_const (C := (3 / 800 : ℝ))
      (hs := measure_Icc_lt_top.ne)) (hf_int.mono_set fun _ h ↦ zero_le_one.trans h.1)
      measurableSet_Icc hf_low).trans (setIntegral_mono_set hf_int ((ae_restrict_mem
        measurableSet_Ici).mono fun τ hτ ↦ mul_nonneg (birthRate_nonneg ν τ_star (by norm_num)
        (by norm_num) (by norm_num) (hB_nn τ hτ)) <| by
          dsimp [u₀]; rw [twoStageInitAge_apply]; split_ifs <;> norm_num)
      (Eventually.of_forall fun _ h ↦ zero_le_one.trans h.1))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hmono
    intro h; rw [hu0_0] at h; norm_num at h hmono; linarith
  have hu₀_L1 : Tendsto u₀ (𝓝[<] 1) (𝓝 0.1) := tendsto_const_nhds.congr' (eventuallyEq_of_mem
    (inter_mem_nhdsWithin (Iio 1) (Ioi_mem_nhds zero_lt_one)) fun _ h ↦ by
      dsimp [u₀]; rw [twoStageInitAge_apply, ite_eq_left ⟨h.2.le, h.1⟩])
  have hu₀_R1 : Tendsto u₀ (𝓝[>] 1) (𝓝 0.05) := tendsto_const_nhds.congr' (eventuallyEq_of_mem
    (inter_mem_nhdsWithin (Ioi 1) (Iio_mem_nhds (by norm_num : (1 : ℝ) < 30))) fun _ h ↦ by
      dsimp [u₀]; rw [twoStageInitAge_apply, ite_eq_right fun m ↦ m.2.not_ge h.1.le,
        ite_eq_left ⟨h.1.le, h.2.le⟩])
  have hB_sm : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_star) :=
    isPiecewiseSmoothOn_cutoffBaseBirth 0.05 0.1 zero_le_one
      (by rw [maxAge_apply]; dsimp [τ_0max]; linarith)
  have hμB_sm : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_star) :=
    isPiecewiseSmoothOn_expBaseDeath 0.4 0.1 30 (maxAge τ_0max T_star)
  obtain ⟨h_max, A, hhmax_pos, hA_nn, hrate⟩ := eulerTrajectory_convergence_rate hTstar_pos
    zero_le_one (by norm_num) hu₀_sm hu₀_supp hB_sm hμB hμB_sm hsol'
  obtain ⟨k_m, hk_m⟩ := exists_nat_one_div_lt hhmax_pos
  let m : ℕ := k_m + 1
  let h_w : ℝ := 1 / (((m * q : ℕ) : ℝ))
  let N₁_w : ℕ := m * q
  let N₂_w : ℕ := m * (30 * q + 1)
  have hm_pos : 0 < m := Nat.succ_pos k_m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have h_w_pos : 0 < h_w := by dsimp [h_w]; positivity
  have h_w_le : h_w ≤ h_max := by
    have h1 : h_w ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr hm_pos)
      (Nat.cast_le.mpr (Nat.mul_comm q m ▸ Nat.le_mul_of_pos_left m hq_pos))
    refine h1.trans ?_; dsimp [m]; rw [Nat.cast_add, Nat.cast_one]; exact hk_m.le
  have hN₂_pos : 0 < N₂_w := Nat.mul_pos hm_pos (Nat.succ_pos _)
  have hN12 : N₁_w ≤ N₂_w := Nat.mul_le_mul_left m (by omega)
  have hN1τ : (N₁_w : ℝ) * h_w = τ_star := by
    dsimp [N₁_w, h_w, τ_star]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.mul_pos hm_pos hq_pos).ne')
  have hN2τ : (N₂_w : ℝ) * h_w = maxAge τ_0max T_star := by
    dsimp [N₂_w, h_w, τ_0max, T_star]; rw [maxAge_apply]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [mul_one_div, mul_div_mul_left _ _ hm_ne, add_div, mul_div_cancel_right₀ _ hq_ne]
  have h1_le : ((1 : ℕ) : ℝ) * h_w ≤ T_star := by
    dsimp [h_w, T_star]; rw [Nat.cast_one, one_mul]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hq_pos)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left q hm_pos))
  exact ⟨T_star, ⟨hTstar_pos, hTstar_le_exit.trans hTs_Icc.2⟩, x, u, hsol', fun _ _ hsol₂ ↦
    (characteristicSolution_unique hsol' hsol₂ hTstar_pos.le zero_le_one (by norm_num) hu₀_supp hμB
      hB_meas hBb).2, hx_pos, hu_trap, fun _ ht _ hτ ↦ predator_eq_zero_of_gt_maxAge hsol' hμB
    (by norm_num) hu₀_supp ht hτ, fun _ ht hc ↦ h_incompat ((continuousAt_mainDiagonal_iff hsol'
    hTstar_pos zero_le_one (by norm_num) hu₀_sm hu₀_supp hμB hB_meas hBb hu₀_right0
    ht).mp hc), fun _ ht ↦ (jump_along_initCharacteristic hsol' hμB zero_lt_one hu₀_L1 hu₀_R1
    (by norm_num) ht).2.2, ⟨⟨h_max, A, hhmax_pos, hA_nn,
      ⟨h_w, N₁_w, N₂_w, 1, h_w_pos, h_w_le, hN₂_pos, hN12, hN1τ, hN2τ, Nat.zero_lt_one, h1_le⟩,
      hrate⟩,
    fun {h N₁ N₂} hh hN₂ hN1τ hN2τ {n} hn ↦ (tendsto_dyadic_eulerTrajectory hTstar_pos
      zero_le_one (by norm_num) hu₀_sm hu₀_supp hB_sm hμB hμB_sm hsol' hh hN₂ hN1τ hN2τ
      hn).1⟩⟩

/-! ## Section 5 Non-Degenerate Positive DDE Discrepancy Witness -/

/-- Non-degenerate positive-prey, positive-birth characteristic solution witness on `[0, 0.1]`
with `τ_star = 0.1` demonstrating `compiledDdeMaturationFlux ... 0 < u 0 τ_star = u₀ τ_star` under
all standing and Theorem 1 hypotheses. -/
theorem exists_characteristicSolution_compiledDdeMaturationFlux_ne :
    let r : ℝ := 0.1; let a : ℝ := 1; let s : ℝ := 0.1; let b : ℝ := 1
    let k : ℝ := 0.1; let g : ℝ := 0.1; let ζ : ℝ := 1; let μ_M : ℝ := 1
    let ρ : ℝ := 1; let ν : ℝ := 1; let τ_star : ℝ := 0.1; let x₀ : ℝ := 0.5
    let T : ℝ := 0.1; let τ_0max : ℝ := 1
    let B_tilde : ℝ → ℝ := fun _ ↦ 0.1; let μ_B : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    (0 < r ∧ 0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < k ∧ 0 < g ∧ 0 < ζ ∧ 0 < μ_M ∧
      0 < ρ ∧ 0 < ν ∧ 0 < τ_star ∧ 0 < x₀ ∧ 0 < T ∧ τ_star ≤ T ∧ 0 < τ_0max ∧
      IsPiecewiseSmoothOn u₀ 0 τ_0max ∧ (∀ τ, τ_0max < τ → u₀ τ = 0) ∧
      (∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) ∧ 0 < u₀ τ_star ∧
      Continuous B_tilde ∧ (∀ τ : ℝ, 0 ≤ τ → 0 < B_tilde τ) ∧
      (∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) ∧
      Continuous μ_B ∧ (∀ τ : ℝ, 0 ≤ τ → 0 < μ_B τ)) ∧
    ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T B_tilde μ_B u₀ x u ∧
      (∀ t ∈ Icc 0 T, 0 < x t) ∧ (∀ t ∈ Icc 0 T, ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u t τ) ∧
      u 0 τ_star = u₀ τ_star ∧
      compiledDdeMaturationFlux k g ζ μ_M ρ τ_star 0 (juvenileBaseMortality μ_B τ_star)
        u₀ x (fun t ↦ adultPop τ_star (u t)) 0 < u 0 τ_star := by
  intro r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max B_tilde μ_B u₀
  have hu₀_sm : IsPiecewiseSmoothOn u₀ 0 τ_0max := IsPiecewiseSmoothOn.of_contDiffOn
    ((contDiffOn_const (c := (1 : ℝ))).congr fun τ hτ ↦ by
      dsimp [u₀]; rw [indicator_of_mem (by dsimp [τ_0max] at hτ; exact hτ)])
  have hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0 := fun τ hτ ↦ by
    dsimp [u₀, τ_0max] at hτ ⊢
    exact indicator_of_notMem (fun (h : τ ∈ Icc 0 1) ↦ not_lt_of_ge h.2 hτ) _
  have hu₀_nn : ∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ := fun τ hτ ↦ by
    dsimp [u₀, τ_0max] at hτ ⊢; rw [indicator_of_mem hτ]; norm_num
  have hu₀_le1 : ∀ τ : ℝ, u₀ τ ≤ 1 := fun τ ↦ by
    dsimp [u₀]; rw [indicator_apply]; split_ifs <;> norm_num
  have hu₀_τstar : 0 < u₀ τ_star := by
    dsimp [u₀, τ_star]; rw [indicator_of_mem (by constructor <;> norm_num)]; norm_num
  have hB_cont : Continuous B_tilde := continuous_const
  have hμB_cont : Continuous μ_B := continuous_const
  have hBb : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀ := ⟨0.1, fun _ _ ↦ by norm_num⟩
  have h_u0_int : ∫ τ in Ici 0, |u₀ τ| = 1 := by
    have heq : EqOn (fun τ ↦ |u₀ τ|) (fun τ ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) τ)
        (Ici 0) := fun τ _ ↦ by dsimp [u₀]; rw [indicator_apply]; split_ifs <;> norm_num
    rw [setIntegral_congr_fun measurableSet_Ici heq, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr Icc_subset_Ici_self, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  have hR_init : |x₀| + (∫ τ in Ici 0, |u₀ τ|) < 10 := by
    rw [h_u0_int]; dsimp [x₀]; norm_num
  obtain ⟨x, u, hTs_Icc, _, hsol, hR_le, _, h_exit, _⟩ := lemma_existence_of_continuousOn
    r a s b k g ζ μ_M ρ ν τ_star x₀ T 10 τ_0max B_tilde μ_B u₀ (by norm_num) (by norm_num)
    zero_le_one hu₀_sm hu₀_supp hμB_cont.continuousOn hB_cont.continuousOn hBb hR_init
  set T_star := cylinderExitTime T 10 x u
  have hx_pos := lemma_x_pos hsol hTs_Icc.1 (by norm_num) zero_le_one hu₀_sm hu₀_supp
    hμB_cont.continuousOn hB_cont.measurable.aestronglyMeasurable hBb (by norm_num)
  have hu_nn := lemma_u_nonneg hsol hTs_Icc.1 zero_le_one hu₀_supp hμB_cont.continuousOn
    hB_cont.measurable.aestronglyMeasurable hBb (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num) hu₀_nn fun t ht ↦ (hx_pos t ht).le
  have hTs_eq : T_star = T := by
    refine le_antisymm hTs_Icc.2 (not_lt.mp fun h_lt ↦ ?_)
    have h_eq10 : |x T_star| + (∫ τ in Ici 0, |u T_star τ|) = 10 := h_exit h_lt
    have hu_abs_int : ∀ σ ∈ Icc 0 T_star, IntegrableOn (fun τ ↦ |u σ τ|) (Ici 0) volume :=
      fun σ hσ ↦ (hsol.integrableOn hσ).norm
    have hu_int_le : ∀ σ ∈ Icc 0 T_star, (∫ τ in Ici 0, |u σ τ|) ≤ 10 := fun σ hσ ↦ by
      linarith [abs_nonneg (x σ), hR_le σ hσ]
    have hj_le : ∀ σ ∈ Icc 0 T_star, juvenilePop τ_star (u σ) ≤ 10 := fun σ hσ ↦ by
      rw [juvenilePop_apply]
      have hcongr : ∫ τ in Ico 0 τ_star, u σ τ = ∫ τ in Ico 0 τ_star, |u σ τ| :=
        setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦ (abs_of_nonneg (hu_nn σ hσ τ hτ.1)).symm
      rw [hcongr]
      exact (setIntegral_mono_set (hu_abs_int σ hσ) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall Ico_subset_Ici_self)).trans (hu_int_le σ hσ)
    have ha_nn : ∀ σ ∈ Icc 0 T_star, 0 ≤ adultPop τ_star (u σ) := fun σ hσ ↦ by
      rw [adultPop_apply]
      exact setIntegral_nonneg measurableSet_Ici fun τ hτ ↦ hu_nn σ hσ τ ((by norm_num :
        (0 : ℝ) ≤ τ_star).trans hτ)
    have hgrowth : ∀ σ ∈ Icc 0 T_star,
        preyGrowthRate r a s b τ_star (x σ) (u σ) ≤ 1.1 := fun σ hσ ↦ by
      rw [preyGrowthRate_apply]; dsimp [r, a, s, b]
      calc 0.1 - 1 * x σ + 0.1 * juvenilePop τ_star (u σ) - 1 * adultPop τ_star (u σ)
          ≤ 0.1 - 1 * 0 + 0.1 * 10 - 1 * 0 := by
            gcongr; exacts [(hx_pos σ hσ).le, hj_le σ hσ, ha_nn σ hσ]
        _ = 1.1 := by norm_num
    obtain ⟨hf_cont, hx_rep⟩ := prey_eq_init_mul_exp hsol hTs_Icc.1 (by norm_num) zero_le_one
      hu₀_sm hu₀_supp hμB_cont.continuousOn hB_cont.measurable.aestronglyMeasurable hBb
    have hx_le1 : ∀ t ∈ Icc 0 T_star, x t ≤ 1 := fun t ht ↦ by
      have hint_le : ∫ σ in (0 : ℝ)..t, preyGrowthRate r a s b τ_star (x σ) (u σ) ≤
          ∫ _ in (0 : ℝ)..t, (1.1 : ℝ) :=
        intervalIntegral.integral_mono_on ht.1
          ((hf_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun σ hσ ↦ hgrowth σ ⟨hσ.1, hσ.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      have h_lt' : T_star < 0.1 := h_lt
      have h_arg : ∫ σ in (0 : ℝ)..t, preyGrowthRate r a s b τ_star (x σ) (u σ) ≤ 0.11 :=
        hint_le.trans (by nlinarith [ht.1, ht.2, h_lt', show (0.1 : ℝ) * 1.1 = 0.11 by norm_num])
      have hexp_pos : 0 < Real.exp (0.11 : ℝ) := Real.exp_pos _
      have h_mul_le : 0.89 * Real.exp (0.11 : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (-0.11)] : (0.89 : ℝ) ≤ Real.exp (-0.11))
          hexp_pos.le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      have hx_le_half : x t ≤ 0.5 * Real.exp (0.11 : ℝ) := by
        rw [hx_rep t ht]; dsimp [x₀]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_arg) (by norm_num)
      linarith
    have hu0_le2 : ∀ t ∈ Icc 0 T_star, u t 0 ≤ 2 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hsol.predator_init le_rfl]; exact (hu₀_le1 0).trans (by norm_num)
      · rw [hsol.renewal_boundary ⟨ht_pos, ht.2⟩]
        have hbr_int := integrableOn_birthRate_mul_local (k := k) (ζ := ζ) ν τ_star (B₀ := 0.1)
          (hx_pos t ht).le (by dsimp [k]; norm_num) (by dsimp [ζ]; norm_num)
          hB_cont.measurable.aestronglyMeasurable (fun _ _ ↦ by dsimp [B_tilde]; norm_num)
          (hsol.integrableOn ht)
        have hbr_mono : ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ ≤
            ∫ τ in Ici 0, (0.2 : ℝ) * |u t τ| := by
          refine setIntegral_mono_on hbr_int ((hu_abs_int t ht).const_mul 0.2) measurableSet_Ici
            fun τ hτ ↦ ?_
          have hbr_le : birthRate k ζ ν τ_star B_tilde (x t) τ ≤ 0.2 := by
            rw [birthRate_apply]; dsimp [k, ζ, B_tilde]
            have hx_mul : x t * smoothAdultIndicator ν τ_star τ ≤ 1 :=
              (mul_le_of_le_one_right (hx_pos t ht).le
                (smoothAdultIndicator_le_one ν τ_star τ)).trans (hx_le1 t ht)
            have hexp_le : 1 - Real.exp (-1 * x t) ≤ 1 := by linarith [Real.exp_pos (-1 * x t)]
            calc 0.1 * x t * smoothAdultIndicator ν τ_star τ + 0.1 * (1 - Real.exp (-1 * x t))
                ≤ 0.1 * 1 + 0.1 * 1 := by rw [mul_assoc]; gcongr
              _ = 0.2 := by norm_num
          rw [abs_of_nonneg (hu_nn t ht τ hτ)]
          exact mul_le_mul_of_nonneg_right hbr_le (hu_nn t ht τ hτ)
        rw [integral_const_mul] at hbr_mono
        exact hbr_mono.trans ((mul_le_mul_of_nonneg_left (hu_int_le t ht)
          (by norm_num)).trans_eq (by norm_num))
    have hdeath_exp_le1 : ∀ {a_l b_r : ℝ} {φ : ℝ → ℝ}, a_l ≤ b_r →
        (∀ s ∈ Icc a_l b_r, 0 ≤ φ s) → (∀ s ∈ Icc a_l b_r, s ∈ Icc 0 T_star) →
        Real.exp (-∫ s in a_l..b_r, deathRate g μ_M ρ ν τ_star μ_B (x s) (φ s)) ≤ 1 :=
      fun {a_l b_r φ} hab hφ hsT ↦ Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
        intervalIntegral.integral_nonneg hab fun s hs ↦ deathRate_nonneg ρ ν τ_star (by norm_num)
          (by norm_num) (hx_pos s (hsT s hs)).le (by dsimp [μ_B]; norm_num)
    have hu_pt_le2 : ∀ τ ∈ Ici (0 : ℝ),
        |u T_star τ| ≤ (Icc 0 (1 + T_star)).indicator (fun _ ↦ (2 : ℝ)) τ := fun τ hτ ↦ by
      by_cases hτ_max : τ ≤ 1 + T_star
      · rw [indicator_of_mem (⟨hτ, hτ_max⟩ : τ ∈ Icc 0 (1 + T_star)),
          abs_of_nonneg (hu_nn T_star ⟨hTs_Icc.1, le_rfl⟩ τ hτ)]
        rcases lt_or_ge τ T_star with hlt | hge
        · have htτ : T_star - τ ∈ Ioc 0 T_star := ⟨sub_pos.mpr hlt, sub_le_self T_star hτ⟩
          rw [← show T_star - (T_star - τ) = τ by ring,
            renewalCohort_eq_exp hsol hμB_cont.continuousOn htτ ⟨sub_le_self T_star hτ, le_rfl⟩]
          have hexp1 := hdeath_exp_le1 (φ := fun s ↦ s - (T_star - τ))
            (sub_le_self T_star hτ) (fun s hs ↦ sub_nonneg.mpr hs.1)
            fun s hs ↦ ⟨htτ.1.le.trans hs.1, hs.2⟩
          exact (mul_le_mul (hu0_le2 _ ⟨htτ.1.le, htτ.2⟩) hexp1 (Real.exp_pos _).le
            (by norm_num)).trans_eq (mul_one 2)
        · rw [← add_sub_cancel T_star τ, initialCohort_eq_exp hsol hμB_cont.continuousOn
            (sub_nonneg.mpr hge) ⟨hTs_Icc.1, le_rfl⟩]
          have hexp1 := hdeath_exp_le1 (φ := fun s ↦ s + (τ - T_star))
            hTs_Icc.1 (fun s hs ↦ add_nonneg hs.1 (sub_nonneg.mpr hge)) fun s hs ↦ hs
          have hu0_bound : u₀ (τ - T_star) ≤ 2 := (hu₀_le1 _).trans (by norm_num)
          exact (mul_le_mul hu0_bound hexp1 (Real.exp_pos _).le (by norm_num)).trans_eq
            (mul_one 2)
      · rw [indicator_of_notMem (fun h ↦ hτ_max h.2 : τ ∉ Icc 0 (1 + T_star)),
          predator_eq_zero_of_gt_maxAge hsol hμB_cont.continuousOn zero_le_one hu₀_supp
            ⟨hTs_Icc.1, le_rfl⟩ (by rw [maxAge_apply]; exact lt_of_not_ge hτ_max), abs_zero]
    have h_ind_int :
        IntegrableOn ((Icc 0 (1 + T_star)).indicator (fun _ ↦ (2 : ℝ))) (Ici 0) volume := by
      rw [integrableOn_indicator_iff
        (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 + T_star))).nullMeasurableSet]
      exact (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono_set
        inter_subset_left
    have hu_Tstar_int : (∫ τ in Ici 0, |u T_star τ|) ≤ (1 + T_star) * 2 :=
      (setIntegral_mono_on (hu_abs_int T_star ⟨hTs_Icc.1, le_rfl⟩) h_ind_int measurableSet_Ici
        hu_pt_le2).trans_eq <| by
        rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Ici_self : Icc (0 : ℝ) (1 + T_star) ⊆ Ici 0),
          setIntegral_const, Real.volume_real_Icc_of_le (by linarith [hTs_Icc.1]), sub_zero,
          smul_eq_mul]
    have hx_abs_le1 : |x T_star| ≤ 1 := by
      rw [abs_of_pos (hx_pos T_star ⟨hTs_Icc.1, le_rfl⟩)]
      exact hx_le1 T_star ⟨hTs_Icc.1, le_rfl⟩
    dsimp [T] at h_lt
    linarith
  rw [hTs_eq] at hsol hx_pos hu_nn
  obtain ⟨hinit, hlt⟩ := compiledDdeMaturationFlux_zero_lt_init (b₂ := 0)
    (M_B := juvenileBaseMortality μ_B τ_star) (fun t ↦ adultPop τ_star (u t))
    hsol (by norm_num) (by norm_num) (by norm_num)
    (by rw [juvenileBaseMortality_apply, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]; norm_num)
    (hx_pos 0 ⟨le_rfl, by norm_num⟩).le
    (hx_pos τ_star ⟨by dsimp [τ_star]; norm_num, le_rfl⟩).le hu₀_τstar
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    le_rfl, by norm_num, hu₀_sm, hu₀_supp, hu₀_nn, hu₀_τstar, hB_cont, fun _ _ ↦ by norm_num,
    hBb, hμB_cont, fun _ _ ↦ by norm_num⟩, x, u, hsol, hx_pos, hu_nn, hinit, hlt⟩

end Papers.arxiv_2502_19748
