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

public import Papers.arxiv_2502_19748.PiecewiseQuadrature
public import Papers.arxiv_2502_19748.CharacteristicExistence
public import Papers.arxiv_2502_19748.CharacteristicUniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Solution Time-Lipschitz and Spatial Piecewise-Lipschitz Regularity

Uniform solution bounds, time-Lipschitz regularity of `(x, u t 0, u t, preyRhs)`, and uniform
spatial piecewise-Lipschitz regularity of `u t` and `birthRate ... (x t) · * u t ·` for any
`IsCharacteristicSolution` of Luis Suarez, Maria K. Cameron, William F. Fagan, and Doron Levy,
*A predator-prey model with age-structured role reversal* (`arXiv:2502.19748v2`), Appendix A.5,
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Topology

/-! ## Death and Birth Kernel Bounds and Exponential Stability Estimates -/

/-- Mean-value Lipschitz bound `|exp a - exp b| ≤ exp C * |a - b|` for `a, b ≤ C`. -/
theorem abs_exp_sub_le {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  simpa [Real.norm_eq_abs] using (convex_Iic C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt) (fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]; exact Real.exp_le_exp.mpr hs) hb ha

private lemma abs_setIntegral_sub_le_Ici {f₁ f₂ : ℝ → ℝ} {S : Set ℝ}
    (hf₁ : IntegrableOn f₁ (Ici 0) volume) (hf₂ : IntegrableOn f₂ (Ici 0) volume)
    (hS : S ⊆ Ici 0) : |(∫ τ in S, f₁ τ) - ∫ τ in S, f₂ τ| ≤ ∫ τ in Ici 0, |f₁ τ - f₂ τ| := by
  rw [← integral_sub (hf₁.mono_set hS) (hf₂.mono_set hS)]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    (hf₁.sub hf₂).norm (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hS))

/-- Uniform continuity, boundedness, and Lipschitz package on `[0, T_max]` for the base mortality
`μ_B` and juvenile indicator `smoothJuvenileIndicator ν τ_star`. -/
@[nolint defsWithUnderscore]
def DeathKernelBound (ν τ_star T_max M_μB L_φ L_μB : ℝ) (μ_B : ℝ → ℝ) : Prop :=
  0 ≤ M_μB ∧ 0 ≤ L_φ ∧ 0 ≤ L_μB ∧ ContinuousOn μ_B (Ici 0) ∧
  (∀ σ ∈ Icc 0 T_max, |μ_B σ| ≤ M_μB) ∧
  (∀ s₁ ∈ Icc 0 T_max, ∀ s₂ ∈ Icc 0 T_max, |μ_B s₁ - μ_B s₂| ≤ L_μB * |s₁ - s₂|) ∧
  (∀ s₁ ∈ Icc 0 T_max, ∀ s₂ ∈ Icc 0 T_max,
    |smoothJuvenileIndicator ν τ_star s₁ - smoothJuvenileIndicator ν τ_star s₂| ≤ L_φ * |s₁ - s₂|)

/-- Unapplied definition of `DeathKernelBound`. -/
theorem deathKernelBound_def (ν τ_star T_max M_μB L_φ L_μB : ℝ) :
    DeathKernelBound ν τ_star T_max M_μB L_φ L_μB = fun μ_B ↦
      0 ≤ M_μB ∧ 0 ≤ L_φ ∧ 0 ≤ L_μB ∧ ContinuousOn μ_B (Ici 0) ∧
      (∀ σ ∈ Icc 0 T_max, |μ_B σ| ≤ M_μB) ∧
      (∀ s₁ ∈ Icc 0 T_max, ∀ s₂ ∈ Icc 0 T_max, |μ_B s₁ - μ_B s₂| ≤ L_μB * |s₁ - s₂|) ∧
      (∀ s₁ ∈ Icc 0 T_max, ∀ s₂ ∈ Icc 0 T_max,
        |smoothJuvenileIndicator ν τ_star s₁ - smoothJuvenileIndicator ν τ_star s₂| ≤
          L_φ * |s₁ - s₂|) := by rfl

/-- Logical equivalence unfolding `DeathKernelBound`. -/
@[simp] theorem deathKernelBound_iff (ν τ_star T_max M_μB L_φ L_μB : ℝ) (μ_B : ℝ → ℝ) :
    DeathKernelBound ν τ_star T_max M_μB L_φ L_μB μ_B ↔
      0 ≤ M_μB ∧ 0 ≤ L_φ ∧ 0 ≤ L_μB ∧ ContinuousOn μ_B (Ici 0) ∧
      (∀ σ ∈ Icc 0 T_max, |μ_B σ| ≤ M_μB) ∧
      (∀ s₁ ∈ Icc 0 T_max, ∀ s₂ ∈ Icc 0 T_max, |μ_B s₁ - μ_B s₂| ≤ L_μB * |s₁ - s₂|) ∧
      (∀ s₁ ∈ Icc 0 T_max, ∀ s₂ ∈ Icc 0 T_max,
        |smoothJuvenileIndicator ν τ_star s₁ - smoothJuvenileIndicator ν τ_star s₂| ≤
          L_φ * |s₁ - s₂|) := by rfl

/-- Construct `DeathKernelBound` on `[0, T_max]` from `ContinuousOn μ_B (Ici 0)` and
`IsPiecewiseSmoothOn μ_B 0 T_max`. -/
theorem continuousOn_muB_and_phi_bounds {ν τ_star T_max : ℝ} {μ_B : ℝ → ℝ}
    (hmax_nn : 0 ≤ T_max) (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 T_max) :
    ∃ M_μB L_μB L_φ : ℝ, DeathKernelBound ν τ_star T_max M_μB L_φ L_μB μ_B := by
  obtain ⟨M_raw, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hμB_cont.mono Icc_subset_Ici_self)
  obtain ⟨_, L_μB, _, _, hLμB, _, _, _, _, hμB_pw⟩ := hμB_smooth.exists_jumpSet_lipschitz hmax_nn
  obtain ⟨K, hK⟩ := (contDiff_smoothJuvenileIndicator ν τ_star (n := (1 : ℕ∞))).contDiffOn
    |>.exists_lipschitzOnWith (by simp) (convex_Icc 0 T_max) isCompact_Icc
  exact ⟨max M_raw 0, L_μB, K, le_max_right _ _, K.coe_nonneg, hLμB, hμB_cont,
    fun σ hσ ↦ (Real.norm_eq_abs _ ▸ hM σ hσ).trans (le_max_left _ _),
    lipschitz_on_Icc_of_continuousOn_piecewise (hμB_cont.mono Icc_subset_Ici_self) hμB_pw,
    fun σ₁ h1 σ₂ h2 ↦ by simpa [Real.dist_eq] using hK.dist_le_mul σ₁ h1 σ₂ h2⟩

private lemma exact_b_continuity_and_bounds
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ R_sol B₀ : ℝ, 0 ≤ R_sol ∧ 0 ≤ B₀ ∧
      (∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |B_tilde τ| ≤ B₀) ∧
      (∀ t ∈ Icc 0 T_1, |x t| ≤ R_sol ∧ |u t 0| ≤ R_sol ∧ (∫ τ in Ici 0, |u t τ|) ≤ R_sol) ∧
      ContinuousOn (fun t ↦ u t 0) (Ioc 0 T_1) ∧ Tendsto (fun t ↦ u t 0) (𝓝[>] 0)
        (𝓝 (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ)) := by
  have hmax_nn : 0 ≤ maxAge τ_0max T_1 := by rw [maxAge_apply]; linarith
  obtain ⟨B₀, _, _, hB₀_nn, _, _, _, _, hB_bdd, _⟩ := hB_smooth.exists_jumpSet_lipschitz hmax_nn
  let B_cut τ := if τ ≤ maxAge τ_0max T_1 then B_tilde τ else 0
  have hBcut_bdd τ (hτ : 0 ≤ τ) : |B_cut τ| ≤ B₀ := by
    dsimp [B_cut]; split_ifs with h; exacts [hB_bdd τ ⟨hτ, h⟩, by simpa using hB₀_nn]
  have hBcut_meas : AEStronglyMeasurable B_cut (volume.restrict (Ici 0)) := by
    rw [← Icc_union_Ioi_eq_Ici hmax_nn]
    exact (((hB_smooth.integrableOn hmax_nn).congr_fun (fun _ h ↦ (ite_eq_left h.2).symm)
      measurableSet_Icc).union ((integrableOn_zero (μ := volume) (s := Ioi (maxAge τ_0max T_1))
      ).congr_fun (fun _ (h : _ < _) ↦ (ite_eq_right (not_le_of_gt h)).symm)
      measurableSet_Ioi)).aestronglyMeasurable
  have heq_br t (ht : t ∈ Icc 0 T_1) : (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ *
      u t τ) = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_cut (x t) τ * u t τ :=
    setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ by
      by_cases hle : τ ≤ maxAge τ_0max T_1
      · simp only [B_cut, birthRate_apply, hle, ↓reduceIte]
      · rw [predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp ht
          (by rw [maxAge_apply] at *; linarith [ht.2]), mul_zero, mul_zero]
  have hsol_cut : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_cut μ_B u₀ x u :=
    (isCharacteristicSolution_iff ..).mpr ⟨fun _ ht ↦ hsol.integrableOn ht,
      fun _ ht ↦ hsol.hasDerivWithinAt_prey ht, fun _ hτ₀ _ ht ↦
      hsol.hasDerivWithinAt_initialCohort hτ₀ ht, fun _ ht₀ _ ht ↦
      hsol.hasDerivWithinAt_renewalCohort ht₀ ht, fun t ht ↦ (hsol.renewal_boundary ht).trans
      (heq_br t ⟨ht.1.le, ht.2⟩), hsol.prey_init, fun _ hτ ↦ hsol.predator_init hτ⟩
  obtain ⟨R_sol, hRsol_nn, hRsol⟩ := exists_yNorm_bound_of_isCharacteristicSolution hsol_cut
    hμB_cont ⟨B₀, hBcut_bdd⟩ hτ0 hu₀_supp hT.le
  have hR0 : |x₀| + (∫ τ in Ici 0, |u₀ τ|) < 2 * R_sol + 1 := by
    have h0 := hRsol 0 ⟨le_rfl, hT.le⟩; rw [hsol.prey_init] at h0
    linarith [h0.1, h0.2.2, show (∫ τ in Ici 0, |u₀ τ|) = ∫ τ in Ici 0, |u 0 τ| from
      setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by rw [hsol.predator_init hτ]]
  obtain ⟨x', u', hTs_Icc, _, hsol', _, _, hTs_exit, hTs_u0⟩ := lemma_existence r a s b k g ζ
    μ_M ρ ν τ_star x₀ T_1 (2 * R_sol + 1) τ_0max B_cut μ_B u₀ hT.le hτ_star hτ0 hu₀_smooth
    hu₀_supp hμB_cont hBcut_meas ⟨B₀, hBcut_bdd⟩ hR0
  set T_star := cylinderExitTime T_1 (2 * R_sol + 1) x' u'
  have hsub {c : ℝ} : Icc c T_star ⊆ Icc c T_1 := Icc_subset_Icc_right hTs_Icc.2
  have hsol_res : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_cut μ_B u₀ x
      u := (isCharacteristicSolution_iff ..).mpr ⟨fun _ ht ↦ hsol_cut.integrableOn (hsub ht),
    fun _ ht ↦ (hsol_cut.hasDerivWithinAt_prey (hsub ht)).mono hsub, fun _ hτ₀ _ ht ↦
      (hsol_cut.hasDerivWithinAt_initialCohort hτ₀ (hsub ht)).mono hsub, fun _ ht₀ _ ht ↦
      (hsol_cut.hasDerivWithinAt_renewalCohort ⟨ht₀.1, ht₀.2.trans hTs_Icc.2⟩
      ⟨ht.1, ht.2.trans hTs_Icc.2⟩).mono hsub, fun _ ht ↦ hsol_cut.renewal_boundary
      ⟨ht.1, ht.2.trans hTs_Icc.2⟩, hsol_cut.prey_init, fun _ hτ ↦ hsol_cut.predator_init hτ⟩
  obtain ⟨_, hx_eq, hu_eq⟩ := characteristicSolution_unique hsol_res hsol' hTs_Icc.1 hτ_star hτ0
    hu₀_supp hμB_cont hBcut_meas ⟨B₀, hBcut_bdd⟩
  have hTs_eq : T_star = T_1 := by
    by_contra hne; have hex := hTs_exit (lt_of_le_of_ne hTs_Icc.2 hne)
    rw [← hx_eq T_star ⟨hTs_Icc.1, le_rfl⟩, show (∫ τ in Ici 0, |u' T_star τ|) =
      ∫ τ in Ici 0, |u T_star τ| from setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by
        rw [hu_eq T_star ⟨hTs_Icc.1, le_rfl⟩ τ hτ]] at hex
    linarith [(hRsol T_star hTs_Icc).1, (hRsol T_star hTs_Icc).2.2]
  rw [hTs_eq] at hx_eq hu_eq hTs_u0; obtain ⟨hcont_u', htend_u'⟩ := hTs_u0 hT
  have heq0 : (∫ τ in Ici 0, birthRate k ζ ν τ_star B_cut x₀ τ * u₀ τ) =
      ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ := by
    have h0 := heq_br 0 ⟨le_rfl, hT.le⟩; simp only [hsol.prey_init] at h0
    have hl : (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u 0 τ) =
        ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ :=
      setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by rw [hsol.predator_init hτ]
    have hr : (∫ τ in Ici 0, birthRate k ζ ν τ_star B_cut x₀ τ * u 0 τ) =
        ∫ τ in Ici 0, birthRate k ζ ν τ_star B_cut x₀ τ * u₀ τ :=
      setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by rw [hsol.predator_init hτ]
    rw [← hr, ← h0, hl]
  have hcongr t (ht : t ∈ Ioc 0 T_1) : u t 0 = u' t 0 := hu_eq t ⟨ht.1.le, ht.2⟩ 0 le_rfl
  exact ⟨R_sol, B₀, hRsol_nn, hB₀_nn, hB_bdd, hRsol, hcont_u'.congr hcongr,
    heq0 ▸ htend_u'.congr' (eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Iic_mem_nhds hT))
      fun t ht ↦ (hcongr t ht).symm)⟩

private lemma lipschitz_prey_of_bound {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {R : ℝ} (hR_nn : 0 ≤ R) (hτ_star : 0 ≤ τ_star)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    (hR : ∀ t ∈ Icc 0 T_1, |x t| ≤ R ∧ (∫ τ in Ici 0, |u t τ|) ≤ R) :
    ∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1,
      |x t₁ - x t₂| ≤ (R * (|r| + |a| * R + (|s| + |b|) * R)) * |t₁ - t₂| :=
  fun t₁ ht₁ t₂ ht₂ ↦ by
  simpa [Real.norm_eq_abs, abs_sub_comm] using (convex_Icc 0 T_1
    ).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht ↦ hsol.hasDerivWithinAt_prey ht)
    (fun t ht ↦ by
      have hj : |juvenilePop τ_star (u t)| ≤ R := juvenilePop_apply .. ▸ by
        simpa using (abs_setIntegral_sub_le_Ici (S := Ico 0 τ_star) (hsol.integrableOn ht)
          integrableOn_zero fun _ h ↦ h.1).trans (by simpa using (hR t ht).2)
      have ha : |adultPop τ_star (u t)| ≤ R := adultPop_apply .. ▸ by
        simpa using (abs_setIntegral_sub_le_Ici (S := Ici τ_star) (hsol.integrableOn ht)
          integrableOn_zero (Ici_subset_Ici.mpr hτ_star)).trans (by simpa using (hR t ht).2)
      rw [Real.norm_eq_abs, preyRhs_apply, preyGrowthRate_apply, abs_mul]
      have := abs_add_le (r - a * x t) (s * juvenilePop τ_star (u t))
      have := abs_sub (r - a * x t + s * juvenilePop τ_star (u t)) (b * adultPop τ_star (u t))
      have := abs_sub r (a * x t); rw [abs_mul a, abs_mul s, abs_mul b] at *
      exact mul_le_mul (hR t ht).1 (by
        nlinarith [mul_le_mul_of_nonneg_left (hR t ht).1 (abs_nonneg a), abs_nonneg s,
          abs_nonneg b]) (abs_nonneg _) hR_nn) ht₂ ht₁

/-- Global Lipschitz time-regularity of `x` on `[0, T_1]` for any `IsCharacteristicSolution`. -/
theorem lipschitz_prey_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 ≤ T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ L_x : ℝ, 0 ≤ L_x ∧
      ∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1, |x t₁ - x t₂| ≤ L_x * |t₁ - t₂| := by
  obtain ⟨R, hR_nn, hR⟩ := exists_yNorm_bound_of_isCharacteristicSolution hsol hμB_cont hB_bdd hτ0
    hu₀_supp hT
  exact ⟨R * (|r| + |a| * R + (|s| + |b|) * R), by positivity,
    lipschitz_prey_of_bound hR_nn hτ_star hsol fun t ht ↦ ⟨(hR t ht).1, (hR t ht).2.2⟩⟩

private lemma exp_neg_mul_le {ρ R w : ℝ} (hw : |w| ≤ R) : -ρ * w ≤ |ρ| * R :=
  (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)

/-- Interval integrability of `s ↦ deathRate ... μ_B (x s) (α s)` on `[a, b]` for continuous
nonnegative `α`. -/
theorem deathRate_intervalIntegrable (g μ_M ρ ν τ_star : ℝ) {a b : ℝ} {μ_B x α : ℝ → ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Icc a b)) (hα : ContinuousOn α (Icc a b))
    (hα0 : ∀ s ∈ Icc a b, 0 ≤ α s) (hμB : ContinuousOn μ_B (Ici 0)) :
    IntervalIntegrable (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) volume a b :=
  ((((continuousOn_const.mul hx).mul ((contDiff_smoothJuvenileIndicator ν τ_star (n := 0)
    ).continuous.comp_continuousOn hα)).add (hμB.comp hα hα0)).add (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hx)))).congr
    (fun _ _ ↦ deathRate_apply ..) |>.intervalIntegrable_of_Icc (μ := volume) hab

/-- Pointwise bound on `deathRate` for `|w| ≤ R` and `σ ∈ [0, T_max]`. -/
theorem deathRate_bound {g μ_M ρ ν τ_star R M_μB T_max w σ : ℝ} {μ_B : ℝ → ℝ}
    (hμB_bdd : ∀ σ ∈ Icc 0 T_max, |μ_B σ| ≤ M_μB) (hw : |w| ≤ R) (hσ : σ ∈ Icc 0 T_max) :
    |deathRate g μ_M ρ ν τ_star μ_B w σ| ≤ |g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R) := by
  rw [deathRate_apply]
  have h1 : |g * w * smoothJuvenileIndicator ν τ_star σ| ≤ |g| * R := by
    rw [abs_mul, abs_mul, abs_of_nonneg (smoothJuvenileIndicator_nonneg _ _ _)]
    exact (mul_le_of_le_one_right (by positivity) (smoothJuvenileIndicator_le_one _ _ _)).trans
      (mul_le_mul_of_nonneg_left hw (abs_nonneg g))
  have h3 : |μ_M * Real.exp (-ρ * w)| ≤ |μ_M| * Real.exp (|ρ| * R) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exp_neg_mul_le hw)) (abs_nonneg μ_M)
  linarith [abs_add_le (g * w * smoothJuvenileIndicator ν τ_star σ + μ_B σ)
    (μ_M * Real.exp (-ρ * w)), abs_add_le (g * w * smoothJuvenileIndicator ν τ_star σ) (μ_B σ),
    hμB_bdd σ hσ]

/-- Local joint Lipschitz estimate for `deathRate` in `(w, σ)` on `[-R, R] × [0, T_max]`. -/
theorem deathRate_lip {g μ_M ρ ν τ_star R T_max M_μB L_φ L_μB w₁ w₂ σ₁ σ₂ : ℝ}
    {μ_B : ℝ → ℝ} (hμ : DeathKernelBound ν τ_star T_max M_μB L_φ L_μB μ_B)
    (hw₁ : |w₁| ≤ R) (hw₂ : |w₂| ≤ R) (hσ₁ : σ₁ ∈ Icc 0 T_max) (hσ₂ : σ₂ ∈ Icc 0 T_max) :
    |deathRate g μ_M ρ ν τ_star μ_B w₁ σ₁ - deathRate g μ_M ρ ν τ_star μ_B w₂ σ₂| ≤
      (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * |w₁ - w₂| +
        (|g| * R * L_φ + L_μB) * |σ₁ - σ₂| := by
  rcases hμ with ⟨_, _, _, _, _, hμB, hφ⟩; have hR : 0 ≤ R := (abs_nonneg _).trans hw₁
  rw [deathRate_apply, deathRate_apply]
  set φ₁ := smoothJuvenileIndicator ν τ_star σ₁; set φ₂ := smoothJuvenileIndicator ν τ_star σ₂
  rw [show g * w₁ * φ₁ + μ_B σ₁ + μ_M * Real.exp (-ρ * w₁) - (g * w₂ * φ₂ + μ_B σ₂ +
    μ_M * Real.exp (-ρ * w₂)) = g * (w₁ - w₂) * φ₁ + g * w₂ * (φ₁ - φ₂) + (μ_B σ₁ - μ_B σ₂) +
      μ_M * (Real.exp (-ρ * w₁) - Real.exp (-ρ * w₂)) by ring]
  have h1 : |g * (w₁ - w₂) * φ₁| ≤ |g| * |w₁ - w₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (smoothJuvenileIndicator_nonneg _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (smoothJuvenileIndicator_le_one _ _ _)
  have h2 : |g * w₂ * (φ₁ - φ₂)| ≤ |g| * R * L_φ * |σ₁ - σ₂| := by
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hw₂ (abs_nonneg g))
      (hφ _ hσ₁ _ hσ₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h4 : |μ_M * (Real.exp (-ρ * w₁) - Real.exp (-ρ * w₂))| ≤
      |μ_M| * |ρ| * Real.exp (|ρ| * R) * |w₁ - w₂| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((abs_exp_sub_le (exp_neg_mul_le hw₁)
      (exp_neg_mul_le hw₂)).trans_eq (by rw [show -ρ * w₁ - -ρ * w₂ = (-ρ) * (w₁ - w₂) by ring,
        abs_mul, abs_neg, mul_comm])) (abs_nonneg μ_M)).trans_eq (by ring)
  linarith [abs_add_le (g * (w₁ - w₂) * φ₁ + g * w₂ * (φ₁ - φ₂) + (μ_B σ₁ - μ_B σ₂))
    (μ_M * (Real.exp (-ρ * w₁) - Real.exp (-ρ * w₂))), abs_add_le (g * (w₁ - w₂) * φ₁ +
    g * w₂ * (φ₁ - φ₂)) (μ_B σ₁ - μ_B σ₂), abs_add_le (g * (w₁ - w₂) * φ₁) (g * w₂ * (φ₁ - φ₂)),
    hμB _ hσ₁ _ hσ₂]

private lemma abs_death_integral_le {g μ_M ρ ν τ_star a b R M_μB T_max : ℝ}
    {μ_B w α : ℝ → ℝ} (hab : a ≤ b) (hμB : ContinuousOn μ_B (Ici 0))
    (hμB_bdd : ∀ σ ∈ Icc 0 T_max, |μ_B σ| ≤ M_μB) (hw : ContinuousOn w (Icc a b))
    (hα : ContinuousOn α (Icc a b)) (hbds : ∀ s ∈ Icc a b, |w s| ≤ R ∧ α s ∈ Icc 0 T_max) :
    |∫ s in a..b, deathRate g μ_M ρ ν τ_star μ_B (w s) (α s)| ≤
      (|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * (b - a) :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans ((intervalIntegral.integral_mono_on
    hab (deathRate_intervalIntegrable g μ_M ρ ν τ_star hab hw hα (fun s hs ↦ (hbds s hs).2.1)
      hμB).abs intervalIntegrable_const fun s hs ↦ deathRate_bound hμB_bdd (hbds s hs).1
      (hbds s hs).2).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))

private lemma abs_death_exp_sub_le (T_1 : ℝ) {g μ_M ρ ν τ_star T_max R M_μB L_φ L_μB a b₀ b C
    c₁ c₂ dw dα : ℝ} {μ_B w₁ α₁ w₂ α₂ : ℝ → ℝ} (hab₀ : a ≤ b₀) (hb₀b : b₀ ≤ b) (hba : b - a ≤ T_1)
    (hR : 0 ≤ R) (hdw : 0 ≤ dw) (hdα : 0 ≤ dα) (hc₂ : |c₂| ≤ C)
    (hμ : DeathKernelBound ν τ_star T_max M_μB L_φ L_μB μ_B)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hα₁ : ContinuousOn α₁ (Icc a b))
    (hw₂ : ContinuousOn w₂ (Icc a b₀)) (hα₂ : ContinuousOn α₂ (Icc a b₀))
    (hb₁ : ∀ s ∈ Icc a b, |w₁ s| ≤ R ∧ α₁ s ∈ Icc 0 T_max)
    (hb₂ : ∀ s ∈ Icc a b₀, |w₂ s| ≤ R ∧ α₂ s ∈ Icc 0 T_max)
    (hd : ∀ s ∈ Icc a b₀, |w₁ s - w₂ s| ≤ dw ∧ |α₁ s - α₂ s| ≤ dα) :
    |c₁ * Real.exp (-∫ s in a..b, deathRate g μ_M ρ ν τ_star μ_B (w₁ s) (α₁ s)) -
      c₂ * Real.exp (-∫ s in a..b₀, deathRate g μ_M ρ ν τ_star μ_B (w₂ s) (α₂ s))| ≤
      Real.exp ((|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * T_1) * |c₁ - c₂| +
        C * Real.exp ((|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * T_1) *
          ((|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * (b - b₀) +
            T_1 * ((|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * dw +
              (|g| * R * L_φ + L_μB) * dα)) := by
  have ⟨hMμB, hLφ, hLμB, hμBc, hμBb, _⟩ := hμ
  let dr₁ s := deathRate g μ_M ρ ν τ_star μ_B (w₁ s) (α₁ s)
  let dr₂ s := deathRate g μ_M ρ ν τ_star μ_B (w₂ s) (α₂ s)
  let M_μ := |g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)
  have hMμ : 0 ≤ M_μ := by dsimp [M_μ]; positivity
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₂; have hab := hab₀.trans hb₀b
  have hi₁ := deathRate_intervalIntegrable g μ_M ρ ν τ_star hab hw₁ hα₁ (fun s hs ↦ (hb₁ s hs).2.1)
    hμBc
  have hi₂ := deathRate_intervalIntegrable g μ_M ρ ν τ_star hab₀ hw₂ hα₂
    (fun s hs ↦ (hb₂ s hs).2.1) hμBc
  have hn1 : -∫ s in a..b, dr₁ s ≤ M_μ * T_1 :=
    (neg_le_abs _).trans ((abs_death_integral_le hab hμBc hμBb hw₁ hα₁ hb₁).trans (by gcongr))
  have hn2 : -∫ s in a..b₀, dr₂ s ≤ M_μ * T_1 := (neg_le_abs _).trans
    ((abs_death_integral_le hab₀ hμBc hμBb hw₂ hα₂ hb₂).trans (by gcongr; linarith))
  have hL := hi₁.mono_set (by
    rw [uIcc_of_le hab₀, uIcc_of_le hab]; exact Icc_subset_Icc_right hb₀b)
  have hR' := hi₁.mono_set (by
    rw [uIcc_of_le hb₀b, uIcc_of_le hab]; exact Icc_subset_Icc_left hab₀)
  have hd₀ : |(∫ s in a..b₀, dr₁ s) - ∫ s in a..b₀, dr₂ s| ≤ T_1 *
      ((|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * dw + (|g| * R * L_φ + L_μB) * dα) := by
    rw [← intervalIntegral.integral_sub hL hi₂]
    exact (intervalIntegral.abs_integral_le_integral_abs hab₀).trans
      ((intervalIntegral.integral_mono_on hab₀ (hL.sub hi₂).abs intervalIntegrable_const
        fun s hs ↦ (deathRate_lip hμ (hb₁ s ⟨hs.1, hs.2.trans hb₀b⟩).1 (hb₂ s hs).1
          (hb₁ s ⟨hs.1, hs.2.trans hb₀b⟩).2 (hb₂ s hs).2).trans (add_le_add
          (mul_le_mul_of_nonneg_left (hd s hs).1 (by positivity))
          (mul_le_mul_of_nonneg_left (hd s hs).2 (by positivity)))).trans
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; gcongr; linarith))
  have hdiff_I : |(∫ s in a..b, dr₁ s) - ∫ s in a..b₀, dr₂ s| ≤ M_μ * (b - b₀) + T_1 *
      ((|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * dw + (|g| * R * L_φ + L_μB) * dα) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR', add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add hd₀ (abs_death_integral_le hb₀b hμBc hμBb
      (hw₁.mono (Icc_subset_Icc_left hab₀)) (hα₁.mono (Icc_subset_Icc_left hab₀))
      fun s hs ↦ hb₁ s ⟨hab₀.trans hs.1, hs.2⟩)) |>.trans_eq (add_comm _ _)
  rw [show c₁ * Real.exp (-∫ s in a..b, dr₁ s) - c₂ * Real.exp (-∫ s in a..b₀, dr₂ s) =
    (c₁ - c₂) * Real.exp (-∫ s in a..b, dr₁ s) +
      c₂ * (Real.exp (-∫ s in a..b, dr₁ s) - Real.exp (-∫ s in a..b₀, dr₂ s)) by ring]
  have ht1 : |(c₁ - c₂) * Real.exp (-∫ s in a..b, dr₁ s)| ≤
      Real.exp (M_μ * T_1) * |c₁ - c₂| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn1) (abs_nonneg _)
  have ht2 : |c₂ * (Real.exp (-∫ s in a..b, dr₁ s) - Real.exp (-∫ s in a..b₀, dr₂ s))| ≤
      C * Real.exp (M_μ * T_1) * (M_μ * (b - b₀) + T_1 *
        ((|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * dw + (|g| * R * L_φ + L_μB) * dα)) := by
    rw [abs_mul, mul_assoc]; refine mul_le_mul hc₂ ((abs_exp_sub_le hn1 hn2).trans ?_)
      (abs_nonneg _) hC
    rw [neg_sub_neg, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hdiff_I (Real.exp_pos _).le
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma abs_initialCohort_sub_le {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ}
    {R M_μB L_φ L_μB M_u0 t₁ t₂ σ₁ σ₂ : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hR : 0 ≤ R) (ht₂ : 0 ≤ t₂) (ht21 : t₂ ≤ t₁) (ht₁ : t₁ ≤ T_1) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hτ₁ : t₁ + σ₁ ≤ maxAge τ_0max T_1) (hτ₂ : t₂ + σ₂ ≤ maxAge τ_0max T_1)
    (hμ : DeathKernelBound ν τ_star (maxAge τ_0max T_1) M_μB L_φ L_μB μ_B)
    (hx_cont : ContinuousOn x (Icc 0 T_1)) (hx_bdd : ∀ t ∈ Icc 0 T_1, |x t| ≤ R)
    (hu0_c2 : |u₀ σ₂| ≤ M_u0)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    |u t₁ (t₁ + σ₁) - u t₂ (t₂ + σ₂)| ≤
      Real.exp ((|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * T_1) * |u₀ σ₁ - u₀ σ₂| +
        M_u0 * Real.exp ((|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * T_1) *
          ((|g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R)) * (t₁ - t₂) +
            T_1 * ((|g| * R * L_φ + L_μB) * |σ₁ - σ₂|)) := by
  have hμB_cont := hμ.2.2.2.1
  rw [initialCohort_eq_exp hsol hμB_cont hσ₁ ⟨ht₂.trans ht21, ht₁⟩,
    initialCohort_eq_exp hsol hμB_cont hσ₂ ⟨ht₂, ht21.trans ht₁⟩]
  exact (abs_death_exp_sub_le T_1 (dw := 0) (dα := |σ₁ - σ₂|) ht₂ ht21 (by linarith) hR le_rfl
    (abs_nonneg _) hu0_c2 hμ (hx_cont.mono (Icc_subset_Icc_right ht₁)) (by fun_prop)
    (hx_cont.mono (Icc_subset_Icc_right (ht21.trans ht₁))) (by fun_prop)
    (fun s hs ↦ ⟨hx_bdd s ⟨hs.1, hs.2.trans ht₁⟩, add_nonneg hs.1 hσ₁, by linarith [hs.2]⟩)
    (fun s hs ↦ ⟨hx_bdd s ⟨hs.1, hs.2.trans (ht21.trans ht₁)⟩, add_nonneg hs.1 hσ₂,
      by linarith [hs.2]⟩) fun s _ ↦ ⟨by simp, by ring_nf; rfl⟩).trans_eq (by ring)

/-- Pointwise bound and prey-Lipschitz bound for `birthRate` when `|x| ≤ R_sol` and
`|B_tilde τ| ≤ B₀`. -/
theorem birthRate_bound_lip {k ζ ν τ_star B₀ R_sol : ℝ} {B_tilde : ℝ → ℝ} (hB₀ : 0 ≤ B₀) :
    (∀ {x τ : ℝ}, |x| ≤ R_sol → |B_tilde τ| ≤ B₀ →
      |birthRate k ζ ν τ_star B_tilde x τ| ≤ |k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))) ∧
    (∀ {x₁ x₂ τ : ℝ}, |x₁| ≤ R_sol → |x₂| ≤ R_sol → |B_tilde τ| ≤ B₀ →
      |birthRate k ζ ν τ_star B_tilde x₁ τ - birthRate k ζ ν τ_star B_tilde x₂ τ| ≤
        (|k| + B₀ * |ζ| * Real.exp (|ζ| * R_sol)) * |x₁ - x₂|) := by
  refine ⟨fun {x τ} hx hB ↦ ?_, fun {x₁ x₂ τ} hx₁ hx₂ hB ↦ ?_⟩ <;> simp only [birthRate_apply]
  · have h1 : |k * x * smoothAdultIndicator ν τ_star τ| ≤ |k| * R_sol := by
      rw [abs_mul, abs_mul, abs_of_nonneg (smoothAdultIndicator_nonneg _ _ _)]
      exact (mul_le_of_le_one_right (by positivity) (smoothAdultIndicator_le_one _ _ _)).trans
        (mul_le_mul_of_nonneg_left hx (abs_nonneg k))
    have h2 : |B_tilde τ * (1 - Real.exp (-ζ * x))| ≤ B₀ * (1 + Real.exp (|ζ| * R_sol)) := by
      rw [abs_mul]; exact mul_le_mul hB ((abs_sub 1 _).trans (by
        rw [abs_one, abs_of_pos (Real.exp_pos _)]
        exact add_le_add le_rfl (Real.exp_le_exp.mpr (exp_neg_mul_le hx)))) (abs_nonneg _) hB₀
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · set φ := smoothAdultIndicator ν τ_star τ
    rw [show k * x₁ * φ + B_tilde τ * (1 - Real.exp (-ζ * x₁)) - (k * x₂ * φ + B_tilde τ *
      (1 - Real.exp (-ζ * x₂))) = k * (x₁ - x₂) * φ - B_tilde τ * (Real.exp (-ζ * x₁) -
      Real.exp (-ζ * x₂)) by ring]
    have h1 : |k * (x₁ - x₂) * φ| ≤ |k| * |x₁ - x₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (smoothAdultIndicator_nonneg _ _ _)]
      exact mul_le_of_le_one_right (by positivity) (smoothAdultIndicator_le_one _ _ _)
    have h2 : |B_tilde τ * (Real.exp (-ζ * x₁) - Real.exp (-ζ * x₂))| ≤
        B₀ * |ζ| * Real.exp (|ζ| * R_sol) * |x₁ - x₂| := by
      rw [abs_mul]; exact (mul_le_mul hB ((abs_exp_sub_le (exp_neg_mul_le hx₁)
        (exp_neg_mul_le hx₂)).trans_eq (by rw [show -ζ * x₁ - -ζ * x₂ = (-ζ) * (x₁ - x₂) by ring,
          abs_mul, abs_neg, mul_comm])) (abs_nonneg _) hB₀).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma integrableOn_birthRate_Icc {k ζ ν τ_star T_max B₀ R_sol xv : ℝ}
    {B_tilde v : ℝ → ℝ} (hmax_nn : 0 ≤ T_max) (hB_sm : IsPiecewiseSmoothOn B_tilde 0 T_max)
    (hB_bdd : ∀ τ ∈ Icc 0 T_max, |B_tilde τ| ≤ B₀) (hB₀ : 0 ≤ B₀) (hx : |xv| ≤ R_sol)
    (hv : IntegrableOn v (Icc 0 T_max) volume) :
    IntegrableOn (fun τ ↦ birthRate k ζ ν τ_star B_tilde xv τ * v τ) (Icc 0 T_max) volume := by
  refine Integrable.mono' (hv.norm.const_mul (|k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))))
    (((((contDiff_smoothAdultIndicator ν τ_star (n := 0)).continuous.aestronglyMeasurable
      ).const_mul (k * xv)).add ((hB_sm.integrableOn hmax_nn).aestronglyMeasurable.mul_const
      (1 - Real.exp (-ζ * xv)))).congr (Eventually.of_forall fun _ ↦ (birthRate_apply ..).symm)
      |>.mul hv.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((birthRate_bound_lip hB₀).1 hx (hB_bdd τ hτ))
          (abs_nonneg _)))

private lemma abs_birth_integral_diff_le {k ζ ν τ_star B₀ R_sol T_max x₁ x₂ : ℝ}
    {B_tilde u₁ u₂ : ℝ → ℝ} (hmax_nn : 0 ≤ T_max) (hB₀ : 0 ≤ B₀)
    (hB_sm : IsPiecewiseSmoothOn B_tilde 0 T_max) (hB_bdd : ∀ τ ∈ Icc 0 T_max, |B_tilde τ| ≤ B₀)
    (hx₁ : |x₁| ≤ R_sol) (hx₂ : |x₂| ≤ R_sol) (hu₁_int : IntegrableOn u₁ (Ici 0) volume)
    (hu₂_int : IntegrableOn u₂ (Ici 0) volume) (hu₁_supp : ∀ τ, T_max < τ → u₁ τ = 0)
    (hu₂_supp : ∀ τ, T_max < τ → u₂ τ = 0) :
    |(∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₁ τ * u₁ τ) -
      (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₂ τ * u₂ τ)| ≤
      (|k| + B₀ * |ζ| * Real.exp (|ζ| * R_sol)) * |x₁ - x₂| * (∫ τ in Ici 0, |u₁ τ|) +
        (|k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))) * (∫ τ in Ici 0, |u₁ τ - u₂ τ|) := by
  let br := birthRate k ζ ν τ_star B_tilde; have hR_nn : 0 ≤ R_sol := (abs_nonneg _).trans hx₁
  have hbi {xv : ℝ} {uv : ℝ → ℝ} (hxv : |xv| ≤ R_sol) (huv : IntegrableOn uv (Ici 0) volume)
      (hs : ∀ τ, T_max < τ → uv τ = 0) : IntegrableOn (fun τ ↦ br xv τ * uv τ) (Ici 0) volume :=
    Icc_union_Ioi_eq_Ici hmax_nn ▸ (integrableOn_birthRate_Icc hmax_nn hB_sm hB_bdd hB₀ hxv
      (huv.mono_set Icc_subset_Ici_self)).union ((integrableOn_zero (μ := volume)
      (s := Ioi T_max)).congr_fun (fun τ hτ ↦ by rw [hs τ hτ, mul_zero]) measurableSet_Ioi)
  have h1 := hbi hx₁ hu₁_int hu₁_supp; have h2 := hbi hx₂ hu₂_int hu₂_supp
  rw [← integral_sub h1 h2]
  let c₁ := (|k| + B₀ * |ζ| * Real.exp (|ζ| * R_sol)) * |x₁ - x₂|
  let c₂ := |k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (h1.sub h2).norm ((hu₁_int.norm.const_mul c₁).add ((hu₁_int.sub hu₂_int).norm.const_mul c₂))
    ?_).trans_eq (by
      simp only [Pi.add_apply]; rw [integral_add (hu₁_int.norm.const_mul c₁)
        ((hu₁_int.sub hu₂_int).norm.const_mul c₂), integral_const_mul, integral_const_mul]
      simp only [Real.norm_eq_abs, Pi.sub_apply, c₁, c₂]))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  simp only [Real.norm_eq_abs, Pi.add_apply, Pi.sub_apply]
  rcases le_or_gt τ T_max with hle | hgt
  · rw [show br x₁ τ * u₁ τ - br x₂ τ * u₂ τ =
      (br x₁ τ - br x₂ τ) * u₁ τ + br x₂ τ * (u₁ τ - u₂ τ) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((birthRate_bound_lip hB₀).2 hx₁ hx₂
        (hB_bdd τ ⟨hτ, hle⟩)) (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((birthRate_bound_lip hB₀).1 hx₂
        (hB_bdd τ ⟨hτ, hle⟩)) (abs_nonneg _)))
  · simp [hu₁_supp τ hgt, hu₂_supp τ hgt]

private lemma exact_u_bound_of_sol
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max R_sol M_μB M_b M_u0 : ℝ}
    {B_tilde μ_B u₀ x b_ex : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hτ0 : 0 ≤ τ_0max)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_bdd : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |μ_B τ| ≤ M_μB)
    (hx_cont : ContinuousOn x (Icc 0 T_1)) (hx_bdd : ∀ t ∈ Icc 0 T_1, |x t| ≤ R_sol)
    (hb_eq : ∀ t ∈ Ioc 0 T_1, b_ex t = u t 0) (hb_bdd : ∀ t ∈ Icc 0 T_1, |b_ex t| ≤ M_b)
    (hu0_bdd : ∀ τ ∈ Icc 0 τ_0max, |u₀ τ| ≤ M_u0)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∀ t ∈ Icc 0 T_1, ∀ τ ≥ 0, |u t τ| ≤
      max M_b M_u0 * Real.exp ((|g| * R_sol + M_μB + |μ_M| * Real.exp (|ρ| * R_sol)) * T_1) := by
  let M_μ := |g| * R_sol + M_μB + |μ_M| * Real.exp (|ρ| * R_sol); intro t ht τ hτ
  have hMμB : 0 ≤ M_μB := (abs_nonneg _).trans
    (hμB_bdd 0 ⟨le_rfl, by rw [maxAge_apply]; linarith [ht.1, ht.2, hτ0]⟩)
  have hR : 0 ≤ R_sol := (abs_nonneg _).trans (hx_bdd t ht)
  have hMb : 0 ≤ M_b := (abs_nonneg _).trans (hb_bdd t ht)
  have hMu0 : 0 ≤ M_u0 := (abs_nonneg _).trans (hu0_bdd 0 ⟨le_rfl, hτ0⟩)
  have hMμ : 0 ≤ M_μ := by dsimp [M_μ]; positivity
  rcases lt_or_ge τ t with hlt | hle
  · have ht0 : t - τ ∈ Ioc 0 T_1 := ⟨sub_pos.mpr hlt, (sub_le_self t hτ).trans ht.2⟩
    have hre := renewalCohort_eq_exp hsol hμB_cont ht0 ⟨sub_le_self t hτ, ht.2⟩
    rw [sub_sub_cancel] at hre; rw [hre, abs_mul, abs_of_pos (Real.exp_pos _), ← hb_eq _ ht0]
    exact mul_le_mul ((hb_bdd _ ⟨ht0.1.le, ht0.2⟩).trans (le_max_left _ _)) (Real.exp_le_exp.mpr
      ((neg_le_abs _).trans ((abs_death_integral_le (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν)
        (τ_star := τ_star) (sub_le_self t hτ) hμB_cont hμB_bdd (hx_cont.mono (Icc_subset_Icc
        ht0.1.le ht.2)) (by fun_prop) fun s hs ↦ ⟨hx_bdd s ⟨ht0.1.le.trans hs.1, hs.2.trans ht.2⟩,
        sub_nonneg.mpr hs.1, by rw [maxAge_apply]; linarith [hs.1, hs.2, ht.2, hτ0, ht0.1]⟩
        ).trans (mul_le_mul_of_nonneg_left (by linarith [ht.2, ht0.1] : t - (t - τ) ≤ T_1) hMμ)))
      ) (Real.exp_pos _).le (by positivity)
  · rcases le_or_gt (τ - t) τ_0max with hsub | hgt
    · have hτ₀ : τ - t ∈ Icc 0 τ_0max := ⟨sub_nonneg.mpr hle, hsub⟩
      have hin := initialCohort_eq_exp hsol hμB_cont hτ₀.1 ht; rw [add_sub_cancel] at hin
      rw [hin, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul ((hu0_bdd _ hτ₀).trans (le_max_right _ _)) (Real.exp_le_exp.mpr
        ((neg_le_abs _).trans ((abs_death_integral_le (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν)
          (τ_star := τ_star) ht.1 hμB_cont hμB_bdd (hx_cont.mono (Icc_subset_Icc_right ht.2))
          (by fun_prop) fun s hs ↦ ⟨hx_bdd s ⟨hs.1, hs.2.trans ht.2⟩, add_nonneg hs.1 hτ₀.1,
          by rw [maxAge_apply]; linarith [hs.2, ht.2, hτ₀.2]⟩).trans
          (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - 0 ≤ T_1) hMμ))))
        (Real.exp_pos _).le (by positivity)
    · rw [predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp ht
        (by rw [maxAge_apply]; linarith), abs_zero]; positivity

private lemma volterra_gronwall_le {T_1 K_b C_0 : ℝ} {w : ℝ → ℝ} (hT : 0 ≤ T_1) (hKb : 0 < K_b)
    (hC0 : 0 ≤ C_0) (hw_cont : ContinuousOn w (Icc 0 T_1))
    (hvolt : ∀ s ∈ Icc 0 T_1, w s ≤ K_b * (∫ s₀ in 0..s, w s₀) + C_0) :
    ∀ t ∈ Icc 0 T_1, w t ≤ C_0 * Real.exp (K_b * T_1) := fun t ht ↦ by
  let w_ext s := w (max 0 (min T_1 s)); let Y s := (∫ s₀ in 0..s, w_ext s₀) + C_0 / K_b
  have hwc : Continuous w_ext := hw_cont.comp_continuous (continuous_const.max
    (continuous_const.min continuous_id)) fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hwe s (hs : s ∈ Icc 0 T_1) : w_ext s = w s := by
    dsimp [w_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have heq s (hs : s ∈ Icc 0 T_1) : (∫ s₀ in 0..s, w_ext s₀) = ∫ s₀ in 0..s, w s₀ :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu; exact hwe u ⟨hu.1, hu.2.trans hs.2⟩
  have hYd s : HasDerivAt Y (w_ext s) s := (intervalIntegral.integral_hasDerivAt_right
    (hwc.intervalIntegrable 0 s) (hwc.stronglyMeasurableAtFilter volume (𝓝 s))
    hwc.continuousAt).add_const _
  have hYl := le_mul_exp_of_deriv_right_le (fun s _ ↦ (hYd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hYd s).hasDerivWithinAt) (fun s hs ↦ by
      rw [hwe s ⟨hs.1, hs.2.le⟩]; refine (hvolt s ⟨hs.1, hs.2.le⟩).trans_eq ?_
      dsimp [Y]; rw [heq s ⟨hs.1, hs.2.le⟩]; field_simp [hKb.ne']) ht
  rw [show Y 0 = C_0 / K_b by simp [Y]] at hYl
  exact ((hvolt t ht).trans_eq (by dsimp [Y]; rw [heq t ht]; field_simp [hKb.ne'])).trans
    ((mul_le_mul_of_nonneg_left hYl hKb.le).trans (by
      rw [show K_b * (C_0 / K_b * Real.exp (K_b * t)) = C_0 * Real.exp (K_b * t) by
        field_simp [hKb.ne']]; gcongr; exact ht.2))

private lemma predator_shift_bound_of_sol {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max R_sol M_μB
    L_μB L_φ M_b M_u0 L_u0 L_x : ℝ} {P_u0 : Finset ℝ} {B_tilde μ_B u₀ x b_ex : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ0 : 0 ≤ τ_0max) (hMu0 : 0 ≤ M_u0) (hLu0 : 0 ≤ L_u0)
    (hLx : 0 ≤ L_x) (hMb : 0 ≤ M_b) (hR : 0 ≤ R_sol) (hτPu0 : τ_0max ∈ P_u0)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hu0_bdd : ∀ τ ∈ Icc 0 τ_0max, |u₀ τ| ≤ M_u0) (hu0_lip : ∀ u₁ ∈ Icc 0 τ_0max,
      ∀ u₂ ∈ Icc 0 τ_0max, u₁ ≤ u₂ → (∀ p ∈ P_u0, p ∉ Icc u₁ u₂) →
        |u₀ u₁ - u₀ u₂| ≤ L_u0 * |u₁ - u₂|)
    (hμ : DeathKernelBound ν τ_star (maxAge τ_0max T_1) M_μB L_φ L_μB μ_B)
    (hx_cont : ContinuousOn x (Icc 0 T_1)) (hx_bdd : ∀ t ∈ Icc 0 T_1, |x t| ≤ R_sol)
    (hx_lip : ∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1, |x t₁ - x t₂| ≤ L_x * |t₁ - t₂|)
    (hb_cont : ContinuousOn b_ex (Icc 0 T_1)) (hb_eq : ∀ t ∈ Ioc 0 T_1, b_ex t = u t 0)
    (hb_bdd : ∀ t ∈ Icc 0 T_1, |b_ex t| ≤ M_b)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ E_μ M_u C_u : ℝ, 0 ≤ E_μ ∧ 0 ≤ M_u ∧ 0 ≤ C_u ∧
      (∀ t ∈ Icc 0 T_1, ∀ τ ≥ 0, |u t τ| ≤ M_u) ∧ ∀ {t δ : ℝ}, 0 ≤ t → 0 ≤ δ → t + δ ≤ T_1 →
        ∫ τ in Ici 0, |u (t + δ) τ - u t τ| ≤
          E_μ * (∫ s₀ in 0..t, |b_ex (s₀ + δ) - b_ex s₀|) + C_u * δ := by
  have ⟨hMμB, hLφ, hLμB, hμBc, hμBb, _⟩ := hμ
  let M_μ := |g| * R_sol + M_μB + |μ_M| * Real.exp (|ρ| * R_sol)
  let E_μ := Real.exp (M_μ * T_1); let M_u := max M_b M_u0 * E_μ
  let K_μw := |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R_sol); let K_μτ := |g| * R_sol * L_φ + L_μB
  let C_u := 4 * M_u + T_1 * (M_b * E_μ * T_1 * K_μw * L_x) + E_μ * (τ_0max * L_u0 +
    2 * (P_u0.card : ℝ) * M_u0) + τ_0max * (M_u0 * E_μ * (M_μ + T_1 * K_μτ))
  have hEμ : 0 ≤ E_μ := (Real.exp_pos _).le; have hMu : 0 ≤ M_u := by positivity
  have hu_bdd :=
    exact_u_bound_of_sol hτ0 hu₀_supp hμBc hμBb hx_cont hx_bdd hb_eq hb_bdd hu0_bdd hsol
  refine ⟨E_μ, M_u, C_u, hEμ, hMu, by positivity, hu_bdd, fun {t δ} ht hδ htδ ↦ ?_⟩
  have htI : t ∈ Icc 0 T_1 := ⟨ht, by linarith⟩
  have htδI : t + δ ∈ Icc 0 T_1 := ⟨by linarith, htδ⟩
  let dg τ := |u (t + δ) τ - u t τ|
  have hdg : IntegrableOn dg (Ici 0) volume :=
    ((hsol.integrableOn htδI).sub (hsol.integrableOn htI)).norm
  have hsub c d (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ t + δ + τ_0max) :
      IntervalIntegrable dg volume c d := ((intervalIntegrable_iff_integrableOn_Icc_of_le
    (by linarith : 0 ≤ t + δ + τ_0max)).mpr (hdg.mono_set Icc_subset_Ici_self)).mono_set
    (by rw [uIcc_of_le hcd, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hc hd)
  have h_ico c d (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ t + δ + τ_0max) :
      (∫ τ in c..d, dg τ) ≤ 2 * M_u * (d - c) := (intervalIntegral.integral_mono_on hcd
    (hsub c d hc hcd hd) intervalIntegrable_const fun τ hτ ↦ (abs_sub _ _).trans ((add_le_add
      (hu_bdd _ htδI _ (hc.trans hτ.1)) (hu_bdd _ htI _ (hc.trans hτ.1))).trans_eq
      (two_mul _).symm)).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have h_tail : (∫ τ in Ioi (t + δ + τ_0max), dg τ) = 0 := setIntegral_eq_zero_of_forall_eq_zero
    fun τ (hτ : _ < τ) ↦ by dsimp [dg]; rw [predator_eq_zero_of_gt_maxAge hsol hμBc hτ0 hu₀_supp
      htδI (by rw [maxAge_apply]; linarith), predator_eq_zero_of_gt_maxAge hsol hμBc hτ0 hu₀_supp
      htI (by rw [maxAge_apply]; linarith), sub_self, abs_zero]
  have hsplit : (∫ τ in Ici 0, dg τ) = (∫ τ in 0..t, dg τ) + (∫ τ in t..(t + δ), dg τ) +
      ∫ τ in (t + δ)..(t + δ + τ_0max), dg τ := by
    rw [← Icc_union_Ioi_eq_Ici (by linarith : 0 ≤ t + δ + τ_0max), setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Icc _ _) (h2 : _ ∈ Ioi _) ↦ not_le_of_gt h2 h1.2)
      measurableSet_Ioi (hdg.mono_set Icc_subset_Ici_self) (hdg.mono_set (Ioi_subset_Ici
      (by linarith))), h_tail, add_zero, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hsub 0 (t + δ) le_rfl (by linarith)
        (by linarith)) (hsub (t + δ) (t + δ + τ_0max) (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hsub 0 t le_rfl ht (by linarith))
        (hsub t (t + δ) ht (by linarith) (by linarith))]
  have h_p3 : (∫ τ in t..(t + δ), dg τ) ≤ 2 * M_u * δ :=
    (h_ico t (t + δ) ht (by linarith) (by linarith)).trans_eq (by ring)
  have h_p12 : (∫ τ in 0..t, dg τ) ≤ 2 * M_u * δ + E_μ * (∫ s₀ in 0..t, |b_ex (s₀ + δ) -
      b_ex s₀|) + T_1 * (M_b * E_μ * T_1 * K_μw * L_x) * δ := by
    rcases le_or_gt t δ with htd | hdt
    · have hint0 : 0 ≤ ∫ s₀ in 0..t, |b_ex (s₀ + δ) - b_ex s₀| :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
      have h0t : (∫ τ in 0..t, dg τ) ≤ 2 * M_u * δ := (h_ico 0 t le_rfl ht (by linarith)).trans
        (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left htd (by positivity))
      linarith [mul_nonneg hEμ hint0, show 0 ≤ T_1 * (M_b * E_μ * T_1 * K_μw * L_x) * δ by
        positivity]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hsub 0 δ le_rfl hδ (by linarith))
        (hsub δ t hδ hdt.le (by linarith))]
      have h_p1 : (∫ τ in 0..δ, dg τ) ≤ 2 * M_u * δ :=
        (h_ico 0 δ le_rfl hδ (by linarith)).trans_eq (by ring)
      have hb_iv : IntervalIntegrable (fun τ ↦ |b_ex (t + δ - τ) - b_ex (t - τ)|) volume δ t :=
        ((hb_cont.comp (continuous_sub_left _).continuousOn fun _ hτ ↦ ⟨by linarith [hτ.2],
          by linarith [hτ.1, htδ]⟩).sub (hb_cont.comp (continuous_sub_left _).continuousOn
          fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, hδ, ht]⟩)
          ).abs.intervalIntegrable_of_Icc hdt.le
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hdt.le (hsub δ t hδ hdt.le
        (by linarith)) ((hb_iv.const_mul E_μ).add (intervalIntegrable_const
          (c := M_b * E_μ * T_1 * K_μw * L_x * δ))) fun τ hτ ↦ by
        have h1 : t - τ ∈ Ioc 0 T_1 := ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, hδ, ht]⟩
        have h2 : t + δ - τ ∈ Ioc 0 T_1 := ⟨by linarith [hτ.2, hδ], by linarith [hτ.1, htδ]⟩
        have hsh : (∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ))) =
            ∫ s in (t + δ - τ)..(t + δ),
              deathRate g μ_M ρ ν τ_star μ_B (x (s - δ)) (s - (t + δ - τ)) := by
          have h := (intervalIntegral.integral_comp_sub_right (fun s ↦ deathRate g μ_M ρ ν τ_star
            μ_B (x s) (s - (t - τ))) δ (a := t + δ - τ) (b := t + δ)).symm
          rw [show t + δ - τ - δ = t - τ by ring, show t + δ - δ = t by ring] at h
          exact h.trans (intervalIntegral.integral_congr fun s _ ↦ congrArg _ (by ring))
        have hu2 := renewalCohort_eq_exp hsol hμBc h2 ⟨by linarith [hτ.1, hδ], htδ⟩
        have hu1 := renewalCohort_eq_exp hsol hμBc h1 ⟨by linarith [hτ.1, hδ], htI.2⟩
        rw [sub_sub_cancel] at hu1 hu2; dsimp [dg]; rw [hu2, hu1, hsh, ← hb_eq _ h2, ← hb_eq _ h1]
        have ha s (hs : s ∈ Icc (t + δ - τ) (t + δ)) : s - (t + δ - τ) ∈ Icc 0
            (maxAge τ_0max T_1) := ⟨sub_nonneg.mpr hs.1, by rw [maxAge_apply]; linarith [hs.2,
            htδ, hτ0, h2.1]⟩
        exact (abs_death_exp_sub_le T_1 (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν) (τ_star := τ_star)
          (c₁ := b_ex (t + δ - τ)) (c₂ := b_ex (t - τ)) (dw := L_x * δ) (dα := 0)
          (by linarith [hτ.1, hδ]) le_rfl (by linarith [h2.1, htδ]) hR (by positivity) le_rfl
          (hb_bdd _ ⟨h1.1.le, h1.2⟩) hμ (hx_cont.mono (Icc_subset_Icc h2.1.le htδ)) (by fun_prop)
          (hx_cont.comp (continuous_sub_right _).continuousOn fun _ hs ↦
            ⟨by linarith [hs.1, hτ.2], by linarith [hs.2]⟩) (by fun_prop)
          (fun s hs ↦ ⟨hx_bdd s ⟨h2.1.le.trans hs.1, hs.2.trans htδ⟩, ha s hs⟩)
          (fun s hs ↦ ⟨hx_bdd (s - δ) ⟨by linarith [hs.1, hτ.2], by linarith [hs.2]⟩, ha s hs⟩)
          fun s hs ↦ ⟨(hx_lip s ⟨h2.1.le.trans hs.1, hs.2.trans htδ⟩ (s - δ)
            ⟨by linarith [hs.1, hτ.2], by linarith [hs.2]⟩).trans_eq
            (by rw [sub_sub_cancel, abs_of_nonneg hδ]), by simp⟩).trans_eq
          (by dsimp [E_μ, M_μ, K_μw]; ring)
      have hc := intervalIntegral.integral_comp_sub_left
        (fun s₀ ↦ |b_ex (s₀ + δ) - b_ex s₀|) t (a := δ) (b := t); rw [sub_self] at hc
      rw [intervalIntegral.integral_add (hb_iv.const_mul E_μ) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        show (fun τ ↦ |b_ex (t + δ - τ) - b_ex (t - τ)|) = (fun s₀ ↦ |b_ex (t - s₀ + δ) -
          b_ex (t - s₀)|) by ext; ring_nf, hc] at hmono
      have hbi : IntervalIntegrable (fun s₀ ↦ |b_ex (s₀ + δ) - b_ex s₀|) volume 0 t :=
        ((hb_cont.comp (continuous_add_const δ).continuousOn fun _ hs ↦ ⟨by linarith [hs.1],
          by linarith [hs.2, htδ]⟩).sub (hb_cont.mono (Icc_subset_Icc_right htI.2))
          ).abs.intervalIntegrable_of_Icc ht
      have h_p2 : (∫ τ in δ..t, dg τ) ≤ E_μ * (∫ s₀ in 0..t, |b_ex (s₀ + δ) - b_ex s₀|) +
          T_1 * (M_b * E_μ * T_1 * K_μw * L_x) * δ := (hmono.trans (add_le_add
        (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl
          (sub_nonneg.mpr hdt.le) (sub_le_self t hδ) (ae_of_all _ fun _ ↦ abs_nonneg _) hbi) hEμ)
        (mul_le_mul_of_nonneg_right (by linarith [htδ] : t - δ ≤ T_1) (by positivity)))).trans_eq
        (by ring)
      linarith
  have h_p4 : (∫ τ in (t + δ)..(t + δ + τ_0max), dg τ) ≤ (E_μ * (τ_0max * L_u0 +
      2 * (P_u0.card : ℝ) * M_u0) + τ_0max * (M_u0 * E_μ * (M_μ + T_1 * K_μτ))) * δ := by
    have hu0_iv : IntervalIntegrable u₀ volume 0 (τ_0max + δ) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ0).mpr (hu₀_smooth.integrableOn hτ0)
        ).trans (((continuousOn_const (c := (0 : ℝ))).intervalIntegrable_of_Icc
          (by linarith : τ_0max ≤ τ_0max + δ)).congr_uIoo fun σ hσ ↦ by
          rw [uIoo_of_le (by linarith)] at hσ; exact (hu₀_supp σ hσ.1).symm)
    have hu0_s : IntervalIntegrable (fun σ ↦ u₀ (σ + δ)) volume 0 τ_0max := by
      have h := (hu0_iv.mono_set (by rw [uIcc_of_le (by linarith : δ ≤ τ_0max + δ),
        uIcc_of_le (by linarith : 0 ≤ τ_0max + δ)]; exact Icc_subset_Icc hδ le_rfl)
        ).comp_add_right δ
      rw [sub_self, add_sub_cancel_right] at h; exact h
    have hu0_0 := hu0_iv.mono_set (by
      rw [uIcc_of_le hτ0, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))
    have hdg_cv : IntervalIntegrable (fun σ ↦ dg (t + δ + σ)) volume 0 τ_0max := by
      simpa using (hsub (t + δ) (t + δ + τ_0max) (by linarith) (by linarith) le_rfl
        ).comp_add_left (t + δ)
    have hmono := intervalIntegral.integral_mono_on hτ0 hdg_cv (((hu0_0.sub hu0_s).abs.const_mul
      E_μ).add (intervalIntegrable_const (c := M_u0 * E_μ * (M_μ + T_1 * K_μτ) * δ)))
      fun σ hσ ↦ by
      have hsc := abs_initialCohort_sub_le (r := r) (a := a) (s := s) (b := b) (k := k) (ζ := ζ)
        (τ_0max := τ_0max) (σ₁ := σ) (σ₂ := σ + δ) hR ht (by linarith) htδ hσ.1
        (by linarith [hσ.1, hδ]) (by rw [maxAge_apply]; linarith [hσ.2, htδ])
        (by rw [maxAge_apply]; linarith [hσ.2, htδ]) hμ hx_cont hx_bdd ((le_or_gt (σ + δ)
        τ_0max).elim (fun h ↦ hu0_bdd _ ⟨by linarith [hσ.1, hδ], h⟩) fun h ↦ by
          rw [hu₀_supp _ h, abs_zero]; exact hMu0) hsol
      rw [show t + (σ + δ) = t + δ + σ by ring, show σ - (σ + δ) = -δ by ring, abs_neg,
        abs_of_nonneg hδ, add_sub_cancel_left] at hsc; exact hsc.trans_eq (by
          dsimp [dg, E_μ, M_μ, K_μτ]; ring)
    have hsh := integral_abs_shift_le_of_piecewise hτ0 hδ hLu0 hMu0 hu0_iv (fun σ hσ ↦
      (le_or_gt σ τ_0max).elim (fun h ↦ hu0_bdd σ ⟨hσ.1, h⟩) fun h ↦ by
        rw [hu₀_supp σ h, abs_zero]; exact hMu0) fun u₁ hu₁ u₂ hu₂ huv hno ↦ by
      rcases lt_trichotomy u₂ τ_0max with h2l | rfl | h2g
      · exact hu0_lip u₁ ⟨hu₁.1, huv.trans h2l.le⟩ u₂ ⟨hu₁.1.trans huv, h2l.le⟩ huv hno
      · exact False.elim (hno u₂ hτPu0 ⟨huv, le_rfl⟩)
      · have h1g : τ_0max < u₁ := lt_of_le_of_ne (le_of_not_gt fun hc ↦ hno τ_0max hτPu0
          ⟨hc.le, h2g.le⟩) fun h ↦ hno τ_0max hτPu0 ⟨h ▸ le_rfl, h2g.le⟩
        rw [hu₀_supp u₁ h1g, hu₀_supp u₂ h2g, sub_self, abs_zero]; positivity
    rw [intervalIntegral.integral_add ((hu0_0.sub hu0_s).abs.const_mul E_μ)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_congr fun σ _ ↦ abs_sub_comm (u₀ σ) (u₀ (σ + δ))] at hmono
    rw [show (∫ τ in (t + δ)..(t + δ + τ_0max), dg τ) = ∫ σ in 0..τ_0max, dg (t + δ + σ) by simp]
    exact (hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hsh hEμ) le_rfl)).trans_eq (by ring)
  rw [hsplit]; exact (add_le_add (add_le_add h_p12 h_p3) h_p4).trans_eq (by dsimp [C_u]; ring)

private lemma renewal_lip_of_shift_bound {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max R_sol B₀
    L_x E_μ C_u : ℝ} {B_tilde μ_B u₀ x b_ex : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 ≤ T_1)
    (hτ0 : 0 ≤ τ_0max) (hB₀ : 0 ≤ B₀) (hLx : 0 ≤ L_x) (_hEμ : 0 ≤ E_μ) (hCu : 0 ≤ C_u)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hB_bdd : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) (hR_bds : ∀ t ∈ Icc 0 T_1,
      |x t| ≤ R_sol ∧ |u t 0| ≤ R_sol ∧ (∫ τ in Ici 0, |u t τ|) ≤ R_sol)
    (hx_lip : ∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1, |x t₁ - x t₂| ≤ L_x * |t₁ - t₂|)
    (hb_cont : ContinuousOn b_ex (Icc 0 T_1)) (hb_eq : ∀ t ∈ Ioc 0 T_1, b_ex t = u t 0)
    (hb0 : b_ex 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    (hu_sh : ∀ {t δ : ℝ}, 0 ≤ t → 0 ≤ δ → t + δ ≤ T_1 → ∫ τ in Ici 0, |u (t + δ) τ - u t τ| ≤
      E_μ * (∫ s₀ in 0..t, |b_ex (s₀ + δ) - b_ex s₀|) + C_u * δ) :
    ∃ L_b : ℝ, 0 ≤ L_b ∧
      ∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1, |b_ex t₁ - b_ex t₂| ≤ L_b * |t₁ - t₂| := by
  set τ_max := maxAge τ_0max T_1; let br := birthRate k ζ ν τ_star B_tilde
  have hmax_nn : 0 ≤ τ_max := by dsimp [τ_max]; rw [maxAge_apply]; linarith
  have hb_int {v : ℝ} (hv : v ∈ Icc 0 T_1) : b_ex v = ∫ τ in Ici 0, br (x v) τ * u v τ :=
    (eq_or_lt_of_le hv.1).elim (fun h ↦ h ▸ hb0.trans (setIntegral_congr_fun measurableSet_Ici
      fun τ hτ ↦ by rw [hsol.prey_init, hsol.predator_init hτ]))
      fun h ↦ (hb_eq v ⟨h, hv.2⟩).trans (hsol.renewal_boundary ⟨h, hv.2⟩)
  let B_max := |k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))
  let L_B := |k| + B₀ * |ζ| * Real.exp (|ζ| * R_sol); let K_b := max (B_max * E_μ) 1
  let C_b := L_B * L_x * R_sol + B_max * C_u; let L_b := C_b * Real.exp (K_b * T_1)
  have hKb : 0 < K_b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR : 0 ≤ R_sol := (abs_nonneg _).trans (hR_bds 0 ⟨le_rfl, hT⟩).1
  have hsp v (hv : v ∈ Icc 0 T_1) τ (hτ : τ_max < τ) : u v τ = 0 :=
    predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp hv (by
      rw [maxAge_apply] at *; dsimp [τ_max] at hτ; rw [maxAge_apply] at hτ; linarith [hv.2])
  refine ⟨L_b, by positivity, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  wlog h : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm (b_ex t₁), abs_sub_comm t₁]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge h)
  set δ := t₂ - t₁; have hδ : 0 ≤ δ := sub_nonneg.mpr h
  let w s := |b_ex (s + δ) - b_ex s|
  have hwc : ContinuousOn w (Icc 0 (T_1 - δ)) := ((hb_cont.comp (continuous_add_const δ
    ).continuousOn fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub
    (hb_cont.mono (Icc_subset_Icc_right (by linarith)))).abs
  have hvolt s (hs : s ∈ Icc 0 (T_1 - δ)) : w s ≤ K_b * (∫ s₀ in 0..s, w s₀) + C_b * δ := by
    have hsI : s ∈ Icc 0 T_1 := ⟨hs.1, by linarith [hs.2]⟩
    have hsδI : s + δ ∈ Icc 0 T_1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hbr := abs_birth_integral_diff_le (k := k) (ζ := ζ) (ν := ν) (τ_star := τ_star)
      hmax_nn hB₀ hB_smooth hB_bdd (hR_bds _ hsδI).1 (hR_bds _ hsI).1 (hsol.integrableOn hsδI)
      (hsol.integrableOn hsI) (hsp _ hsδI) (hsp _ hsI)
    rw [← hb_int hsδI, ← hb_int hsI] at hbr
    have h1 : L_B * |x (s + δ) - x s| * (∫ τ in Ici 0, |u (s + δ) τ|) ≤ L_B * L_x * R_sol * δ :=
      (mul_le_mul (mul_le_mul_of_nonneg_left ((hx_lip _ hsδI _ hsI).trans_eq (by
        rw [add_sub_cancel_left, abs_of_nonneg hδ])) (by positivity)) (hR_bds _ hsδI).2.2
        (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : B_max * ∫ τ in Ici 0, |u (s + δ) τ - u s τ| ≤
        K_b * (∫ s₀ in 0..s, w s₀) + B_max * C_u * δ :=
      (mul_le_mul_of_nonneg_left (hu_sh hs.1 hδ (by linarith [hs.2])) (by positivity)).trans (by
        rw [mul_add, ← mul_assoc]; exact (add_le_add (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _))
          le_rfl).trans_eq (by dsimp [w]; ring))
    exact hbr.trans ((add_le_add h1 h2).trans_eq (by dsimp [C_b]; ring))
  have hb := (volterra_gronwall_le (by linarith [ht₁.1, ht₂.2]) hKb (by positivity) hwc hvolt t₁
    ⟨ht₁.1, by linarith [ht₂.2]⟩).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith : T_1 - δ ≤ T_1) hKb.le)) (by positivity))
  simpa [w, δ, add_sub_cancel, abs_sub_comm (b_ex t₁), abs_of_nonpos (sub_nonpos.mpr h)]
    using hb.trans_eq (by dsimp [L_b]; ring)

/-! ## Global Time-Lipschitz and Uniform Spatial Piecewise-Lipschitz Regularity -/

/-- Global time-Lipschitz regularity of prey `x`, renewal boundary `b_ex`, predator `L¹` profile
`u t`, and `preyRhs` on `[0, T_1]` for any `IsCharacteristicSolution`. -/
theorem lipschitz_renewal_and_l1_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ (R_sol M_u L_x L_b L_u L_f1 : ℝ),
      0 ≤ R_sol ∧ 0 ≤ M_u ∧ 0 ≤ L_x ∧ 0 ≤ L_b ∧ 0 ≤ L_u ∧ 0 ≤ L_f1 ∧
      (∀ t ∈ Icc 0 T_1, |x t| ≤ R_sol ∧ (∫ τ in Ici 0, |u t τ|) ≤ R_sol ∧
        ∀ τ ≥ 0, |u t τ| ≤ M_u) ∧
      (∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1, |x t₁ - x t₂| ≤ L_x * |t₁ - t₂|) ∧
      (∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1,
        |(if t₁ = 0 then ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ else u t₁ 0) -
         (if t₂ = 0 then ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ else u t₂ 0)| ≤
          L_b * |t₁ - t₂|) ∧
      (∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1, (∫ τ in Ici 0, |u t₁ τ - u t₂ τ|) ≤ L_u * |t₁ - t₂|) ∧
      (∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1,
        |preyRhs r a s b τ_star (x t₁) (u t₁) - preyRhs r a s b τ_star (x t₂) (u t₂)| ≤
          L_f1 * |t₁ - t₂|) := by
  set τ_max := maxAge τ_0max T_1; let br := birthRate k ζ ν τ_star B_tilde
  have hmax_nn : 0 ≤ τ_max := by dsimp [τ_max]; rw [maxAge_apply]; linarith
  obtain ⟨R_sol, B₀, hR, hB₀, hB_bdd, hR_bds, hb_Ioc, hb_tend⟩ :=
    exact_b_continuity_and_bounds hT hτ_star hτ0 hu₀_smooth hu₀_supp hB_smooth hμB_cont hsol
  obtain ⟨M_u0, L_u0, P_u0, hMu0, hLu0, _, hτPu0, _, hu0_bdd, hu0_lip⟩ :=
    hu₀_smooth.exists_jumpSet_lipschitz hτ0
  obtain ⟨_, _, _, hμ⟩ :=
    continuousOn_muB_and_phi_bounds (ν := ν) (τ_star := τ_star) hmax_nn hμB_cont hμB_smooth
  let b_ex t := if t = 0 then ∫ τ in Ici 0, br x₀ τ * u₀ τ else u t 0
  have hb_eq t (ht : t ∈ Ioc 0 T_1) : b_ex t = u t 0 := ite_eq_right ht.1.ne'
  have hb0 : b_ex 0 = ∫ τ in Ici 0, br x₀ τ * u₀ τ := ite_eq_left rfl
  have hb_cont : ContinuousOn b_ex (Icc 0 T_1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, hb0]
      exact hb_tend.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hs ↦
        (ite_eq_right hs.ne').symm))
    · exact ((hb_Ioc t ⟨htp, ht.2⟩).congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall hb_eq)) (hb_eq t ⟨htp, ht.2⟩)).mono_of_mem_nhdsWithin (by
        rw [show Ioc 0 T_1 = Icc 0 T_1 ∩ Ioi 0 by ext; grind]
        exact inter_mem_nhdsWithin _ (Ioi_mem_nhds htp))
  obtain ⟨M_br, hMbr⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  let L_x := R_sol * (|r| + |a| * R_sol + (|s| + |b|) * R_sol); have hLx : 0 ≤ L_x := by positivity
  have hx_lip :=
    lipschitz_prey_of_bound hR hτ_star hsol fun t ht ↦ ⟨(hR_bds t ht).1, (hR_bds t ht).2.2⟩
  obtain ⟨E_μ, M_u, C_u, hEμ, hMu, hCu, hu_bdd, hu_sh⟩ := predator_shift_bound_of_sol hT hτ0 hMu0
    hLu0 hLx (le_max_right M_br 0) hR hτPu0 hu₀_smooth hu₀_supp hu0_bdd hu0_lip hμ hx_cont
    (fun t ht ↦ (hR_bds t ht).1) hx_lip hb_cont hb_eq
    (fun t ht ↦ (Real.norm_eq_abs _ ▸ hMbr t ht).trans (le_max_left _ _)) hsol
  obtain ⟨L_b, hLb, hb_lip⟩ := renewal_lip_of_shift_bound hT.le hτ0 hB₀ hLx hEμ hCu hu₀_supp
    hB_smooth hB_bdd hμB_cont hR_bds hx_lip hb_cont hb_eq hb0 hsol hu_sh
  let L_u := E_μ * T_1 * L_b + C_u
  have hu_lip : ∀ t₁ ∈ Icc 0 T_1, ∀ t₂ ∈ Icc 0 T_1,
      (∫ τ in Ici 0, |u t₁ τ - u t₂ τ|) ≤ L_u * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [abs_sub_comm t₁]; exact (setIntegral_congr_fun measurableSet_Ici fun τ _ ↦
        abs_sub_comm (u t₁ τ) (u t₂ τ)) ▸ this t₂ ht₂ t₁ ht₁ (le_of_not_ge h12)
    have hm := intervalIntegral.integral_mono_on ht₁.1 (((hb_cont.comp (continuous_add_const
      (t₂ - t₁)).continuousOn fun _ hs ↦ ⟨by linarith [hs.1, h12], by linarith [hs.2, ht₂.2]⟩
      ).sub (hb_cont.mono (Icc_subset_Icc_right ht₁.2))).abs.intervalIntegrable_of_Icc ht₁.1)
      (intervalIntegrable_const (μ := volume) (c := L_b * (t₂ - t₁))) fun _ hs ↦
        (hb_lip _ ⟨by linarith [hs.1, h12], by linarith [hs.2, ht₂.2]⟩ _
          ⟨hs.1, hs.2.trans ht₁.2⟩).trans_eq (by
          rw [add_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr h12)])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    have h := hu_sh ht₁.1 (sub_nonneg.mpr h12) (by linarith [ht₂.2]); rw [add_sub_cancel] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
    have h1 : E_μ * ∫ s₀ in 0..t₁, |b_ex (s₀ + (t₂ - t₁)) - b_ex s₀| ≤
        E_μ * T_1 * L_b * (t₂ - t₁) := ((mul_le_mul_of_nonneg_left hm hEμ).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₁.2
        (mul_nonneg hLb (sub_nonneg.mpr h12))) hEμ)).trans_eq (by ring)
    exact (setIntegral_congr_fun measurableSet_Ici fun τ _ ↦
      abs_sub_comm (u t₁ τ) (u t₂ τ)).symm ▸ (h.trans (add_le_add h1 le_rfl)).trans_eq
        (by dsimp [L_u]; ring)
  let L_f1 := (|r| + 4 * |a| * R_sol + 2 * max |s| |b| * R_sol) * L_x +
    2 * max |s| |b| * R_sol * L_u
  refine ⟨R_sol, M_u, L_x, L_b, L_u, L_f1, hR, hMu, hLx, hLb, by positivity, by positivity,
    fun t ht ↦ ⟨(hR_bds t ht).1, (hR_bds t ht).2.2, hu_bdd t ht⟩, hx_lip, hb_lip, hu_lip,
    fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hz_eq {t : ℝ} (ht : t ∈ Icc 0 T_1) :
      rhsF1 r a s b τ_star τ_max (exactStateLp τ_max (x t) (u t)) =
        preyRhs r a s b τ_star (x t) (u t) :=
    (rhsF1_eq_preyRhs_of_ae_eq (r := r) (a := a) (s := s) (b := b) (τ_max := τ_max) hτ_star
      (fun τ hτ ↦ predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp ht (by
        dsimp [τ_max] at hτ; rw [maxAge_apply] at *; linarith [ht.2]))
      (exactStateLp_snd_coe_ae (x t) ((hsol.integrableOn ht).mono_set Icc_subset_Ici_self))
    ).trans (by rw [exactStateLp_fst])
  have hsnd : ‖(exactStateLp τ_max (x t₁) (u t₁)).snd -
      (exactStateLp τ_max (x t₂) (u t₂)).snd‖ ≤ L_u * |t₁ - t₂| := by
    rw [norm_ageLpSpace_sub_eq, integral_congr_ae (by
      filter_upwards [exactStateLp_snd_coe_ae (x t₁) ((hsol.integrableOn ht₁).mono_set
        Icc_subset_Ici_self), exactStateLp_snd_coe_ae (x t₂) ((hsol.integrableOn ht₂).mono_set
        Icc_subset_Ici_self)] with τ h₁ h₂; rw [h₁, h₂])]
    exact (setIntegral_mono_set ((hsol.integrableOn ht₁).sub (hsol.integrableOn ht₂)).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall Icc_subset_Ici_self)
      ).trans (hu_lip t₁ ht₁ t₂ ht₂)
  have hz_bd {t : ℝ} (ht : t ∈ Icc 0 T_1) : ‖exactStateLp τ_max (x t) (u t)‖ ≤ 2 * R_sol :=
    (norm_exactStateLp_le (hsol.integrableOn ht)).trans (by linarith [(hR_bds t ht).1,
      (hR_bds t ht).2.2])
  rw [← hz_eq ht₁, ← hz_eq ht₂]
  have hrf := abs_rhsF1_sub_le r a s b τ_star τ_max (hz_bd ht₁) (hz_bd ht₂)
  rw [exactStateLp_fst, exactStateLp_fst] at hrf
  exact hrf.trans ((add_le_add (mul_le_mul_of_nonneg_right (hx_lip t₁ ht₁ t₂ ht₂) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (hx_lip t₁ ht₁ t₂ ht₂) hsnd) (by positivity))).trans_eq
    (by dsimp [L_f1]; ring))

/-- Uniform spatial piecewise-Lipschitz regularity and boundedness of `τ ↦ u t τ` and
`τ ↦ birthRate ... (x t) τ * u t τ` across `t ∈ [0, T_1]`. -/
theorem spatial_piecewise_lipschitz_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_smooth : IsPiecewiseSmoothOn B_tilde 0 (maxAge τ_0max T_1))
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hμB_smooth : IsPiecewiseSmoothOn μ_B 0 (maxAge τ_0max T_1))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ (M_u M_bu L_uτ L_buτ : ℝ) (N_Pu N_Pbu : ℕ),
      0 ≤ M_u ∧ 0 ≤ M_bu ∧ 0 ≤ L_uτ ∧ 0 ≤ L_buτ ∧
      ∀ t ∈ Icc 0 T_1, ∃ Pu Pbu : Finset ℝ, Pu.card ≤ N_Pu ∧ Pbu.card ≤ N_Pbu ∧
        IntervalIntegrable (u t) volume 0 (maxAge τ_0max T_1) ∧
        IntervalIntegrable (fun τ ↦ birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ)
          volume 0 (maxAge τ_0max T_1) ∧ (∀ τ ∈ Icc 0 (maxAge τ_0max T_1),
          |u t τ| ≤ M_u ∧ |birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ| ≤ M_bu) ∧
        (∀ τ₁ ∈ Icc 0 (maxAge τ_0max T_1), ∀ τ₂ ∈ Icc 0 (maxAge τ_0max T_1), τ₁ ≤ τ₂ →
          (∀ p ∈ Pu, p ∉ Icc τ₁ τ₂) → |u t τ₁ - u t τ₂| ≤ L_uτ * |τ₁ - τ₂|) ∧
        (∀ τ₁ ∈ Icc 0 (maxAge τ_0max T_1), ∀ τ₂ ∈ Icc 0 (maxAge τ_0max T_1), τ₁ ≤ τ₂ →
          (∀ p ∈ Pbu, p ∉ Icc τ₁ τ₂) → |birthRate k ζ ν τ_star B_tilde (x t) τ₁ * u t τ₁ -
            birthRate k ζ ν τ_star B_tilde (x t) τ₂ * u t τ₂| ≤ L_buτ * |τ₁ - τ₂|) := by
  classical
  set τ_max := maxAge τ_0max T_1; let br := birthRate k ζ ν τ_star B_tilde
  have hmax_nn : 0 ≤ τ_max := by dsimp [τ_max]; rw [maxAge_apply]; linarith
  obtain ⟨R_sol, M_u, _, L_b, _, _, hR, hMu, _, hLb, _, _, hR_bds, _, hb_lip, _, _⟩ :=
    lipschitz_renewal_and_l1_of_isCharacteristicSolution hT hτ_star hτ0 hu₀_smooth hu₀_supp
      hB_smooth hμB_cont hμB_smooth hsol
  obtain ⟨B₀, L_Bt, P_B, hB₀, _, _, _, _, hB_bdd, hB_lip⟩ :=
    hB_smooth.exists_jumpSet_lipschitz hmax_nn
  obtain ⟨M_u0, L_u0, P_u0, _, _, h0Pu0, hτPu0, _, hu0_bdd, hu0_lip⟩ :=
    hu₀_smooth.exists_jumpSet_lipschitz hτ0
  obtain ⟨M_μB, L_μB, L_φ, hμ⟩ :=
    continuousOn_muB_and_phi_bounds (ν := ν) (τ_star := τ_star) hmax_nn hμB_cont hμB_smooth
  have ⟨_, _, _, _, _, _, hφ_lip⟩ := hμ
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  let M_μ := |g| * R_sol + M_μB + |μ_M| * Real.exp (|ρ| * R_sol); let E_μ := Real.exp (M_μ * T_1)
  let K_μτ := |g| * R_sol * L_φ + L_μB; let B_max := |k| * R_sol + B₀ * (1 + Real.exp (|ζ| * R_sol))
  let C_ren := E_μ * L_b + M_u * E_μ * (M_μ + T_1 * K_μτ)
  let C_init := E_μ * L_u0 + M_u0 * E_μ * (T_1 * K_μτ); let L_uτ := max C_ren C_init
  let L_Bτ := |k| * R_sol * L_φ + L_Bt * (1 + Real.exp (|ζ| * R_sol))
  have hBmax : 0 ≤ B_max := by dsimp [B_max]; positivity
  have hLuτ : 0 ≤ L_uτ := (by dsimp [C_ren]; positivity : 0 ≤ C_ren).trans (le_max_left _ _)
  refine ⟨M_u, B_max * M_u, L_uτ, B_max * L_uτ + L_Bτ * M_u, 2 + P_u0.card,
    2 + P_u0.card + P_B.card, hMu, mul_nonneg hBmax hMu, hLuτ,
    add_nonneg (mul_nonneg hBmax hLuτ) (mul_nonneg (by dsimp [L_Bτ]; positivity) hMu),
    fun t ht ↦ ?_⟩
  let Pu : Finset ℝ := ({0, τ_max} : Finset ℝ) ∪ P_u0.image (fun σ ↦ t + σ)
  have hPu_c : Pu.card ≤ 2 + P_u0.card := (Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_insert_le _ _).trans (by norm_num)) Finset.card_image_le)
  have h_u_pw : ∀ τ₁ ∈ Icc 0 τ_max, ∀ τ₂ ∈ Icc 0 τ_max, τ₁ ≤ τ₂ →
      (∀ p ∈ Pu, p ∉ Icc τ₁ τ₂) → |u t τ₁ - u t τ₂| ≤ L_uτ * |τ₁ - τ₂| :=
    fun τ₁ hτ₁ τ₂ hτ₂ h12 hp ↦ by
    have hmx : maxAge τ_0max t ∈ Pu := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨τ_0max, hτPu0, by rw [maxAge_apply, add_comm]⟩)
    rw [show |τ₁ - τ₂| = τ₂ - τ₁ by rw [abs_of_nonpos (sub_nonpos.mpr h12)]; ring]
    rcases lt_or_ge τ₂ t with h_ren | h_ge_t
    · have ht0₁ : t - τ₁ ∈ Ioc 0 T_1 := ⟨by linarith, (sub_le_self t hτ₁.1).trans ht.2⟩
      have ht0₂ : t - τ₂ ∈ Ioc 0 T_1 := ⟨sub_pos.mpr h_ren, (sub_le_self t hτ₂.1).trans ht.2⟩
      have hb12 : |u (t - τ₂) 0 - u (t - τ₁) 0| ≤ L_b * (τ₂ - τ₁) := by
        have h := hb_lip _ ⟨ht0₂.1.le, ht0₂.2⟩ _ ⟨ht0₁.1.le, ht0₁.2⟩
        rw [ite_eq_right ht0₂.1.ne', ite_eq_right ht0₁.1.ne'] at h; exact h.trans_eq
          (by rw [show t - τ₂ - (t - τ₁) = -(τ₂ - τ₁) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr h12)])
      have hsub {τ : ℝ} : (∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s)
          (s - (t - τ))) = ∫ y in 0..τ, deathRate g μ_M ρ ν τ_star μ_B (x (t - y)) (τ - y) := by
        have h := (intervalIntegral.integral_comp_sub_left (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B
          (x s) (s - (t - τ))) t (a := 0) (b := τ)).symm
        rw [sub_zero] at h
        exact h.trans (intervalIntegral.integral_congr fun y _ ↦ congrArg _ (by ring))
      have hu1 := renewalCohort_eq_exp hsol hμB_cont ht0₁ ⟨sub_le_self t hτ₁.1, ht.2⟩
      have hu2 := renewalCohort_eq_exp hsol hμB_cont ht0₂ ⟨sub_le_self t hτ₂.1, ht.2⟩
      rw [sub_sub_cancel] at hu1 hu2; rw [hu1, hu2, hsub, hsub, abs_sub_comm]
      exact ((abs_death_exp_sub_le T_1 (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν) (τ_star := τ_star)
        (c₁ := u (t - τ₂) 0) (c₂ := u (t - τ₁) 0) (dw := 0) (dα := τ₂ - τ₁) hτ₁.1 h12
        (by linarith [h_ren, ht.2]) hR le_rfl (sub_nonneg.mpr h12) ((hR_bds _ ⟨ht0₁.1.le,
        ht0₁.2⟩).2.2 0 le_rfl) hμ (hx_cont.comp (continuous_sub_left t).continuousOn fun _ hy ↦
        ⟨by linarith [hy.2, ht0₂.1], by linarith [hy.1, ht.2]⟩) (by fun_prop) (hx_cont.comp
        (continuous_sub_left t).continuousOn fun _ hy ↦ ⟨by linarith [hy.2, ht0₁.1],
        by linarith [hy.1, ht.2]⟩) (by fun_prop) (fun y hy ↦ ⟨(hR_bds _ ⟨by linarith [hy.2,
        ht0₂.1], by linarith [hy.1, ht.2]⟩).1, sub_nonneg.mpr hy.2, by linarith [hy.1, hτ₂.2]⟩)
        (fun y hy ↦ ⟨(hR_bds _ ⟨by linarith [hy.2, ht0₁.1], by linarith [hy.1, ht.2]⟩).1,
        sub_nonneg.mpr hy.2, by linarith [hy.1, hτ₁.2]⟩) fun y _ ↦ ⟨by simp, by
        rw [show τ₂ - y - (τ₁ - y) = τ₂ - τ₁ by ring, abs_of_nonneg (sub_nonneg.mpr h12)]⟩).trans
        (add_le_add (mul_le_mul_of_nonneg_left hb12 (Real.exp_pos _).le) le_rfl)).trans
        ((by dsimp [C_ren, E_μ, M_μ, K_μτ]; ring : _ = C_ren * (τ₂ - τ₁)).trans_le
          (mul_le_mul_of_nonneg_right (le_max_left C_ren C_init) (sub_nonneg.mpr h12)))
    · have htm : t ∈ Pu := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, h0Pu0, by ring⟩)
      have hlt : t < τ₁ := lt_of_le_of_ne (le_of_not_gt fun hc ↦ hp t htm ⟨hc.le, h_ge_t⟩)
        fun h ↦ hp t htm ⟨h ▸ le_rfl, h_ge_t⟩
      rcases lt_or_ge τ₂ (maxAge τ_0max t) with h_init | h_ge_max
      · have hτ₀1 : τ₁ - t ∈ Icc 0 τ_0max := ⟨by linarith, by rw [maxAge_apply] at *; linarith⟩
        have hτ₀2 : τ₂ - t ∈ Icc 0 τ_0max := ⟨by linarith, by rw [maxAge_apply] at *; linarith⟩
        have hu0_12 : |u₀ (τ₁ - t) - u₀ (τ₂ - t)| ≤ L_u0 * (τ₂ - τ₁) := (hu0_lip _ hτ₀1 _ hτ₀2
          (by linarith) fun p hpp hpI ↦ hp (t + p) (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨p, hpp, rfl⟩)) ⟨by linarith [hpI.1], by linarith [hpI.2]⟩
          ).trans_eq (by rw [show (τ₁ - t) - (τ₂ - t) = -(τ₂ - τ₁) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr h12)])
        have hsc := abs_initialCohort_sub_le (r := r) (a := a) (s := s) (b := b) (k := k) (ζ := ζ)
          (τ_0max := τ_0max) (σ₁ := τ₁ - t) (σ₂ := τ₂ - t) hR ht.1 le_rfl ht.2 hτ₀1.1 hτ₀2.1
          (by rw [maxAge_apply]; linarith [hτ₀1.2, ht.2])
          (by rw [maxAge_apply]; linarith [hτ₀2.2, ht.2]) hμ hx_cont (fun s hs ↦ (hR_bds s hs).1)
          (hu0_bdd _ hτ₀2) hsol
        rw [show t + (τ₁ - t) = τ₁ by ring, show t + (τ₂ - t) = τ₂ by ring, sub_self, mul_zero,
          zero_add, show (τ₁ - t) - (τ₂ - t) = -(τ₂ - τ₁) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr h12)] at hsc
        exact (hsc.trans (add_le_add (mul_le_mul_of_nonneg_left hu0_12 (Real.exp_pos _).le)
          le_rfl)).trans ((by dsimp [C_init, E_μ, M_μ, K_μτ]; ring : _ = C_init * (τ₂ - τ₁)
          ).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr h12)))
      · have hgt1 : maxAge τ_0max t < τ₁ := lt_of_le_of_ne (le_of_not_gt fun hc ↦ hp _ hmx
          ⟨hc.le, h_ge_max⟩) fun h ↦ hp _ hmx ⟨h ▸ le_rfl, h_ge_max⟩
        rw [maxAge_apply] at hgt1; rw [predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0 hu₀_supp ht
          (by rw [maxAge_apply]; linarith), predator_eq_zero_of_gt_maxAge hsol hμB_cont hτ0
          hu₀_supp ht (by rw [maxAge_apply]; linarith), sub_self, abs_zero]
        exact mul_nonneg hLuτ (sub_nonneg.mpr h12)
  refine ⟨Pu, Pu ∪ P_B, hPu_c, (Finset.card_union_le _ _).trans (add_le_add hPu_c le_rfl),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hmax_nn).mpr ((hsol.integrableOn ht).mono_set
      fun _ hx ↦ hx.1.le), (intervalIntegrable_iff_integrableOn_Ioc_of_le hmax_nn).mpr
      ((integrableOn_birthRate_Icc hmax_nn hB_smooth hB_bdd hB₀ (hR_bds t ht).1
        ((hsol.integrableOn ht).mono_set Icc_subset_Ici_self)).mono_set Ioc_subset_Icc_self),
    fun τ hτ ↦ ⟨(hR_bds t ht).2.2 τ hτ.1, by
      rw [abs_mul]; exact mul_le_mul ((birthRate_bound_lip hB₀).1 (hR_bds t ht).1 (hB_bdd τ hτ))
        ((hR_bds t ht).2.2 τ hτ.1) (abs_nonneg _) hBmax⟩, h_u_pw, fun τ₁ hτ₁ τ₂ hτ₂ h12 hp ↦ ?_⟩
  have hφ : |smoothAdultIndicator ν τ_star τ₁ - smoothAdultIndicator ν τ_star τ₂| ≤
      L_φ * |τ₁ - τ₂| := by
    have := smoothAdultIndicator_add_smoothJuvenileIndicator ν τ_star τ₁
    have := smoothAdultIndicator_add_smoothJuvenileIndicator ν τ_star τ₂
    rw [show smoothAdultIndicator ν τ_star τ₁ - smoothAdultIndicator ν τ_star τ₂ =
      smoothJuvenileIndicator ν τ_star τ₂ - smoothJuvenileIndicator ν τ_star τ₁ by linarith,
      abs_sub_comm]; exact hφ_lip τ₁ hτ₁ τ₂ hτ₂
  have hex : |1 - Real.exp (-ζ * x t)| ≤ 1 + Real.exp (|ζ| * R_sol) := (abs_sub 1 _).trans (by
    rw [abs_one, abs_of_pos (Real.exp_pos _)]
    exact add_le_add le_rfl (Real.exp_le_exp.mpr (exp_neg_mul_le (hR_bds t ht).1)))
  have h_br12 : |br (x t) τ₁ - br (x t) τ₂| ≤ L_Bτ * |τ₁ - τ₂| := by
    rw [show br (x t) τ₁ - br (x t) τ₂ = k * x t * (smoothAdultIndicator ν τ_star τ₁ -
      smoothAdultIndicator ν τ_star τ₂) + (B_tilde τ₁ - B_tilde τ₂) * (1 - Real.exp (-ζ * x t)) by
      dsimp [br]; rw [birthRate_apply, birthRate_apply]; ring]
    have ht1 : |k * x t * (smoothAdultIndicator ν τ_star τ₁ - smoothAdultIndicator ν τ_star τ₂)| ≤
        |k| * R_sol * L_φ * |τ₁ - τ₂| := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hR_bds t ht).1 (abs_nonneg k)) hφ
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(B_tilde τ₁ - B_tilde τ₂) * (1 - Real.exp (-ζ * x t))| ≤
        L_Bt * (1 + Real.exp (|ζ| * R_sol)) * |τ₁ - τ₂| := by
      rw [abs_mul]
      exact (mul_le_mul (hB_lip τ₁ hτ₁ τ₂ hτ₂ h12 fun p hpp ↦ hp p
        (Finset.mem_union_right _ hpp)) hex (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [L_Bτ]; ring))
  rw [show br (x t) τ₁ * u t τ₁ - br (x t) τ₂ * u t τ₂ = br (x t) τ₂ * (u t τ₁ - u t τ₂) +
    (br (x t) τ₁ - br (x t) τ₂) * u t τ₁ by ring]
  have hs1 : |br (x t) τ₂ * (u t τ₁ - u t τ₂)| ≤ B_max * L_uτ * |τ₁ - τ₂| := by
    rw [abs_mul]
    exact (mul_le_mul ((birthRate_bound_lip (k := k) (ζ := ζ) (ν := ν) (τ_star := τ_star) hB₀
      ).1 (hR_bds t ht).1 (hB_bdd τ₂ hτ₂)) (h_u_pw τ₁ hτ₁ τ₂ hτ₂ h12 fun p hpp ↦ hp p
      (Finset.mem_union_left _ hpp)) (abs_nonneg _) hBmax).trans_eq (by ring)
  have hs2 : |(br (x t) τ₁ - br (x t) τ₂) * u t τ₁| ≤ L_Bτ * M_u * |τ₁ - τ₂| := by
    rw [abs_mul]
    exact (mul_le_mul h_br12 ((hR_bds t ht).2.2 τ₁ hτ₁.1) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((add_le_add hs1 hs2).trans_eq (by ring))

end Papers.arxiv_2502_19748
