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

public import Papers.arxiv_2502_19748.BanachLipschitz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Characteristic Uniqueness via the `𝒴`-Space Functional and Grönwall Estimates

Appendix A.6 (Lemma A.6) of Luis Suarez, Maria K. Cameron, William F. Fagan, and Doron Levy,
*A predator-prey model with age-structured role reversal* (`arXiv:2502.19748v2`): the `𝒴`-space
functional `yNorm`, renewal-boundary IBP and differential Grönwall estimates, automatic `L¹` renewal
regularity, Volterra integral Grönwall lemma, and unconditional uniqueness
(`characteristicSolution_unique`, `lemma_unique`).
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ## The `𝒴`-Space Difference Functional (Appendix A.6) -/

/-- The `𝒴`-space difference functional between two `(x, u)` trajectories at time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def yNorm (x₁ : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (x₂ : ℝ → ℝ) (u₂ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  |x₁ t - x₂ t| + |u₁ t 0 - u₂ t 0| + ∫ τ in Ici 0, |u₁ t τ - u₂ t τ|
/-- Function-level unfolding of `yNorm`. -/
theorem yNorm_def : yNorm = fun (x₁ : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (x₂ : ℝ → ℝ) (u₂ : ℝ → ℝ → ℝ) t ↦
    |x₁ t - x₂ t| + |u₁ t 0 - u₂ t 0| + ∫ τ in Ici 0, |u₁ t τ - u₂ t τ| := by rfl
/-- Pointwise evaluation of `yNorm`. -/
@[simp] theorem yNorm_apply (x₁ : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (x₂ : ℝ → ℝ) (u₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    yNorm x₁ u₁ x₂ u₂ t =
      |x₁ t - x₂ t| + |u₁ t 0 - u₂ t 0| + ∫ τ in Ici 0, |u₁ t τ - u₂ t τ| := by rfl
/-- `yNorm` vanishes when comparing any trajectory `(x, u)` with itself. -/
theorem yNorm_self (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : yNorm x u x u t = 0 := by simp
/-- Symmetry of the `𝒴`-space difference functional `yNorm`. -/
theorem yNorm_comm (x₁ : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (x₂ : ℝ → ℝ) (u₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    yNorm x₁ u₁ x₂ u₂ t = yNorm x₂ u₂ x₁ u₁ t := by
  rw [yNorm_apply, yNorm_apply, abs_sub_comm (x₁ t), abs_sub_comm (u₁ t 0)]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ abs_sub_comm (u₁ t τ) _)
/-- Nonnegativity of `yNorm` at every time `t`. -/
theorem yNorm_nonneg (x₁ : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (x₂ : ℝ → ℝ) (u₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ yNorm x₁ u₁ x₂ u₂ t :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Reverse triangle bound bounding `yNorm` increments by the `𝒴`-norm of time increments. -/
theorem yNorm_sub_le (x₁ : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (x₂ : ℝ → ℝ) (u₂ : ℝ → ℝ → ℝ) {t s : ℝ}
    (hu₁t : IntegrableOn (u₁ t) (Ici 0) volume) (hu₂t : IntegrableOn (u₂ t) (Ici 0) volume)
    (hu₁s : IntegrableOn (u₁ s) (Ici 0) volume) (hu₂s : IntegrableOn (u₂ s) (Ici 0) volume) :
    yNorm x₁ u₁ x₂ u₂ s - yNorm x₁ u₁ x₂ u₂ t ≤
      |(x₁ s - x₂ s) - (x₁ t - x₂ t)| + |(u₁ s 0 - u₂ s 0) - (u₁ t 0 - u₂ t 0)| +
        ∫ τ in Ici 0, |(u₁ s τ - u₂ s τ) - (u₁ t τ - u₂ t τ)| := by
  rw [yNorm_apply, yNorm_apply]
  have hs : IntegrableOn (fun τ ↦ |u₁ s τ - u₂ s τ|) (Ici 0) volume := (hu₁s.sub hu₂s).norm
  have ht : IntegrableOn (fun τ ↦ |u₁ t τ - u₂ t τ|) (Ici 0) volume := (hu₁t.sub hu₂t).norm
  have hst : IntegrableOn (fun τ ↦ |(u₁ s τ - u₂ s τ) - (u₁ t τ - u₂ t τ)|) (Ici 0) volume :=
    ((hu₁s.sub hu₂s).sub (hu₁t.sub hu₂t)).norm
  have hu := (integral_sub hs ht).symm.trans_le (integral_mono_ae (hs.sub ht) hst
    (Filter.Eventually.of_forall fun _ ↦ abs_sub_abs_le_abs_sub _ _))
  linarith [abs_sub_abs_le_abs_sub (x₁ s - x₂ s) (x₁ t - x₂ t),
    abs_sub_abs_le_abs_sub (u₁ s 0 - u₂ s 0) (u₁ t 0 - u₂ t 0)]

/-! ## Renewal Boundary Integration by Parts & Differential Grönwall (Appendix A.6) -/

/-- Integration-by-parts identity rewriting `∫ τ in 0..τ_max, B τ * u_t τ` via the predator PDE
`u_t + u_τ = -μ u_val` when `u_val τ_max = 0`. -/
theorem integral_birth_timeDeriv_eq {τ_max : ℝ} {B u_val u_t u_τ B_τ μ : ℝ → ℝ}
    (hτ : 0 ≤ τ_max) (hB : ∀ τ ∈ Icc 0 τ_max, HasDerivAt B (B_τ τ) τ)
    (hu : ∀ τ ∈ Icc 0 τ_max, HasDerivAt u_val (u_τ τ) τ) (hvanish : u_val τ_max = 0)
    (hBτ : IntervalIntegrable B_τ volume 0 τ_max) (huτ : IntervalIntegrable u_τ volume 0 τ_max)
    (hBμu : IntervalIntegrable (fun τ ↦ B τ * μ τ * u_val τ) volume 0 τ_max)
    (hpde : ∀ τ ∈ Icc 0 τ_max, u_t τ + u_τ τ = -μ τ * u_val τ) :
    ∫ τ in 0..τ_max, B τ * u_t τ = B 0 * u_val 0 + (∫ τ in 0..τ_max, B_τ τ * u_val τ) -
      ∫ τ in 0..τ_max, B τ * μ τ * u_val τ := by
  have huIcc : uIcc 0 τ_max = Icc 0 τ_max := uIcc_of_le hτ
  have hB_u : ∀ τ ∈ uIcc 0 τ_max, HasDerivAt B (B_τ τ) τ := huIcc ▸ hB
  have hBuτ_neg : IntervalIntegrable (fun τ ↦ -(B τ * u_τ τ)) volume 0 τ_max :=
    (huτ.continuousOn_mul fun τ hτm ↦ (hB_u τ hτm).continuousAt.continuousWithinAt).neg
  have hcongr : ∫ τ in 0..τ_max, B τ * u_t τ =
      ∫ τ in 0..τ_max, (-(B τ * u_τ τ) - B τ * μ τ * u_val τ) :=
    intervalIntegral.integral_congr fun τ hτm ↦ by
      rw [(show u_t τ = -u_τ τ - μ τ * u_val τ by linarith [hpde τ (huIcc ▸ hτm)])]; ring
  rw [hcongr, intervalIntegral.integral_sub hBuτ_neg hBμu, intervalIntegral.integral_neg,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hB_u (huIcc ▸ hu) hBτ huτ, hvanish]; ring

/-- Difference bound for the renewal boundary time-derivative integral between two smooth
predator solutions vanishing at `τ_max`. -/
theorem abs_integral_birth_timeDeriv_sub_le {τ_max : ℝ}
    {B₁ u₁ u₁_t u₁_τ B₁_τ μ₁ B₂ u₂ u₂_t u₂_τ B₂_τ μ₂ : ℝ → ℝ}
    (hτ : 0 ≤ τ_max) (hB₁ : ∀ τ ∈ Icc 0 τ_max, HasDerivAt B₁ (B₁_τ τ) τ)
    (hu₁ : ∀ τ ∈ Icc 0 τ_max, HasDerivAt u₁ (u₁_τ τ) τ)
    (hv₁ : u₁ τ_max = 0) (hB₁τ : IntervalIntegrable B₁_τ volume 0 τ_max)
    (hu₁τ : IntervalIntegrable u₁_τ volume 0 τ_max)
    (hBμ₁ : IntervalIntegrable (fun τ ↦ B₁ τ * μ₁ τ * u₁ τ) volume 0 τ_max)
    (hpde₁ : ∀ τ ∈ Icc 0 τ_max, u₁_t τ + u₁_τ τ = -μ₁ τ * u₁ τ)
    (hB₂ : ∀ τ ∈ Icc 0 τ_max, HasDerivAt B₂ (B₂_τ τ) τ)
    (hu₂ : ∀ τ ∈ Icc 0 τ_max, HasDerivAt u₂ (u₂_τ τ) τ)
    (hv₂ : u₂ τ_max = 0) (hB₂τ : IntervalIntegrable B₂_τ volume 0 τ_max)
    (hu₂τ : IntervalIntegrable u₂_τ volume 0 τ_max)
    (hBμ₂ : IntervalIntegrable (fun τ ↦ B₂ τ * μ₂ τ * u₂ τ) volume 0 τ_max)
    (hpde₂ : ∀ τ ∈ Icc 0 τ_max, u₂_t τ + u₂_τ τ = -μ₂ τ * u₂ τ)
    (hB₁μ₁_u₂ : IntervalIntegrable (fun τ ↦ |B₁ τ * μ₁ τ| * |u₁ τ - u₂ τ|) volume 0 τ_max)
    (hBμ_diff : IntervalIntegrable
      (fun τ ↦ |B₁ τ * μ₁ τ - B₂ τ * μ₂ τ| * |u₂ τ|) volume 0 τ_max) :
    |(∫ τ in 0..τ_max, B₁ τ * u₁_t τ) - ∫ τ in 0..τ_max, B₂ τ * u₂_t τ| ≤
      |B₁ 0| * |u₁ 0 - u₂ 0| + |B₁ 0 - B₂ 0| * |u₂ 0| +
        (∫ τ in 0..τ_max, |B₁_τ τ| * |u₁ τ - u₂ τ|) +
        (∫ τ in 0..τ_max, |B₁_τ τ - B₂_τ τ| * |u₂ τ|) +
        (∫ τ in 0..τ_max, |B₁ τ * μ₁ τ| * |u₁ τ - u₂ τ|) +
        ∫ τ in 0..τ_max, |B₁ τ * μ₁ τ - B₂ τ * μ₂ τ| * |u₂ τ| := by
  have huIcc : uIcc 0 τ_max = Icc 0 τ_max := uIcc_of_le hτ
  have hu₁_c : ContinuousOn u₁ _ := fun τ m ↦ (hu₁ τ (huIcc ▸ m)).continuousAt.continuousWithinAt
  have hu₂_c : ContinuousOn u₂ _ := fun τ m ↦ (hu₂ τ (huIcc ▸ m)).continuousAt.continuousWithinAt
  have hpt (a b c d : ℝ) : |a * b - c * d| ≤ |a| * |b - d| + |a - c| * |d| := by
    rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have hbilin {f₁ g₁ f₂ g₂ : ℝ → ℝ}
      (hi₁ : IntervalIntegrable (fun τ ↦ f₁ τ * g₁ τ) volume 0 τ_max)
      (hi₂ : IntervalIntegrable (fun τ ↦ f₂ τ * g₂ τ) volume 0 τ_max)
      (hr₁ : IntervalIntegrable (fun τ ↦ |f₁ τ| * |g₁ τ - g₂ τ|) volume 0 τ_max)
      (hr₂ : IntervalIntegrable (fun τ ↦ |f₁ τ - f₂ τ| * |g₂ τ|) volume 0 τ_max) :
      |(∫ τ in 0..τ_max, f₁ τ * g₁ τ) - ∫ τ in 0..τ_max, f₂ τ * g₂ τ| ≤
        (∫ τ in 0..τ_max, |f₁ τ| * |g₁ τ - g₂ τ|) + ∫ τ in 0..τ_max, |f₁ τ - f₂ τ| * |g₂ τ| := by
    rw [← intervalIntegral.integral_sub hi₁ hi₂, ← intervalIntegral.integral_add hr₁ hr₂]
    exact (intervalIntegral.abs_integral_le_integral_abs hτ).trans
      (intervalIntegral.integral_mono_on hτ (hi₁.sub hi₂).abs (hr₁.add hr₂) fun τ _ ↦ hpt _ _ _ _)
  rw [integral_birth_timeDeriv_eq hτ hB₁ hu₁ hv₁ hB₁τ hu₁τ hBμ₁ hpde₁,
    integral_birth_timeDeriv_eq hτ hB₂ hu₂ hv₂ hB₂τ hu₂τ hBμ₂ hpde₂]
  have h1 := hbilin (hB₁τ.mul_continuousOn hu₁_c) (hB₂τ.mul_continuousOn hu₂_c)
    (hB₁τ.abs.mul_continuousOn (hu₁_c.sub hu₂_c).abs)
    ((hB₁τ.sub hB₂τ).abs.mul_continuousOn hu₂_c.abs)
  have h2 := hbilin (f₁ := fun τ ↦ B₁ τ * μ₁ τ) (f₂ := fun τ ↦ B₂ τ * μ₂ τ)
    hBμ₁ hBμ₂ hB₁μ₁_u₂ hBμ_diff
  set I₁ := ∫ τ in 0..τ_max, B₁_τ τ * u₁ τ; set I₂ := ∫ τ in 0..τ_max, B₂_τ τ * u₂ τ
  set J₁ := ∫ τ in 0..τ_max, B₁ τ * μ₁ τ * u₁ τ; set J₂ := ∫ τ in 0..τ_max, B₂ τ * μ₂ τ * u₂ τ
  rw [show (B₁ 0 * u₁ 0 + I₁ - J₁) - (B₂ 0 * u₂ 0 + I₂ - J₂) =
    (B₁ 0 * u₁ 0 - B₂ 0 * u₂ 0) + (I₁ - I₂) - (J₁ - J₂) by ring]
  linarith [hpt (B₁ 0) (u₁ 0) (B₂ 0) (u₂ 0), h1, h2,
    abs_sub ((B₁ 0 * u₁ 0 - B₂ 0 * u₂ 0) + (I₁ - I₂)) (J₁ - J₂),
    abs_add_le (B₁ 0 * u₁ 0 - B₂ 0 * u₂ 0) (I₁ - I₂)]

/-- Differential Grönwall upper bound `Y t ≤ Y 0 * exp(L t)` on `[0, T_star]`. -/
theorem le_mul_exp_of_deriv_right_le {Y Y' : ℝ → ℝ} {L T_star : ℝ}
    (hY : ContinuousOn Y (Icc 0 T_star))
    (hY' : ∀ t ∈ Ico 0 T_star, HasDerivWithinAt Y (Y' t) (Ici t) t)
    (hbound : ∀ t ∈ Ico 0 T_star, Y' t ≤ L * Y t) {t : ℝ} (ht : t ∈ Icc 0 T_star) :
    Y t ≤ Y 0 * Real.exp (L * t) := by
  simpa [sub_zero, gronwallBound_ε0] using le_gronwallBound_of_liminf_deriv_right_le hY
    (fun s hs _ hr ↦ (hY' s hs).liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ (hbound s hs).trans_eq (add_zero (L * Y s)).symm) t ht
/-- Differential Grönwall uniqueness step on `[0, T_star]` when `Y 0 = 0` and `0 ≤ Y`. -/
theorem eq_zero_of_nonneg_of_deriv_right_le {Y Y' : ℝ → ℝ} {L T_star : ℝ}
    (hY : ContinuousOn Y (Icc 0 T_star)) (hnonneg : ∀ t ∈ Icc 0 T_star, 0 ≤ Y t) (hY0 : Y 0 = 0)
    (hY' : ∀ t ∈ Ico 0 T_star, HasDerivWithinAt Y (Y' t) (Ici t) t)
    (hbound : ∀ t ∈ Ico 0 T_star, Y' t ≤ L * Y t) :
    ∀ t ∈ Icc 0 T_star, Y t = 0 := fun t ht ↦
  le_antisymm (by simpa [hY0] using le_mul_exp_of_deriv_right_le hY hY' hbound ht) (hnonneg t ht)

/-! ## Automatic Regularity, Volterra Grönwall & Uniqueness -/

private lemma exists_nonneg_abs_bound {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, |f s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun s hs ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM s hs) (le_max_left _ _)⟩
private lemma intervalIntegrable_of_integrableOn_Ici {w : ℝ → ℝ} {a b : ℝ}
    (hw : IntegrableOn w (Ici 0) volume) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable w volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hw.mono_set fun _ hx ↦ ha.trans hx.1.le)
private lemma abs_integral_Ici_le {f g : ℝ → ℝ} (hg : IntegrableOn g (Ici 0) volume)
    (hg_nn : 0 ≤ ∫ τ in Ici 0, g τ) (hle : ∀ τ : ℝ, 0 ≤ τ → |f τ| ≤ g τ) :
    |∫ τ in Ici 0, f τ| ≤ ∫ τ in Ici 0, g τ := by
  by_cases hf : IntegrableOn f (Ici 0) volume
  · have hnorm : |∫ τ in Ici 0, f τ| ≤ ∫ τ in Ici 0, |f τ| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ici (0 : ℝ))) f
    exact hnorm.trans (setIntegral_mono_on hf.norm hg measurableSet_Ici hle)
  · simp [MeasureTheory.integral_undef hf, hg_nn]
private lemma exp_neg_mul_le {c R x : ℝ} (hx : |x| ≤ R) :
    Real.exp (-c * x) ≤ Real.exp (|c| * R) :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)))
private lemma abs_exp_sub_le {C z₁ z₂ : ℝ} (hz₁ : z₁ ≤ C) (hz₂ : z₂ ≤ C) :
    |Real.exp z₁ - Real.exp z₂| ≤ Real.exp C * |z₁ - z₂| := by
  simpa only [Real.norm_eq_abs] using (convex_Iic C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ _ ↦ (Real.hasDerivAt_exp ξ).hasDerivWithinAt)
    (fun ξ (hξ : ξ ≤ C) ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos ξ)]; exact Real.exp_le_exp.mpr hξ) hz₂ hz₁
private lemma abs_exp_neg_mul_sub_le' {c R x₁ x₂ : ℝ} (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) :
    |Real.exp (-c * x₁) - Real.exp (-c * x₂)| ≤ |c| * Real.exp (|c| * R) * |x₁ - x₂| := by
  have hz : ∀ {x : ℝ}, |x| ≤ R → -c * x ≤ |c| * R := fun hx ↦ (le_abs_self _).trans
    (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  refine (abs_exp_sub_le (hz hx₁) (hz hx₂)).trans_eq ?_
  rw [show (-c * x₁) - (-c * x₂) = (-c) * (x₁ - x₂) by ring, abs_mul, abs_neg]; ring
private lemma continuousOn_deathRate_comp {X : Type*} [TopologicalSpace X]
    (g μ_M ρ ν τ_star : ℝ) {μ_B : ℝ → ℝ} {x α : X → ℝ} (S : Set X) (hx : ContinuousOn x S)
    (hα : ContinuousOn α S) (hα0 : ∀ s ∈ S, 0 ≤ α s) (hμB : ContinuousOn μ_B (Ici 0)) :
    ContinuousOn (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) S := by
  have hjuv := (contDiff_smoothJuvenileIndicator ν τ_star (n := 0)).continuous
  exact ((((continuousOn_const.mul hx).mul (hjuv.comp_continuousOn hα)).add
    (hμB.comp hα hα0)).add (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hx)))).congr fun _ _ ↦ deathRate_apply _ _ _ _ _ _ _ _
private lemma continuousOn_renewal_mortality_integral {g μ_M ρ ν τ_star T_star t : ℝ}
    {μ_B x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 T_star)) (hμB : ContinuousOn μ_B (Ici 0))
    (ht : t ∈ Icc 0 T_star) :
    ContinuousOn (fun τ ↦ ∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ)))
      (Icc 0 t) := by
  let x_ext : ℝ → ℝ := fun s ↦ x (max 0 (min T_star s))
  have hx_ext : Continuous x_ext := hx.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_left _ _)⟩
  let q_ext : ℝ → ℝ → ℝ := fun s a ↦ deathRate g μ_M ρ ν τ_star μ_B (x_ext s) (max 0 a)
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * q_ext ((t - p.1) + p.1 * p.2) (p.1 * p.2)
  have hs : Continuous (fun p : ℝ × ℝ ↦ (t - p.1) + p.1 * p.2) :=
    (continuous_const.sub continuous_fst).add (continuous_fst.mul continuous_snd)
  have hF_cont : Continuous F := continuous_fst.mul (continuousOn_univ.mp
    (continuousOn_deathRate_comp g μ_M ρ ν τ_star univ (hx_ext.comp hs).continuousOn
      (continuous_const.max (continuous_fst.mul continuous_snd)).continuousOn
      (fun _ _ ↦ le_max_left _ _) hμB))
  have hparam : Continuous (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..1, F (τ, u)) :=
    contDiff_zero.mp ((contDiff_zero.mpr hF_cont).parametric_intervalIntegral)
  refine hparam.continuousOn.congr fun τ hτ ↦ ?_
  have hfg : (fun u : ℝ ↦ F (τ, u)) =
      fun u ↦ τ * (fun s ↦ q_ext s (s - (t - τ))) ((t - τ) + τ * u) := by
    ext u; dsimp [F]; rw [add_sub_cancel_left]
  dsimp only; rw [hfg, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (fun s ↦ q_ext s (s - (t - τ))) τ (t - τ)]
  simp only [mul_zero, add_zero, mul_one, sub_add_cancel]
  refine intervalIntegral.integral_congr fun s hs_m ↦ ?_
  rw [uIcc_of_le (sub_le_self t hτ.1)] at hs_m
  have hsT : s ∈ Icc 0 T_star := ⟨(sub_nonneg.mpr hτ.2).trans hs_m.1, hs_m.2.trans ht.2⟩
  dsimp [q_ext, x_ext]
  rw [min_eq_right hsT.2, max_eq_right hsT.1, max_eq_right (sub_nonneg.mpr hs_m.1)]
private lemma integral_abs_Ici_cohort_le {τ_0max t : ℝ} (w g_ren g_ini : ℝ → ℝ)
    (hτ0 : 0 ≤ τ_0max) (ht : 0 ≤ t) (hw_int : IntegrableOn w (Ici 0) volume)
    (hw_supp : ∀ τ, maxAge τ_0max t < τ → w τ = 0) (hg_ren : IntervalIntegrable g_ren volume 0 t)
    (hg_ini : IntervalIntegrable g_ini volume 0 τ_0max)
    (hren : ∀ t₀ ∈ Ioo 0 t, |w (t - t₀)| ≤ g_ren t₀)
    (hini : ∀ τ₀ ∈ Icc 0 τ_0max, |w (t + τ₀)| ≤ g_ini τ₀) :
    (∫ τ in Ici 0, |w τ|) ≤ (∫ t₀ in 0..t, g_ren t₀) + ∫ τ₀ in 0..τ_0max, g_ini τ₀ := by
  let aw : ℝ → ℝ := fun τ ↦ |w τ|; have haw : IntegrableOn aw (Ici 0) volume := hw_int.norm
  have hmax : 0 ≤ τ_0max + t := add_nonneg hτ0 ht
  have hdisj : Disjoint (Icc 0 (τ_0max + t)) (Ioi (τ_0max + t)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have htail : ∫ τ in Ioi (τ_0max + t), aw τ = 0 := by
    have h0 : EqOn aw 0 (Ioi (τ_0max + t)) := fun τ hτ ↦ by
      dsimp [aw]; rw [hw_supp τ (by rwa [maxAge_apply]), abs_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp
  have h1 := intervalIntegrable_of_integrableOn_Ici haw le_rfl ht
  have h2 := intervalIntegrable_of_integrableOn_Ici (b := τ_0max + t) haw ht (by linarith)
  have hIcc : ∫ τ in Ici 0, aw τ = ∫ τ in 0..(τ_0max + t), aw τ := by
    rw [← Icc_union_Ioi_eq_Ici hmax, setIntegral_union hdisj measurableSet_Ioi
      (haw.mono_set Icc_subset_Ici_self) (haw.mono_set (Ioi_subset_Ici hmax)), htail, add_zero,
      intervalIntegral.integral_of_le hmax, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hsub : ∫ t₀ in 0..t, aw (t - t₀) = ∫ τ in 0..t, aw τ := by
    rw [intervalIntegral.integral_comp_sub_left aw t, sub_self, sub_zero]
  have hadd : ∫ τ₀ in 0..τ_0max, aw (t + τ₀) = ∫ τ in t..(τ_0max + t), aw τ := by
    rw [intervalIntegral.integral_comp_add_left aw t, add_zero, add_comm t τ_0max]
  rw [show (∫ τ in Ici 0, |w τ|) = (∫ t₀ in 0..t, |w (t - t₀)|) + ∫ τ₀ in 0..τ_0max, |w (t + τ₀)|
    from hIcc.trans ((intervalIntegral.integral_add_adjacent_intervals h1 h2).symm.trans
      (congrArg₂ (· + ·) hsub.symm hadd.symm))]
  refine add_le_add (intervalIntegral.integral_mono_on_of_le_Ioo ht ?_ hg_ren hren)
    (intervalIntegral.integral_mono_on hτ0 ?_ hg_ini hini)
  · simpa [aw, sub_self, sub_zero] using (h1.comp_sub_left t).symm
  · simpa [aw, sub_self, add_sub_cancel_right] using h2.comp_add_left t
private lemma abs_mul_unit_le (c : ℝ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) : |c * φ| ≤ |c| := by
  rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right (abs_nonneg c) h1
private lemma abs_birthRate_le {k ζ ν τ_star R_x B₀ x τ : ℝ} {B_tilde : ℝ → ℝ}
    (hx : |x| ≤ R_x) (hB : |B_tilde τ| ≤ B₀) (hB₀ : 0 ≤ B₀) :
    |birthRate k ζ ν τ_star B_tilde x τ| ≤ |k| * R_x + B₀ * (1 + Real.exp (|ζ| * R_x)) := by
  rw [birthRate_apply]
  refine (abs_add_le _ _).trans (add_le_add ((abs_mul_unit_le (k * x)
    (smoothAdultIndicator_nonneg ν τ_star τ) (smoothAdultIndicator_le_one ν τ_star τ)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg k))) ?_)
  rw [abs_mul]; exact mul_le_mul hB ((abs_sub 1 _).trans (by
    rw [abs_one, abs_of_pos (Real.exp_pos _)]; linarith [exp_neg_mul_le (c := ζ) hx]))
    (abs_nonneg _) hB₀
private lemma abs_birthRate_sub_le {k ζ ν τ_star R B₀ x₁ x₂ τ : ℝ} {B_tilde : ℝ → ℝ}
    (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) (hB : |B_tilde τ| ≤ B₀) (hB₀ : 0 ≤ B₀) :
    |birthRate k ζ ν τ_star B_tilde x₁ τ - birthRate k ζ ν τ_star B_tilde x₂ τ| ≤
      (|k| + B₀ * |ζ| * Real.exp (|ζ| * R)) * |x₁ - x₂| := by
  rw [birthRate_apply, birthRate_apply]; set φ := smoothAdultIndicator ν τ_star τ
  have h1 : |k * (x₁ - x₂) * φ| ≤ |k| * |x₁ - x₂| := by
    simpa only [abs_mul] using abs_mul_unit_le (k * (x₁ - x₂))
      (smoothAdultIndicator_nonneg ν τ_star τ) (smoothAdultIndicator_le_one ν τ_star τ)
  have h2 := mul_le_mul hB (abs_exp_neg_mul_sub_le' (c := ζ) hx₁ hx₂) (abs_nonneg _) hB₀
  rw [← abs_mul] at h2
  rw [show k * x₁ * φ + B_tilde τ * (1 - Real.exp (-ζ * x₁)) -
    (k * x₂ * φ + B_tilde τ * (1 - Real.exp (-ζ * x₂))) =
    k * (x₁ - x₂) * φ - B_tilde τ * (Real.exp (-ζ * x₁) - Real.exp (-ζ * x₂)) by ring]
  linarith [abs_sub (k * (x₁ - x₂) * φ) (B_tilde τ * (Real.exp (-ζ * x₁) - Real.exp (-ζ * x₂)))]
private lemma abs_deathRate_le {g μ_M ρ ν τ_star R M_B x τ : ℝ} {μ_B : ℝ → ℝ}
    (hx : |x| ≤ R) (hμB : |μ_B τ| ≤ M_B) :
    |deathRate g μ_M ρ ν τ_star μ_B x τ| ≤ |g| * R + M_B + |μ_M| * Real.exp (|ρ| * R) := by
  rw [deathRate_apply]; set φ := smoothJuvenileIndicator ν τ_star τ
  have h1 : |g * x * φ| ≤ |g| * R := (abs_mul_unit_le (g * x)
    (smoothJuvenileIndicator_nonneg ν τ_star τ) (smoothJuvenileIndicator_le_one ν τ_star τ)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg g))
  have h3 : |μ_M * Real.exp (-ρ * x)| ≤ |μ_M| * Real.exp (|ρ| * R) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_neg_mul_le hx) (abs_nonneg μ_M)
  linarith [abs_add_le (g * x * φ + μ_B τ) (μ_M * Real.exp (-ρ * x)),
    abs_add_le (g * x * φ) (μ_B τ)]
private lemma abs_deathRate_sub_le {g μ_M ρ ν τ_star R x₁ x₂ τ : ℝ} {μ_B : ℝ → ℝ}
    (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) :
    |deathRate g μ_M ρ ν τ_star μ_B x₁ τ - deathRate g μ_M ρ ν τ_star μ_B x₂ τ| ≤
      (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * |x₁ - x₂| := by
  rw [deathRate_apply, deathRate_apply]; set φ := smoothJuvenileIndicator ν τ_star τ
  have h1 : |g * (x₁ - x₂) * φ| ≤ |g| * |x₁ - x₂| := by
    simpa only [abs_mul] using abs_mul_unit_le (g * (x₁ - x₂))
      (smoothJuvenileIndicator_nonneg ν τ_star τ) (smoothJuvenileIndicator_le_one ν τ_star τ)
  have h2 := mul_le_mul_of_nonneg_left (abs_exp_neg_mul_sub_le' (c := ρ) hx₁ hx₂) (abs_nonneg μ_M)
  rw [← abs_mul] at h2
  rw [show g * x₁ * φ + μ_B τ + μ_M * Real.exp (-ρ * x₁) -
    (g * x₂ * φ + μ_B τ + μ_M * Real.exp (-ρ * x₂)) =
    g * (x₁ - x₂) * φ + μ_M * (Real.exp (-ρ * x₁) - Real.exp (-ρ * x₂)) by ring]
  linarith [abs_add_le (g * (x₁ - x₂) * φ) (μ_M * (Real.exp (-ρ * x₁) - Real.exp (-ρ * x₂)))]
private lemma neg_mortality_integral_le (ν τ_star : ℝ) {g μ_M ρ R M_B M_B_dom T_star a b : ℝ}
    {μ_B x α : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T_star)
    (hx_cont : ContinuousOn x (Icc 0 T_star)) (hx_bdd : ∀ s ∈ Icc 0 T_star, |x s| ≤ R)
    (hμB : ContinuousOn μ_B (Ici 0)) (hμB_bdd : ∀ τ ∈ Icc 0 M_B_dom, |μ_B τ| ≤ M_B)
    (hM_nn : 0 ≤ |g| * R + M_B + |μ_M| * Real.exp (|ρ| * R))
    (hα_cont : ContinuousOn α (Icc a b)) (hα_mem : ∀ s ∈ Icc a b, α s ∈ Icc 0 M_B_dom) :
    (-∫ s in a..b, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) ≤
      (|g| * R + M_B + |μ_M| * Real.exp (|ρ| * R)) * T_star := by
  have hsubT : Icc a b ⊆ Icc 0 T_star := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hqc := continuousOn_deathRate_comp g μ_M ρ ν τ_star (Icc a b) (hx_cont.mono hsubT) hα_cont
    (fun s hs ↦ (hα_mem s hs).1) hμB
  refine (le_abs_self _).trans ((abs_neg _).trans_le
    ((intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab (hqc.intervalIntegrable_of_Icc hab).abs
        intervalIntegrable_const fun s hs ↦
          abs_deathRate_le (hx_bdd s (hsubT hs)) (hμB_bdd (α s) (hα_mem s hs))).trans ?_)))
  rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith
private lemma integrableOn_birthRate_mul {k ζ ν τ_star R B₀ x : ℝ} {B_tilde u : ℝ → ℝ}
    (hx : |x| ≤ R) (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hB₀ : 0 ≤ B₀)
    (hu : IntegrableOn u (Ici 0) volume) :
    IntegrableOn (fun τ ↦ birthRate k ζ ν τ_star B_tilde x τ * u τ) (Ici 0) volume := by
  have hadult : AEStronglyMeasurable (smoothAdultIndicator ν τ_star) (volume.restrict (Ici 0)) :=
    (contDiff_smoothAdultIndicator ν τ_star (n := 0)).continuous.aestronglyMeasurable
  have hB_fn := ((hadult.const_mul (k * x)).add (hB_meas.mul_const (1 - Real.exp (-ζ * x)))).congr
    (Filter.Eventually.of_forall fun _ ↦ (birthRate_apply k ζ ν τ_star B_tilde x _).symm)
  refine Integrable.mono' (hu.norm.const_mul (|k| * R + B₀ * (1 + Real.exp (|ζ| * R))))
    (hB_fn.mul hu.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ici).mpr
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_birthRate_le hx (hB_bdd τ hτ) hB₀) (abs_nonneg _)
private lemma abs_sub_le_integral_of_hasDerivAt {f f' g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : ContinuousOn f (Icc 0 t)) (hf' : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hg : IntervalIntegrable g volume 0 t) (hle : ∀ s ∈ Ioo 0 t, |f' s| ≤ g s) :
    |f t - f 0| ≤ ∫ s in 0..t, g s := by
  have hres : volume.restrict (Ioc 0 t) = volume.restrict (Ioo 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hg_ioo : Integrable g (volume.restrict (Ioo 0 t)) := by
    rw [← hres]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg
  have hf'_meas := (aestronglyMeasurable_deriv f (volume.restrict (Ioo 0 t))).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hf' s hs).deriv)
  have hf'_ioo := hg_ioo.norm.mono' hf'_meas
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact (hle s hs).trans (le_abs_self _))
  have hf'_int : IntervalIntegrable f' volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    change Integrable f' (volume.restrict (Ioc 0 t)); rwa [hres]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf_cont hf' hf'_int]
  exact (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo ht hf'_int.abs hg hle)

/-- Automatic interval integrability of the renewal boundary `t₀ ↦ u t₀ 0` on `[0, T_star]`. -/
theorem intervalIntegrable_renewal_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hT : 0 < T_star) :
    IntervalIntegrable (fun t₀ ↦ u t₀ 0) volume 0 T_star := by
  have hT_mem : T_star ∈ Icc 0 T_star := ⟨hT.le, le_rfl⟩
  have huT_int := intervalIntegrable_of_integrableOn_Ici (hsol.integrableOn hT_mem) le_rfl hT.le
  have hM_cont : ContinuousOn (fun τ ↦ Real.exp (∫ s in (T_star - τ)..T_star,
      deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (T_star - τ)))) (uIcc 0 T_star) := by
    rw [uIcc_of_le hT.le]
    exact Real.continuous_exp.comp_continuousOn (continuousOn_renewal_mortality_integral
      (continuousOn_prey_of_isCharacteristicSolution hsol) hμB hT_mem)
  have hrefl : IntervalIntegrable (fun τ ↦ u (T_star - τ) 0) volume 0 T_star := by
    refine (huT_int.mul_continuousOn hM_cont).congr_uIoo fun τ hτ ↦ ?_
    rw [uIoo_of_le hT.le] at hτ
    have hexp := renewalCohort_eq_exp hsol hμB ⟨sub_pos.mpr hτ.2, sub_le_self T_star hτ.1.le⟩
      ⟨sub_le_self T_star hτ.1.le, le_rfl⟩
    rw [show T_star - (T_star - τ) = τ by ring] at hexp
    dsimp only; rw [hexp, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  simpa [sub_self, sub_zero] using (hrefl.comp_sub_left T_star).symm

/-- Uniform a priori bound on `|x t|`, `|u t 0|`, and `∫ τ in Ici 0, |u t τ|` across `[0, T_star]`
for any `IsCharacteristicSolution` with continuous base mortality and bounded base birth rate. -/
theorem exists_yNorm_bound_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hτ0 : 0 ≤ τ_0max) (hu₀ : ∀ τ, τ_0max < τ → u₀ τ = 0) (hT : 0 ≤ T_star) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 T_star,
      |x t| ≤ R ∧ |u t 0| ≤ R ∧ (∫ τ in Ici 0, |u t τ|) ≤ R := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨max |x 0| (max |u 0 0| (∫ τ in Ici 0, |u 0 τ|)), by positivity, fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1]; exact ⟨le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  obtain ⟨R_x, hRx_nn, hRx⟩ := exists_nonneg_abs_bound hx_cont
  obtain ⟨M_μB, hMμB_nn, hμB_bdd⟩ := exists_nonneg_abs_bound
    (hμB.mono (Icc_subset_Ici_self : Icc 0 (τ_0max + T_star) ⊆ Ici 0))
  let M_μ := |g| * R_x + M_μB + |μ_M| * Real.exp (|ρ| * R_x)
  have hMμ_nn : 0 ≤ M_μ := by positivity
  have hu0_iv := (intervalIntegrable_renewal_of_isCharacteristicSolution hsol hμB hT_pos).abs
  have hu₀_iv : IntervalIntegrable (fun τ₀ ↦ |u₀ τ₀|) volume 0 τ_0max :=
    intervalIntegrable_of_integrableOn_Ici (((hsol.integrableOn ⟨le_rfl, hT⟩).congr_fun
      (fun _ hτ ↦ hsol.predator_init hτ) measurableSet_Ici).norm) le_rfl hτ0
  let E_max : ℝ := Real.exp (M_μ * T_star)
  let M_u : ℝ := E_max * (∫ t₀ in 0..T_star, |u t₀ 0|) + E_max * ∫ τ₀ in 0..τ_0max, |u₀ τ₀|
  have hu_l1 (t) (ht : t ∈ Icc 0 T_star) : (∫ τ in Ici 0, |u t τ|) ≤ M_u := by
    have hu0_t := hu0_iv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
    refine (integral_abs_Ici_cohort_le (u t) (fun t₀ ↦ E_max * |u t₀ 0|)
      (fun τ₀ ↦ E_max * |u₀ τ₀|) hτ0 ht.1 (hsol.integrableOn ht)
      (fun τ ↦ predator_eq_zero_of_gt_maxAge hsol hμB hτ0 hu₀ ht) (hu0_t.const_mul E_max)
      (hu₀_iv.const_mul E_max) (fun t₀ ht₀ ↦ ?_) (fun τ₀ hτ₀ ↦ ?_)).trans ?_
    · rw [renewalCohort_eq_exp hsol hμB ⟨ht₀.1, ht₀.2.le.trans ht.2⟩ ⟨ht₀.2.le, ht.2⟩,
        abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_mortality_integral_le ν τ_star
        ht₀.1.le ht₀.2.le ht.2 hx_cont hRx hμB hμB_bdd hMμ_nn
        (continuousOn_id.sub continuousOn_const) fun s hs ↦
          ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, ht.2, hτ0, ht₀.1]⟩)) (abs_nonneg _)
    · rw [initialCohort_eq_exp hsol hμB hτ₀.1 ht, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_mortality_integral_le ν τ_star
        le_rfl ht.1 ht.2 hx_cont hRx hμB hμB_bdd hMμ_nn (continuousOn_id.add continuousOn_const)
        fun s hs ↦ ⟨add_nonneg hs.1 hτ₀.1, by linarith [hs.2, ht.2, hτ₀.2]⟩)) (abs_nonneg _)
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
        le_rfl ht.1 ht.2 (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hu0_iv)
        (Real.exp_pos _).le) le_rfl
  obtain ⟨B₀_raw, hB₀_raw⟩ := hB_bdd
  let B_max := |k| * R_x + max B₀_raw 0 * (1 + Real.exp (|ζ| * R_x))
  have hBmax_nn : 0 ≤ B_max := by positivity
  let M_0 : ℝ := max |u 0 0| (B_max * M_u)
  have hu0_bdd (t) (ht : t ∈ Icc 0 T_star) : |u t 0| ≤ M_0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _); rw [hsol.renewal_boundary ⟨ht_pos, ht.2⟩]
      refine (abs_integral_Ici_le ((hsol.integrableOn ht).norm.const_mul B_max)
        (integral_nonneg fun _ ↦ mul_nonneg hBmax_nn (abs_nonneg _)) fun τ hτ ↦ ?_).trans ?_
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_birthRate_le (hRx t ht)
          ((hB₀_raw τ hτ).trans (le_max_left _ _)) (le_max_right _ _)) (abs_nonneg _)
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hu_l1 t ht) hBmax_nn
  exact ⟨max R_x (max M_0 M_u), hRx_nn.trans (le_max_left _ _), fun t ht ↦ ⟨(hRx t ht).trans
    (le_max_left _ _), (hu0_bdd t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hu_l1 t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Volterra integral Grönwall uniqueness lemma: any bounded nonnegative interval-integrable
function `g` satisfying `g t ≤ L * ∫ s in 0..t, g s` on `[0, T_star]` vanishes there. -/
theorem eq_zero_of_volterra_integral_le {T_star L M : ℝ} {g : ℝ → ℝ}
    (hT : 0 ≤ T_star) (hL : 0 ≤ L) (hg_nn : ∀ t ∈ Icc 0 T_star, 0 ≤ g t)
    (hg_bdd : ∀ t ∈ Icc 0 T_star, g t ≤ M) (hg_int : IntervalIntegrable g volume 0 T_star)
    (hvolt : ∀ t ∈ Icc 0 T_star, g t ≤ L * ∫ s in 0..t, g s) :
    ∀ t ∈ Icc 0 T_star, g t = 0 := by
  have hiter (n : ℕ) : ∀ t ∈ Icc 0 T_star, g t ≤ M * ((L * t) ^ n / (Nat.factorial n : ℝ)) := by
    induction n with
    | zero => intro t ht; simpa using hg_bdd t ht
    | succ n ih =>
      intro t ht; let c : ℝ := M * L ^ n / (Nat.factorial n : ℝ)
      have hg_t := hg_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
      have hint_le : ∫ s in 0..t, g s ≤ c * (t ^ (n + 1) / ((n : ℝ) + 1)) :=
        (intervalIntegral.integral_mono_on ht.1 hg_t
          (((continuous_pow n).intervalIntegrable 0 t).const_mul c) fun s hs ↦
            (ih s ⟨hs.1, hs.2.trans ht.2⟩).trans_eq (by dsimp [c]; rw [mul_pow]; ring)).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero n), sub_zero])
      refine (hvolt t ht).trans ((mul_le_mul_of_nonneg_left hint_le hL).trans_eq ?_)
      have : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp [c]; rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]; push_cast
      field_simp; ring
  intro t ht
  have htend : Tendsto (fun n ↦ -(M * ((L * t) ^ n / (Nat.factorial n : ℝ)))) atTop (𝓝 0) := by
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).const_mul M).neg
  linarith [le_of_tendsto' htend fun n ↦ neg_le_neg (hiter n t ht), hg_nn t ht]

/-- Unconditional uniqueness of characteristic-renewal solutions on `[0, T_star]` for bounded
measurable base birth rate `B_tilde` and continuous base mortality `μ_B`. -/
theorem characteristicSolution_unique
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ} {B_tilde μ_B u₀ x₁ x₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₁ u₁)
    (hsol₂ : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀ : ∀ τ, τ_0max < τ → u₀ τ = 0) (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) :
    (∀ t ∈ Icc 0 T_star, yNorm x₁ u₁ x₂ u₂ t = 0) ∧ (∀ t ∈ Icc 0 T_star, x₁ t = x₂ t) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u₁ t τ = u₂ t τ) := by
  suffices hmain : (∀ t ∈ Icc 0 T_star, x₁ t = x₂ t) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u₁ t τ = u₂ t τ) by
    refine ⟨fun t ht ↦ ?_, hmain.1, hmain.2⟩
    have h0 : EqOn (fun τ : ℝ ↦ |u₁ t τ - u₂ t τ|) 0 (Ici (0 : ℝ)) := fun τ hτ ↦ by
      dsimp; rw [hmain.2 t ht τ hτ, sub_self, abs_zero]
    rw [yNorm_apply, hmain.1 t ht, hmain.2 t ht 0 le_rfl,
      setIntegral_congr_fun measurableSet_Ici h0]; simp
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact ⟨fun t ht ↦ by rw [le_antisymm ht.2 ht.1, hsol₁.prey_init, hsol₂.prey_init],
      fun t ht τ hτ ↦ by
        rw [le_antisymm ht.2 ht.1, hsol₁.predator_init hτ, hsol₂.predator_init hτ]⟩
  obtain ⟨R₁, hR₁_nn, hR₁⟩ :=
    exists_yNorm_bound_of_isCharacteristicSolution hsol₁ hμB hB_bdd hτ0 hu₀ hT
  obtain ⟨R₂, _, hR₂⟩ :=
    exists_yNorm_bound_of_isCharacteristicSolution hsol₂ hμB hB_bdd hτ0 hu₀ hT
  let R : ℝ := max R₁ R₂; have hR_nn : 0 ≤ R := hR₁_nn.trans (le_max_left _ _)
  have hb₁ t (ht : t ∈ Icc 0 T_star) : |x₁ t| ≤ R ∧ |u₁ t 0| ≤ R ∧ (∫ τ in Ici 0, |u₁ t τ|) ≤ R :=
    ⟨(hR₁ t ht).1.trans (le_max_left _ _), (hR₁ t ht).2.1.trans (le_max_left _ _),
      (hR₁ t ht).2.2.trans (le_max_left _ _)⟩
  have hb₂ t (ht : t ∈ Icc 0 T_star) : |x₂ t| ≤ R ∧ |u₂ t 0| ≤ R ∧ (∫ τ in Ici 0, |u₂ t τ|) ≤ R :=
    ⟨(hR₂ t ht).1.trans (le_max_right _ _), (hR₂ t ht).2.1.trans (le_max_right _ _),
      (hR₂ t ht).2.2.trans (le_max_right _ _)⟩
  have hx₁_cont := continuousOn_prey_of_isCharacteristicSolution hsol₁
  have hx₂_cont := continuousOn_prey_of_isCharacteristicSolution hsol₂
  let D := fun s ↦ |x₁ s - x₂ s| + |u₁ s 0 - u₂ s 0|; have hD_nn s : 0 ≤ D s := by positivity
  have hD_bdd (s) (hs : s ∈ Icc 0 T_star) : D s ≤ 4 * R := by
    dsimp [D]; linarith [abs_sub (x₁ s) (x₂ s), abs_sub (u₁ s 0) (u₂ s 0),
      (hb₁ s hs).1, (hb₂ s hs).1, (hb₁ s hs).2.1, (hb₂ s hs).2.1]
  have hD_iv : IntervalIntegrable D volume 0 T_star :=
    ((hx₁_cont.sub hx₂_cont).abs.intervalIntegrable_of_Icc hT).add
      ((intervalIntegrable_renewal_of_isCharacteristicSolution hsol₁ hμB hT_pos).sub
        (intervalIntegrable_renewal_of_isCharacteristicSolution hsol₂ hμB hT_pos)).abs
  have hD_int {b : ℝ} (hb : b ∈ Icc 0 T_star) : IntervalIntegrable D volume 0 b :=
    hD_iv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact hb))
  obtain ⟨M_μB, hMμB_nn, hμB_bdd⟩ := exists_nonneg_abs_bound
    (hμB.mono (Icc_subset_Ici_self : Icc 0 (τ_0max + T_star) ⊆ Ici 0))
  let M_μ := |g| * R + M_μB + |μ_M| * Real.exp (|ρ| * R); have hMμ_nn : 0 ≤ M_μ := by positivity
  let E_max : ℝ := Real.exp (M_μ * T_star)
  let L_d : ℝ := |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R); have hLd_nn : 0 ≤ L_d := by positivity
  have hu₀_iv : IntervalIntegrable (fun τ₀ ↦ |u₀ τ₀|) volume 0 τ_0max :=
    intervalIntegrable_of_integrableOn_Ici (((hsol₁.integrableOn ⟨le_rfl, hT⟩).congr_fun
      (fun _ hτ ↦ hsol₁.predator_init hτ) measurableSet_Ici).norm) le_rfl hτ0
  let U₀_l1 : ℝ := ∫ τ₀ in 0..τ_0max, |u₀ τ₀|
  have hU₀_nn : 0 ≤ U₀_l1 := intervalIntegral.integral_nonneg hτ0 fun _ _ ↦ abs_nonneg _
  let C_u := E_max * (1 + T_star * R * L_d + L_d * U₀_l1); have hCu_nn : 0 ≤ C_u := by positivity
  have hmort_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T_star) (α : ℝ → ℝ)
      (hα_cont : ContinuousOn α (Icc a b))
      (hα_mem : ∀ s ∈ Icc a b, α s ∈ Icc 0 (τ_0max + T_star)) :
      Real.exp (-∫ s in a..b, deathRate g μ_M ρ ν τ_star μ_B (x₁ s) (α s)) ≤ E_max ∧
        |Real.exp (-∫ s in a..b, deathRate g μ_M ρ ν τ_star μ_B (x₁ s) (α s)) -
          Real.exp (-∫ s in a..b, deathRate g μ_M ρ ν τ_star μ_B (x₂ s) (α s))| ≤
          E_max * L_d * ∫ s in 0..b, D s := by
    have hsubT : Icc a b ⊆ Icc 0 T_star := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hI₁ := neg_mortality_integral_le ν τ_star ha hab hb hx₁_cont
      (fun s hs ↦ (hb₁ s hs).1) hμB hμB_bdd hMμ_nn hα_cont hα_mem
    have hI₂ := neg_mortality_integral_le ν τ_star ha hab hb hx₂_cont
      (fun s hs ↦ (hb₂ s hs).1) hμB hμB_bdd hMμ_nn hα_cont hα_mem
    have hq₁ := continuousOn_deathRate_comp g μ_M ρ ν τ_star (Icc a b) (hx₁_cont.mono hsubT)
      hα_cont (fun s hs ↦ (hα_mem s hs).1) hμB
    have hq₂ := continuousOn_deathRate_comp g μ_M ρ ν τ_star (Icc a b) (hx₂_cont.mono hsubT)
      hα_cont (fun s hs ↦ (hα_mem s hs).1) hμB
    have hD_ab := hD_iv.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hT]; exact hsubT)
    refine ⟨Real.exp_le_exp.mpr hI₁, (abs_exp_sub_le hI₁ hI₂).trans
      ((mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm)⟩
    rw [neg_sub_neg, ← intervalIntegral.integral_sub (hq₂.intervalIntegrable_of_Icc hab)
      (hq₁.intervalIntegrable_of_Icc hab)]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab ((hq₂.sub hq₁).intervalIntegrable_of_Icc hab).abs
        (hD_ab.const_mul L_d) fun s hs ↦ ?_).trans ?_)
    · dsimp only [Pi.sub_apply]; rw [abs_sub_comm]
      exact (abs_deathRate_sub_le (hb₁ s (hsubT hs)).1 (hb₂ s (hsubT hs)).1).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hLd_nn)
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab le_rfl
        (Filter.Eventually.of_forall hD_nn) (hD_int ⟨ha.trans hab, hb⟩)) hLd_nn
  have hu_l1_diff (t) (ht : t ∈ Icc 0 T_star) :
      (∫ τ in Ici 0, |u₁ t τ - u₂ t τ|) ≤ C_u * ∫ s in 0..t, D s := by
    have hD_t := hD_int ht; set J := ∫ s in 0..t, D s
    have hJ : 0 ≤ J := intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hD_nn s
    refine (integral_abs_Ici_cohort_le (fun τ ↦ u₁ t τ - u₂ t τ)
      (fun t₀ ↦ E_max * D t₀ + R * (E_max * L_d * J)) (fun τ₀ ↦ E_max * L_d * J * |u₀ τ₀|)
      hτ0 ht.1 ((hsol₁.integrableOn ht).sub (hsol₂.integrableOn ht))
      (fun τ hτ ↦ by simp [predator_eq_zero_of_gt_maxAge hsol₁ hμB hτ0 hu₀ ht hτ,
        predator_eq_zero_of_gt_maxAge hsol₂ hμB hτ0 hu₀ ht hτ])
      ((hD_t.const_mul E_max).add intervalIntegrable_const) (hu₀_iv.const_mul (E_max * L_d * J))
      (fun t₀ ht₀ ↦ ?_) (fun τ₀ hτ₀ ↦ ?_)).trans ?_
    · rw [renewalCohort_eq_exp hsol₁ hμB ⟨ht₀.1, ht₀.2.le.trans ht.2⟩ ⟨ht₀.2.le, ht.2⟩,
        renewalCohort_eq_exp hsol₂ hμB ⟨ht₀.1, ht₀.2.le.trans ht.2⟩ ⟨ht₀.2.le, ht.2⟩]
      obtain ⟨hexp_le, hexp_diff⟩ := hmort_diff ht₀.1.le ht₀.2.le ht.2 (fun s ↦ s - t₀)
        (continuousOn_id.sub continuousOn_const) fun s hs ↦
          ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, ht.2, hτ0, ht₀.1]⟩
      set e₁ := Real.exp (-∫ s in t₀..t, deathRate g μ_M ρ ν τ_star μ_B (x₁ s) (s - t₀))
      set e₂ := Real.exp (-∫ s in t₀..t, deathRate g μ_M ρ ν τ_star μ_B (x₂ s) (s - t₀))
      rw [show u₁ t₀ 0 * e₁ - u₂ t₀ 0 * e₂ = (u₁ t₀ 0 - u₂ t₀ 0) * e₁ + u₂ t₀ 0 * (e₁ - e₂)
        by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul hexp_le (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
          (Real.exp_pos _).le
      · rw [abs_mul]; exact mul_le_mul (hb₂ t₀ ⟨ht₀.1.le, ht₀.2.le.trans ht.2⟩).2.1 hexp_diff
          (abs_nonneg _) hR_nn
    · rw [initialCohort_eq_exp hsol₁ hμB hτ₀.1 ht, initialCohort_eq_exp hsol₂ hμB hτ₀.1 ht,
        ← mul_sub, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hmort_diff le_rfl ht.1 ht.2 (fun s ↦ s + τ₀)
        (continuousOn_id.add continuousOn_const) fun s hs ↦
          ⟨add_nonneg hs.1 hτ₀.1, by linarith [hs.2, ht.2, hτ₀.2]⟩).2 (abs_nonneg _)
    · rw [intervalIntegral.integral_add (hD_t.const_mul E_max) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, intervalIntegral.integral_const_mul]; dsimp [C_u, U₀_l1]
      linarith [mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ R * (E_max * L_d * J))]
  have hms : 0 ≤ max |s| |b| := (abs_nonneg s).trans (le_max_left _ _)
  let C_x : ℝ := |r| + 4 * |a| * R + 2 * max |s| |b| * R; have hCx_nn : 0 ≤ C_x := by positivity
  let C_x' : ℝ := C_x * (1 + T_star * C_u); have hCx'_nn : 0 ≤ C_x' := by positivity
  have hx_diff (t) (ht : t ∈ Icc 0 T_star) : |x₁ t - x₂ t| ≤ C_x' * ∫ s in 0..t, D s := by
    have hD_t := hD_int ht; set J := ∫ s in 0..t, D s
    have hJ : 0 ≤ J := intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hD_nn s
    have hf_deriv : ∀ σ ∈ Ioo 0 t, HasDerivAt (fun ξ ↦ x₁ ξ - x₂ ξ)
        (preyRhs r a s b τ_star (x₁ σ) (u₁ σ) - preyRhs r a s b τ_star (x₂ σ) (u₂ σ)) σ :=
      fun σ hσ ↦ (((hsol₁.hasDerivWithinAt_prey ⟨hσ.1.le, hσ.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2))).sub
        ((hsol₂.hasDerivWithinAt_prey ⟨hσ.1.le, hσ.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2))))
    have hftc := abs_sub_le_integral_of_hasDerivAt (f := fun ξ ↦ x₁ ξ - x₂ ξ) ht.1
      ((hx₁_cont.sub hx₂_cont).mono (Icc_subset_Icc_right ht.2)) hf_deriv
      ((hD_t.const_mul C_x).add (intervalIntegrable_const (c := C_x * C_u * J))) fun σ hσ ↦ by
        have hσT : σ ∈ Icc 0 T_star := ⟨hσ.1.le, hσ.2.le.trans ht.2⟩; let τ_m := maxAge τ_0max σ
        have hm₁ : MemLp (u₁ σ) 1 (AgeMeasure τ_m) :=
          memLp_one_iff_integrable.mpr ((hsol₁.integrableOn hσT).mono_set Icc_subset_Ici_self)
        have hm₂ : MemLp (u₂ σ) 1 (AgeMeasure τ_m) :=
          memLp_one_iff_integrable.mpr ((hsol₂.integrableOn hσT).mono_set Icc_subset_Ici_self)
        let z₁ : PreyPredatorSpace τ_m := WithLp.toLp 1 (x₁ σ, hm₁.toLp (u₁ σ))
        let z₂ : PreyPredatorSpace τ_m := WithLp.toLp 1 (x₂ σ, hm₂.toLp (u₂ σ))
        have hnl {w : ℝ → ℝ} {v : AgeLpSpace τ_m} (hw : IntegrableOn w (Ici 0) volume)
            (hae : (v : ℝ → ℝ) =ᵐ[AgeMeasure τ_m] w) : ‖v‖ ≤ ∫ τ in Ici 0, |w τ| := by
          rw [norm_ageLpSpace_eq, integral_congr_ae (hae.mono fun _ h ↦ congrArg abs h)]
          exact setIntegral_mono_set hw.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall Icc_subset_Ici_self)
        have hz₁ : ‖z₁‖ ≤ 2 * R := (norm_preyPredatorSpace_eq τ_m z₁).trans_le ((add_le_add
          (hb₁ σ hσT).1 ((hnl (hsol₁.integrableOn hσT) hm₁.coeFn_toLp).trans
            (hb₁ σ hσT).2.2)).trans_eq (two_mul R).symm)
        have hz₂ : ‖z₂‖ ≤ 2 * R := (norm_preyPredatorSpace_eq τ_m z₂).trans_le ((add_le_add
          (hb₂ σ hσT).1 ((hnl (hsol₂.integrableOn hσT) hm₂.coeFn_toLp).trans
            (hb₂ σ hσT).2.2)).trans_eq (two_mul R).symm)
        have hzsnd : ‖z₁.snd - z₂.snd‖ ≤ ∫ τ in Ici 0, |u₁ σ τ - u₂ σ τ| := hnl
          ((hsol₁.integrableOn hσT).sub (hsol₂.integrableOn hσT))
          ((Lp.coeFn_sub _ _).trans (hm₁.coeFn_toLp.sub hm₂.coeFn_toLp))
        have heq₁ : preyRhs r a s b τ_star (x₁ σ) (u₁ σ) = rhsF1 r a s b τ_star τ_m z₁ :=
          (rhsF1_eq_preyRhs (z := z₁) hτ_star hm₁
            (fun _ ↦ predator_eq_zero_of_gt_maxAge hsol₁ hμB hτ0 hu₀ hσT) rfl).symm
        have heq₂ : preyRhs r a s b τ_star (x₂ σ) (u₂ σ) = rhsF1 r a s b τ_star τ_m z₂ :=
          (rhsF1_eq_preyRhs (z := z₂) hτ_star hm₂
            (fun _ ↦ predator_eq_zero_of_gt_maxAge hsol₂ hμB hτ0 hu₀ hσT) rfl).symm
        rw [heq₁, heq₂]
        have hF1 := abs_rhsF1_sub_le r a s b τ_star τ_m hz₁ hz₂
        change |rhsF1 _ _ _ _ _ _ z₁ - rhsF1 _ _ _ _ _ _ z₂| ≤
          |x₁ σ - x₂ σ| * _ + max |s| |b| * (2 * R) * (|x₁ σ - x₂ σ| + ‖z₁.snd - z₂.snd‖) at hF1
        have hmonoJ := intervalIntegral.integral_mono_interval le_rfl hσ.1.le hσ.2.le
          (Filter.Eventually.of_forall hD_nn) hD_t
        have hint_u := (hu_l1_diff σ hσT).trans (mul_le_mul_of_nonneg_left hmonoJ hCu_nn)
        dsimp [C_x, D]
        linarith [mul_le_mul_of_nonneg_left (add_le_add (le_rfl : |x₁ σ - x₂ σ| ≤ _)
            (hzsnd.trans hint_u)) (by positivity : 0 ≤ max |s| |b| * (2 * R)),
          mul_le_mul_of_nonneg_right (by positivity : 0 ≤ |r| + 2 * |a| * (2 * R))
            (add_nonneg (abs_nonneg (u₁ σ 0 - u₂ σ 0)) (mul_nonneg hCu_nn hJ)),
          mul_nonneg (abs_nonneg (x₁ σ - x₂ σ)) (by positivity : 0 ≤ 2 * max |s| |b| * R),
          mul_nonneg (abs_nonneg (u₁ σ 0 - u₂ σ 0)) (by positivity : 0 ≤ 2 * max |s| |b| * R)]
    rw [hsol₁.prey_init, hsol₂.prey_init, sub_self, sub_zero] at hftc
    refine hftc.trans ?_
    rw [intervalIntegral.integral_add (hD_t.const_mul C_x) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [C_x']; linarith [mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ C_x * C_u * J)]
  obtain ⟨B₀_raw, hB₀_raw⟩ := hB_bdd
  let B₀ : ℝ := max B₀_raw 0; have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hB₀ (τ : ℝ) (hτ : 0 ≤ τ) : |B_tilde τ| ≤ B₀ := (hB₀_raw τ hτ).trans (le_max_left _ _)
  let B_max : ℝ := |k| * R + B₀ * (1 + Real.exp (|ζ| * R)); have hBm : 0 ≤ B_max := by positivity
  let L_B : ℝ := |k| + B₀ * |ζ| * Real.exp (|ζ| * R); have hLB : 0 ≤ L_B := by positivity
  let C_0 : ℝ := B_max * C_u + L_B * R * C_x'; have hC0_nn : 0 ≤ C_0 := by positivity
  have hu0_diff (t) (ht : t ∈ Icc 0 T_star) : |u₁ t 0 - u₂ t 0| ≤ C_0 * ∫ s in 0..t, D s := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hsol₁.predator_init le_rfl, hsol₂.predator_init le_rfl, sub_self, abs_zero,
        intervalIntegral.integral_same, mul_zero]
    · rw [hsol₁.renewal_boundary ⟨ht_pos, ht.2⟩, hsol₂.renewal_boundary ⟨ht_pos, ht.2⟩,
        ← integral_sub (integrableOn_birthRate_mul (hb₁ t ht).1 hB_meas hB₀ hB₀_nn
          (hsol₁.integrableOn ht)) (integrableOn_birthRate_mul (hb₂ t ht).1 hB_meas hB₀ hB₀_nn
          (hsol₂.integrableOn ht))]
      have hr₁ : IntegrableOn (fun τ ↦ B_max * |u₁ t τ - u₂ t τ|) (Ici 0) volume :=
        ((hsol₁.integrableOn ht).sub (hsol₂.integrableOn ht)).norm.const_mul B_max
      have hr₂ : IntegrableOn (fun τ ↦ (L_B * |x₁ t - x₂ t|) * |u₂ t τ|) (Ici 0) volume :=
        (hsol₂.integrableOn ht).norm.const_mul (L_B * |x₁ t - x₂ t|)
      refine (abs_integral_Ici_le (hr₁.add hr₂) (integral_nonneg fun _ ↦ add_nonneg
        (mul_nonneg hBm (abs_nonneg _))
        (mul_nonneg (mul_nonneg hLB (abs_nonneg _)) (abs_nonneg _))) fun τ hτ ↦ ?_).trans ?_
      · set b₁ := birthRate k ζ ν τ_star B_tilde (x₁ t) τ
        set b₂ := birthRate k ζ ν τ_star B_tilde (x₂ t) τ
        rw [show b₁ * u₁ t τ - b₂ * u₂ t τ = b₁ * (u₁ t τ - u₂ t τ) + (b₁ - b₂) * u₂ t τ by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_birthRate_le (hb₁ t ht).1 (hB₀ τ hτ) hB₀_nn) (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_birthRate_sub_le (hb₁ t ht).1 (hb₂ t ht).1 (hB₀ τ hτ) hB₀_nn) (abs_nonneg _)
      · dsimp only [Pi.add_apply]
        rw [integral_add hr₁ hr₂, integral_const_mul, integral_const_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left (hu_l1_diff t ht) hBm)
          ((mul_le_mul_of_nonneg_left (hb₂ t ht).2.2
            (mul_nonneg hLB (abs_nonneg (x₁ t - x₂ t)))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx_diff t ht) hLB)
              hR_nn))).trans_eq (by dsimp [C_0]; ring)
  have hD_zero := eq_zero_of_volterra_integral_le hT (add_nonneg hCx'_nn hC0_nn)
    (fun s _ ↦ hD_nn s) hD_bdd hD_iv
    fun t ht ↦ by dsimp [D]; linarith [hx_diff t ht, hu0_diff t ht]
  have hx_eq (t) (ht : t ∈ Icc 0 T_star) : x₁ t = x₂ t := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [hD_zero t ht, abs_nonneg (u₁ t 0 - u₂ t 0)]) (abs_nonneg _)))
  have hu0_eq (t) (ht : t ∈ Icc 0 T_star) : u₁ t 0 = u₂ t 0 := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [hD_zero t ht, abs_nonneg (x₁ t - x₂ t)]) (abs_nonneg _)))
  refine ⟨hx_eq, fun t ht τ hτ ↦ ?_⟩
  rcases le_or_gt t τ with htτ | hτt
  · rw [← show t + (τ - t) = τ by ring, initialCohort_eq_exp hsol₁ hμB (sub_nonneg.mpr htτ) ht,
      initialCohort_eq_exp hsol₂ hμB (sub_nonneg.mpr htτ) ht]
    congr 3; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; rw [hx_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  · have ht₀ : t - τ ∈ Ioc 0 T_star := ⟨sub_pos.mpr hτt, (sub_le_self t hτ).trans ht.2⟩
    have ht' : t ∈ Icc (t - τ) T_star := ⟨sub_le_self t hτ, ht.2⟩
    rw [← show t - (t - τ) = τ by ring, renewalCohort_eq_exp hsol₁ hμB ht₀ ht',
      renewalCohort_eq_exp hsol₂ hμB ht₀ ht', hu0_eq (t - τ) ⟨ht₀.1.le, ht₀.2⟩]
    congr 3; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht'.1] at hs; rw [hx_eq s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht.2⟩]

/-- Uniqueness of the solution `(x, u)` to the coupled prey-predator characteristic-renewal IVP
for continuous base birth and mortality rates with bounded base birth rate. -/
theorem lemma_unique
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ} {B_tilde μ_B u₀ x₁ x₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₁ u₁)
    (hsol₂ : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x₂ u₂)
    (hT : 0 ≤ T_star) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀ : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB : ContinuousOn B_tilde (Ici 0)) (hμB : ContinuousOn μ_B (Ici 0))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) :
    (∀ t ∈ Icc 0 T_star, yNorm x₁ u₁ x₂ u₂ t = 0) ∧ (∀ t ∈ Icc 0 T_star, x₁ t = x₂ t) ∧
      (∀ t ∈ Icc 0 T_star, ∀ τ : ℝ, 0 ≤ τ → u₁ t τ = u₂ t τ) :=
  characteristicSolution_unique hsol₁ hsol₂ hT hτ_star hτ0 hu₀ hμB
    (hB.aestronglyMeasurable measurableSet_Ici) hB_bdd

end Papers.arxiv_2502_19748
