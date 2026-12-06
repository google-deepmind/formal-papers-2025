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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2502_19748.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Predator Age Support, Product Banach Space, and Local Lipschitz Estimates

This module formalizes Appendices A.1–A.3 and the linear growth bound at the start of Appendix A.4
from Luis Suarez, Maria K. Cameron, William F. Fagan, and Doron Levy, *A predator-prey model with
age-structured role reversal* (`arXiv:2502.19748v2`), using standard Lean axioms:

* **Appendix A.1 (Eq. (A-1), compact age support)**: Maximal predator age `maxAge`,
  exponential integrating-factor representations `initialCohort_eq_exp` and `renewalCohort_eq_exp`
  along characteristics, and compact age support `predator_eq_zero_of_gt_maxAge`,
  `predator_eq_zero_of_ge_maxAge`, and `lemma_compact_support`.
* **Appendix A.2 (Eqs. (A-2)–(A-3))**: Canonical `L¹`-product Banach space
  `PreyPredatorSpace τ_max = WithLp 1 (ℝ × Lp ℝ 1 (volume.restrict (Icc 0 τ_max)))`, norm
  identities `norm_ageLpSpace_eq`, `norm_preyPredatorSpace_eq`, and
  `norm_preyPredatorSpace_eq_abs_add_integral`, and completeness `lemma_banach_preyPredatorSpace`.
* **Appendices A.3–A.4 (Lemma A.3, Eqs. (A-5)–(A-8))**: Evolution operator `rhsOp = (rhsF1, rhsF2)`
  on `PreyPredatorSpace τ_max`, explicit Lipschitz constant `rhsLipschitzConst`, component bounds
  `abs_rhsF1_sub_le` and `norm_rhsF2_sub_le`, local Lipschitz continuity `lemma_lip` and
  `lipschitzOnWith_rhsOp`, and linear growth bounds `norm_rhsOp_le` and `norm_rhsOp_le_mul_radius`.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Appendix A.1: Characteristic Survival & Compact Predator Age Support (Eq. (A-1)) -/

/-- Maximal possible predator age `τ_0max + t` at time `t`. -/
@[nolint defsWithUnderscore]
def maxAge (τ_0max t : ℝ) : ℝ := τ_0max + t
/-- Function-level unfolding of `maxAge`. -/
theorem maxAge_def : maxAge = fun (τ_0max t : ℝ) ↦ τ_0max + t := by rfl
/-- Pointwise evaluation of `maxAge`. -/
@[simp] theorem maxAge_apply (τ_0max t : ℝ) : maxAge τ_0max t = τ_0max + t := by rfl
/-- At initial time `t = 0`, the maximal predator age equals `τ_0max`. -/
theorem maxAge_zero (τ_0max : ℝ) : maxAge τ_0max 0 = τ_0max := by simp

/-- Integrating-factor solution formula on `[a, b]` for a scalar linear ODE `y' = -q(t) y(t)`. -/
private lemma eq_mul_exp_neg_integral_of_hasDerivWithinAt {a b : ℝ} (hab : a ≤ b)
    {y q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-q t * y t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y a * Real.exp (-∫ s in a..t, q s) := by
  let q_ext : ℝ → ℝ := fun s ↦ q (max a (min b s))
  have hq_mem : ∀ s : ℝ, max a (min b s) ∈ Icc a b := fun s ↦
    ⟨le_max_left a (min b s), max_le hab (min_le_left b s)⟩
  have hq_eq : ∀ s ∈ Icc a b, q_ext s = q s := fun s hs ↦ by
    dsimp [q_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hq_cont : Continuous q_ext :=
    hq.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hq_mem
  let F : ℝ → ℝ := fun s ↦ ∫ σ in a..s, q_ext σ
  let G : ℝ → ℝ := fun s ↦ y s * Real.exp (F s)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (q_ext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable a s)
      (hq_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hq_cont.continuousAt
  have hG_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt G 0 (Icc a b) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (F τ)) (Real.exp (F s) * q s) (Icc a b) s := by
      have h1 := (hF_deriv s).exp.hasDerivWithinAt (s := Icc a b)
      rwa [hq_eq s hs] at h1
    exact ((hy s hs).mul hexp).congr_deriv (by ring)
  have hG_eq : G t = G a := by
    have hle := norm_image_sub_le_of_norm_deriv_le_segment' hG_deriv (fun _ _ ↦ norm_zero.le) t ht
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hle
  have hFt : F t = ∫ s in a..t, q s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact hq_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hmul : y t * Real.exp (F t) = y a := hG_eq.trans (by simp [G, F])
  calc
    y t = y t * (Real.exp (F t) * Real.exp (-F t)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = y t * Real.exp (F t) * Real.exp (-F t) := by ring
    _ = y a * Real.exp (-∫ s in a..t, q s) := by rw [hmul, hFt]

/-- Continuity of `s ↦ deathRate ... (x s) (φ s)` on `[a, b]` along a continuous age curve `φ`. -/
private lemma continuousOn_deathRate_along {g μ_M ρ ν τ_star a b : ℝ} {μ_B x φ : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hφ_nonneg : ∀ s ∈ Icc a b, 0 ≤ φ s) (hμB : ContinuousOn μ_B (Ici 0)) :
    ContinuousOn (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (φ s)) (Icc a b) := by
  have hcont_juv : Continuous (smoothJuvenileIndicator ν τ_star) :=
    (contDiff_smoothJuvenileIndicator ν τ_star (n := 0)).continuous
  have h1 : ContinuousOn (fun s ↦ g * x s * smoothJuvenileIndicator ν τ_star (φ s)) (Icc a b) :=
    (continuousOn_const.mul hx).mul (hcont_juv.comp_continuousOn hφ)
  have h2 : ContinuousOn (fun s ↦ μ_B (φ s)) (Icc a b) := hμB.comp hφ fun s hs ↦ hφ_nonneg s hs
  have h3 : ContinuousOn (fun s ↦ μ_M * Real.exp (-ρ * x s)) (Icc a b) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hx))
  exact ((h1.add h2).add h3).congr fun s _ ↦ deathRate_apply g μ_M ρ ν τ_star μ_B _ _

section CharacteristicSurvival

variable {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star τ_0max : ℝ}
  {B_tilde μ_B u₀ : ℝ → ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- The prey trajectory `x` of any characteristic solution is continuous on `[0, T_star]`. -/
theorem continuousOn_prey_of_isCharacteristicSolution
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u) :
    ContinuousOn x (Icc 0 T_star) :=
  fun _ ht ↦ (hsol.hasDerivWithinAt_prey ht).continuousWithinAt

/-- Exponential survival formula along initial-cohort characteristics `s ↦ (s, s + τ₀)`. -/
theorem initialCohort_eq_exp
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) {τ₀ t : ℝ} (hτ₀ : 0 ≤ τ₀) (ht : t ∈ Icc 0 T_star) :
    u t (t + τ₀) =
      u₀ τ₀ * Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ₀)) := by
  have hq : ContinuousOn
      (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ₀)) (Icc 0 T_star) :=
    continuousOn_deathRate_along (continuousOn_prey_of_isCharacteristicSolution hsol)
      (continuousOn_id.add continuousOn_const) (fun s hs ↦ add_nonneg hs.1 hτ₀) hμB
  have hy := eq_mul_exp_neg_integral_of_hasDerivWithinAt (ht.1.trans ht.2) hq
    (fun s hs ↦ hsol.hasDerivWithinAt_initialCohort hτ₀ hs) ht
  simpa [zero_add, hsol.predator_init hτ₀] using hy

/-- Exponential survival formula along renewal-cohort characteristics `s ↦ (s, s - t₀)`. -/
theorem renewalCohort_eq_exp
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioc 0 T_star)
    (ht : t ∈ Icc t₀ T_star) :
    u t (t - t₀) =
      u t₀ 0 * Real.exp (-∫ s in t₀..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - t₀)) := by
  have hx : ContinuousOn x (Icc t₀ T_star) :=
    (continuousOn_prey_of_isCharacteristicSolution hsol).mono (Icc_subset_Icc_left ht₀.1.le)
  have hq : ContinuousOn
      (fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (x s) (s - t₀)) (Icc t₀ T_star) :=
    continuousOn_deathRate_along hx (continuousOn_id.sub continuousOn_const)
      (fun s hs ↦ sub_nonneg.mpr hs.1) hμB
  have hy := eq_mul_exp_neg_integral_of_hasDerivWithinAt ht₀.2 hq
    (fun s hs ↦ hsol.hasDerivWithinAt_renewalCohort ht₀ hs) ht
  simpa [sub_self] using hy

/-- If `u₀` vanishes strictly above `τ_0max`, then `u t` vanishes strictly above
`maxAge τ_0max t`. -/
theorem predator_eq_zero_of_gt_maxAge
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hτ0 : 0 ≤ τ_0max)
    (hu₀ : ∀ τ, τ_0max < τ → u₀ τ = 0) {t τ : ℝ} (ht : t ∈ Icc 0 T_star)
    (hτ : maxAge τ_0max t < τ) : u t τ = 0 := by
  rw [maxAge_apply] at hτ
  have hsub_gt : τ_0max < τ - t := by linarith
  have heq : t + (τ - t) = τ := by ring
  rw [← heq, initialCohort_eq_exp hsol hμB (hτ0.trans hsub_gt.le) ht, hu₀ (τ - t) hsub_gt, zero_mul]

/-- If `u₀` vanishes on `[τ_0max, ∞)`, then `u t` vanishes on `[maxAge τ_0max t, ∞)`. -/
theorem predator_eq_zero_of_ge_maxAge
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hτ0 : 0 ≤ τ_0max)
    (hu₀ : ∀ τ, τ_0max ≤ τ → u₀ τ = 0) {t τ : ℝ} (ht : t ∈ Icc 0 T_star)
    (hτ : maxAge τ_0max t ≤ τ) : u t τ = 0 := by
  rw [maxAge_apply] at hτ
  have hsub_ge : τ_0max ≤ τ - t := by linarith
  have heq : t + (τ - t) = τ := by ring
  rw [← heq, initialCohort_eq_exp hsol hμB (hτ0.trans hsub_ge) ht, hu₀ (τ - t) hsub_ge, zero_mul]

/-- Compact age support of the predator age density on `[0, maxAge τ_0max t]` at finite time `t`. -/
theorem lemma_compact_support
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) (hτ0 : 0 ≤ τ_0max)
    (hu₀ : ∀ τ, τ_0max < τ → u₀ τ = 0) {t : ℝ} (ht : t ∈ Icc 0 T_star) :
    Function.support (fun τ ↦ if 0 ≤ τ then u t τ else 0) ⊆ Icc 0 (maxAge τ_0max t) ∧
      HasCompactSupport (fun τ ↦ if 0 ≤ τ then u t τ else 0) := by
  have hsupp : Function.support (fun τ ↦ if 0 ≤ τ then u t τ else 0) ⊆ Icc 0 (maxAge τ_0max t) := by
    intro τ hτ
    rw [Function.mem_support] at hτ
    split_ifs at hτ with hnonneg
    · exact ⟨hnonneg, le_of_not_gt fun hgt ↦
        hτ (predator_eq_zero_of_gt_maxAge hsol hμB hτ0 hu₀ ht hgt)⟩
    · exact absurd rfl hτ
  exact ⟨hsupp, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp⟩

end CharacteristicSurvival

/-! ## Appendix A.2: Product Banach Space `PreyPredatorSpace` (Eqs. (A-2)–(A-3)) -/

/-- Restricted Lebesgue measure on the compact age interval `[0, τ_max]`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev AgeMeasure (τ_max : ℝ) : Measure ℝ := volume.restrict (Icc 0 τ_max)

/-- Banach space `L¹([0, τ_max])` of integrable predator age densities. -/
@[nolint defsWithUnderscore]
abbrev AgeLpSpace (τ_max : ℝ) : Type := Lp ℝ 1 (AgeMeasure τ_max)

/-- Product Banach space `ℝ ×_{ℓ¹} L¹([0, τ_max])` for `(x, u)` pairs. -/
@[nolint defsWithUnderscore]
abbrev PreyPredatorSpace (τ_max : ℝ) : Type := WithLp 1 (ℝ × AgeLpSpace τ_max)

/-- Every element of `AgeLpSpace τ_max` is Bochner integrable on `[0, τ_max]`. -/
theorem integrableOn_ageLpSpace (τ_max : ℝ) (u : AgeLpSpace τ_max) :
    IntegrableOn u (Icc 0 τ_max) volume :=
  memLp_one_iff_integrable.mp (Lp.memLp u)

/-- The `L¹` norm on `AgeLpSpace τ_max` equals `∫ τ in [0, τ_max], |u τ|`. -/
theorem norm_ageLpSpace_eq (τ_max : ℝ) (u : AgeLpSpace τ_max) :
    ‖u‖ = ∫ τ in Icc 0 τ_max, |u τ| := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  simp only [Real.norm_eq_abs, AgeMeasure]

/-- The `L¹` norm of a difference `u - v` in `AgeLpSpace τ_max` equals the integral of `|u - v|`. -/
theorem norm_ageLpSpace_sub_eq (τ_max : ℝ) (u v : AgeLpSpace τ_max) :
    ‖u - v‖ = ∫ τ in Icc 0 τ_max, |u τ - v τ| := by
  rw [norm_ageLpSpace_eq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v] with τ hτ
  rw [hτ, Pi.sub_apply]

/-- Product `ℓ¹` norm identity `‖z‖ = |z.fst| + ‖z.snd‖` on `PreyPredatorSpace τ_max`. -/
theorem norm_preyPredatorSpace_eq (τ_max : ℝ) (z : PreyPredatorSpace τ_max) :
    ‖z‖ = |z.fst| + ‖z.snd‖ := by
  rw [WithLp.prod_norm_eq_add (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

/-- Explicit norm formula `‖(x, u)‖ = |x| + ∫ τ in [0, τ_max], |u τ|` on `PreyPredatorSpace`. -/
theorem norm_preyPredatorSpace_eq_abs_add_integral (τ_max : ℝ) (z : PreyPredatorSpace τ_max) :
    ‖z‖ = |z.fst| + ∫ τ in Icc 0 τ_max, |z.snd τ| := by
  rw [norm_preyPredatorSpace_eq, norm_ageLpSpace_eq]

/-- Prey coordinate bound `|z.fst| ≤ ‖z‖` on `PreyPredatorSpace τ_max`. -/
theorem abs_fst_le_norm_preyPredatorSpace (τ_max : ℝ) (z : PreyPredatorSpace τ_max) :
    |z.fst| ≤ ‖z‖ := by
  rw [norm_preyPredatorSpace_eq]; linarith [norm_nonneg z.snd]

/-- Predator `L¹`-coordinate bound `‖z.snd‖ ≤ ‖z‖` on `PreyPredatorSpace τ_max`. -/
theorem norm_snd_le_norm_preyPredatorSpace (τ_max : ℝ) (z : PreyPredatorSpace τ_max) :
    ‖z.snd‖ ≤ ‖z‖ := by
  rw [norm_preyPredatorSpace_eq]; linarith [abs_nonneg z.fst]

/-- `PreyPredatorSpace τ_max` is a Banach space equipped with norm `|x| + ∫_[0, τ_max] |u|`. -/
theorem lemma_banach_preyPredatorSpace (τ_max : ℝ) :
    CompleteSpace (PreyPredatorSpace τ_max) ∧
      ∀ z : PreyPredatorSpace τ_max,
        ‖z‖ = |z.fst| + ∫ τ in Icc 0 τ_max, |z.snd τ| :=
  ⟨inferInstance, norm_preyPredatorSpace_eq_abs_add_integral τ_max⟩

/-! ## Appendices A.3–A.4: Evolution Operator `rhsOp`, Local Lipschitz Bound & Linear Growth
(Lemma A.3, Eqs. (A-5)–(A-8)) -/

/-- Prey evolution component `f₁(x, u)` on `PreyPredatorSpace τ_max`. -/
@[nolint defsWithUnderscore]
noncomputable def rhsF1 (r a s b τ_star τ_max : ℝ) (z : PreyPredatorSpace τ_max) : ℝ :=
  z.fst * (r - a * z.fst +
    s * (∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, z.snd τ) -
    b * (∫ τ in Ici τ_star ∩ Icc 0 τ_max, z.snd τ))
/-- Function-level unfolding of `rhsF1`. -/
theorem rhsF1_def (r a s b τ_star τ_max : ℝ) :
    rhsF1 r a s b τ_star τ_max = fun z ↦
      z.fst * (r - a * z.fst +
        s * (∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, z.snd τ) -
        b * (∫ τ in Ici τ_star ∩ Icc 0 τ_max, z.snd τ)) := by rfl
/-- Explicit formula for `rhsF1`. -/
theorem rhsF1_apply (r a s b τ_star τ_max : ℝ) (z : PreyPredatorSpace τ_max) :
    rhsF1 r a s b τ_star τ_max z =
      z.fst * (r - a * z.fst +
        s * (∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, z.snd τ) -
        b * (∫ τ in Ici τ_star ∩ Icc 0 τ_max, z.snd τ)) := by rfl

/-- `rhsF1` vanishes at the origin `0 : PreyPredatorSpace τ_max`. -/
@[simp] theorem rhsF1_zero (r a s b τ_star τ_max : ℝ) :
    rhsF1 r a s b τ_star τ_max 0 = 0 := by simp [rhsF1_apply]

/-- When `z.snd` agrees almost everywhere on `[0, τ_max]` with a function `u` vanishing above
`τ_max` and `0 ≤ τ_star`, `rhsF1` coincides with `preyRhs`. -/
theorem rhsF1_eq_preyRhs_of_ae_eq {r a s b τ_star τ_max : ℝ} {z : PreyPredatorSpace τ_max}
    {u : ℝ → ℝ} (hτ_star : 0 ≤ τ_star) (hu_supp : ∀ τ, τ_max < τ → u τ = 0)
    (hz : (z.snd : ℝ → ℝ) =ᵐ[AgeMeasure τ_max] u) :
    rhsF1 r a s b τ_star τ_max z = preyRhs r a s b τ_star z.fst u := by
  have hint_eq : ∀ S : Set ℝ, MeasurableSet S → (∀ τ ∈ S, 0 ≤ τ) →
      (∫ τ in S ∩ Icc 0 τ_max, z.snd τ) = ∫ τ in S, u τ := by
    intro S hS hS_nonneg
    have hae_sub : (z.snd : ℝ → ℝ) =ᵐ[volume.restrict (S ∩ Icc 0 τ_max)] u :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hz
    rw [integral_congr_ae hae_sub, ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun hS fun τ hτS ↦ ?_
    by_cases hτIcc : τ ∈ Icc 0 τ_max
    · exact indicator_of_mem hτIcc u
    · rw [indicator_of_notMem hτIcc]
      exact (hu_supp τ (lt_of_not_ge fun hle ↦ hτIcc ⟨hS_nonneg τ hτS, hle⟩)).symm
  rw [rhsF1_apply, preyRhs_apply, preyGrowthRate_apply, juvenilePop_apply, adultPop_apply,
    hint_eq (Ico 0 τ_star) measurableSet_Ico (fun _ hτ ↦ hτ.1),
    hint_eq (Ici τ_star) measurableSet_Ici (fun _ hτ ↦ hτ_star.trans hτ)]

/-- Bridge lemma: for `u` in `L¹([0, τ_max])` supported on `(-∞, τ_max]` with `0 ≤ τ_star` and
`z.snd = hu.toLp u`, `rhsF1` equals `preyRhs`. -/
theorem rhsF1_eq_preyRhs {r a s b τ_star τ_max : ℝ} {z : PreyPredatorSpace τ_max}
    {u : ℝ → ℝ} (hτ_star : 0 ≤ τ_star) (hu : MemLp u 1 (AgeMeasure τ_max))
    (hu_supp : ∀ τ, τ_max < τ → u τ = 0) (hz : z.snd = hu.toLp u) :
    rhsF1 r a s b τ_star τ_max z = preyRhs r a s b τ_star z.fst u :=
  rhsF1_eq_preyRhs_of_ae_eq hτ_star hu_supp (hz ▸ hu.coeFn_toLp)

/-- Predator mortality multiplication operator `f₂(x, u) = -μ(x, ·) u` on `AgeLpSpace τ_max`. -/
@[nolint defsWithUnderscore]
noncomputable def rhsF2 (g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ)
    (z : PreyPredatorSpace τ_max) : AgeLpSpace τ_max :=
  @dite _ (MemLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ) 1 (AgeMeasure τ_max))
    (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ))
    (fun _ ↦ 0)
/-- Function-level unfolding of `rhsF2`. -/
theorem rhsF2_def (g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ) :
    rhsF2 g μ_M ρ ν τ_star τ_max μ_B = fun z ↦
      @dite _
        (MemLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ) 1 (AgeMeasure τ_max))
        (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ))
        (fun _ ↦ 0) := by rfl
/-- Explicit formula for `rhsF2`. -/
theorem rhsF2_apply (g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ) (z : PreyPredatorSpace τ_max) :
    rhsF2 g μ_M ρ ν τ_star τ_max μ_B z =
      @dite _
        (MemLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ) 1 (AgeMeasure τ_max))
        (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ))
        (fun _ ↦ 0) := by rfl

/-- When `μ_B` is continuous on `[0, τ_max]`, `-deathRate ... z.fst · * z.snd ·` belongs to
`L¹([0, τ_max])`. -/
theorem memLp_neg_deathRate_mul {g μ_M ρ ν τ_star τ_max : ℝ} {μ_B : ℝ → ℝ}
    (hμB : ContinuousOn μ_B (Icc 0 τ_max)) (z : PreyPredatorSpace τ_max) :
    MemLp (fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ) 1 (AgeMeasure τ_max) := by
  let m : ℝ → ℝ := fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ
  have hcont_juv : Continuous (smoothJuvenileIndicator ν τ_star) :=
    (contDiff_smoothJuvenileIndicator ν τ_star (n := 0)).continuous
  have hm_cont : ContinuousOn m (Icc 0 τ_max) :=
    ((((continuousOn_const.mul hcont_juv.continuousOn).add hμB).add continuousOn_const).congr
      fun τ _ ↦ deathRate_apply g μ_M ρ ν τ_star μ_B z.fst τ).neg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  have hm_meas : AEStronglyMeasurable m (AgeMeasure τ_max) :=
    hm_cont.aestronglyMeasurable measurableSet_Icc
  have hu_int : Integrable z.snd (AgeMeasure τ_max) := integrableOn_ageLpSpace τ_max z.snd
  rw [memLp_one_iff_integrable]
  refine Integrable.mono' (hu_int.norm.const_mul C) (hm_meas.mul hu_int.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun τ hτ ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC τ hτ) (norm_nonneg _)

/-- Almost-everywhere evaluation of `rhsF2` on `[0, τ_max]` when `μ_B` is continuous. -/
theorem rhsF2_coe_ae {g μ_M ρ ν τ_star τ_max : ℝ} {μ_B : ℝ → ℝ}
    (hμB : ContinuousOn μ_B (Icc 0 τ_max)) (z : PreyPredatorSpace τ_max) :
    (rhsF2 g μ_M ρ ν τ_star τ_max μ_B z : ℝ → ℝ) =ᵐ[AgeMeasure τ_max]
      fun τ ↦ -deathRate g μ_M ρ ν τ_star μ_B z.fst τ * z.snd τ := by
  rw [rhsF2_apply]
  split_ifs with h
  · exact h.coeFn_toLp
  · exact absurd (memLp_neg_deathRate_mul hμB z) h

/-- `rhsF2` vanishes at the origin `0 : PreyPredatorSpace τ_max`. -/
@[simp] theorem rhsF2_zero (g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ) :
    rhsF2 g μ_M ρ ν τ_star τ_max μ_B 0 = 0 := by
  rw [rhsF2_apply]
  split_ifs with h
  · rw [Lp.ext_iff]
    refine h.coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 1 (AgeMeasure τ_max)] with τ hτ
    rw [WithLp.zero_snd] at *; rw [hτ, Pi.zero_apply, mul_zero]
  · rfl

/-- Combined right-hand side operator `F(x, u) = (f₁(x, u), f₂(x, u))` on `PreyPredatorSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def rhsOp (r a s b g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ)
    (z : PreyPredatorSpace τ_max) : PreyPredatorSpace τ_max :=
  WithLp.toLp 1 (rhsF1 r a s b τ_star τ_max z, rhsF2 g μ_M ρ ν τ_star τ_max μ_B z)
/-- Function-level unfolding of `rhsOp`. -/
theorem rhsOp_def (r a s b g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ) :
    rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B = fun z ↦
      WithLp.toLp 1 (rhsF1 r a s b τ_star τ_max z, rhsF2 g μ_M ρ ν τ_star τ_max μ_B z) := by rfl
/-- Explicit formula for `rhsOp`. -/
theorem rhsOp_apply (r a s b g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ)
    (z : PreyPredatorSpace τ_max) :
    rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z =
      WithLp.toLp 1 (rhsF1 r a s b τ_star τ_max z, rhsF2 g μ_M ρ ν τ_star τ_max μ_B z) := by rfl
/-- First coordinate of `rhsOp`. -/
@[simp] theorem rhsOp_fst (r a s b g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ)
    (z : PreyPredatorSpace τ_max) :
    (rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z).fst = rhsF1 r a s b τ_star τ_max z := by rfl
/-- Second coordinate of `rhsOp`. -/
@[simp] theorem rhsOp_snd (r a s b g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ)
    (z : PreyPredatorSpace τ_max) :
    (rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z).snd = rhsF2 g μ_M ρ ν τ_star τ_max μ_B z := by rfl
/-- `rhsOp` maps the origin `(0, 0)` to `(0, 0)`. -/
@[simp] theorem rhsOp_zero (r a s b g μ_M ρ ν τ_star τ_max : ℝ) (μ_B : ℝ → ℝ) :
    rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B 0 = 0 := by
  rw [rhsOp_apply, rhsF1_zero, rhsF2_zero]; rfl

/-- Explicit local Lipschitz constant `L_{F, R}` for `rhsOp` on the ball of radius `R`. -/
@[nolint defsWithUnderscore]
noncomputable def rhsLipschitzConst (r a s b g μ_M ρ M_B R : ℝ) : ℝ :=
  |r| + M_B + R * (2 * |a| + max |s| |b| + |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) +
    |μ_M| * Real.exp (|ρ| * R)
/-- Function-level unfolding of `rhsLipschitzConst`. -/
theorem rhsLipschitzConst_def :
    rhsLipschitzConst = fun (r a s b g μ_M ρ M_B R : ℝ) ↦
      |r| + M_B + R * (2 * |a| + max |s| |b| + |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) +
        |μ_M| * Real.exp (|ρ| * R) := by rfl
/-- Explicit formula for `rhsLipschitzConst`. -/
@[simp] theorem rhsLipschitzConst_apply (r a s b g μ_M ρ M_B R : ℝ) :
    rhsLipschitzConst r a s b g μ_M ρ M_B R =
      |r| + M_B + R * (2 * |a| + max |s| |b| + |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) +
        |μ_M| * Real.exp (|ρ| * R) := by rfl

/-- Nonnegativity of `rhsLipschitzConst` for nonnegative bound `M_B` and radius `R`. -/
theorem rhsLipschitzConst_nonneg (r a s b g μ_M ρ : ℝ) {M_B R : ℝ}
    (hMB : 0 ≤ M_B) (hR : 0 ≤ R) :
    0 ≤ rhsLipschitzConst r a s b g μ_M ρ M_B R := by
  rw [rhsLipschitzConst_apply]
  have hmax : 0 ≤ max |s| |b| := le_trans (abs_nonneg s) (le_max_left |s| |b|)
  positivity

/-- Specialization of `rhsLipschitzConst` when model parameters are nonnegative. -/
theorem rhsLipschitzConst_of_nonneg {r a s b g μ_M ρ : ℝ} (M_B R : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hμM : 0 ≤ μ_M) (hρ : 0 ≤ ρ) :
    rhsLipschitzConst r a s b g μ_M ρ M_B R =
      r + M_B + R * (2 * a + max s b + g + μ_M * ρ * Real.exp (ρ * R)) +
        μ_M * Real.exp (ρ * R) := by
  rw [rhsLipschitzConst_apply, abs_of_nonneg hr, abs_of_nonneg ha, abs_of_nonneg hs,
    abs_of_nonneg hb, abs_of_nonneg hg, abs_of_nonneg hμM, abs_of_nonneg hρ]

/-- Monotonicity of `rhsLipschitzConst` with respect to the ball radius `R ≥ 0`. -/
theorem rhsLipschitzConst_mono_radius (r a s b g μ_M ρ M_B : ℝ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    rhsLipschitzConst r a s b g μ_M ρ M_B R₁ ≤ rhsLipschitzConst r a s b g μ_M ρ M_B R₂ := by
  rw [rhsLipschitzConst_apply, rhsLipschitzConst_apply]
  have hexp : Real.exp (|ρ| * R₁) ≤ Real.exp (|ρ| * R₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR (abs_nonneg ρ))
  have hmax : 0 ≤ max |s| |b| := le_trans (abs_nonneg s) (le_max_left |s| |b|)
  have hinner₁ : 0 ≤ 2 * |a| + max |s| |b| + |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R₁) := by
    positivity
  have hinner_le :
      2 * |a| + max |s| |b| + |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R₁) ≤
        2 * |a| + max |s| |b| + |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R₂) := by gcongr
  have hmul := mul_le_mul hR hinner_le hinner₁ (hR₁.trans hR)
  have hexp_mul := mul_le_mul_of_nonneg_left hexp (abs_nonneg μ_M)
  linarith

/-- Sum of juvenile and adult sub-interval integral magnitudes is bounded by the full `L¹` integral
over `[0, τ_max]`. -/
private lemma abs_juvenile_add_abs_adult_integral_le {τ_star τ_max : ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc 0 τ_max) volume) :
    |∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, w τ| + |∫ τ in Ici τ_star ∩ Icc 0 τ_max, w τ| ≤
      ∫ τ in Icc 0 τ_max, |w τ| := by
  let S₁ : Set ℝ := Ico 0 τ_star ∩ Icc 0 τ_max
  let S₂ : Set ℝ := Ici τ_star ∩ Icc 0 τ_max
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.1.2
  have hw_abs : IntegrableOn (fun τ ↦ |w τ|) (Icc 0 τ_max) volume := hw.norm
  have h1 : |∫ τ in S₁, w τ| ≤ ∫ τ in S₁, |w τ| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm w
  have h2 : |∫ τ in S₂, w τ| ≤ ∫ τ in S₂, |w τ| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm w
  have hunion : (∫ τ in S₁, |w τ|) + (∫ τ in S₂, |w τ|) = ∫ τ in S₁ ∪ S₂, |w τ| :=
    (setIntegral_union hdisj (measurableSet_Ici.inter measurableSet_Icc)
      (hw_abs.mono_set inter_subset_right) (hw_abs.mono_set inter_subset_right)).symm
  have hmono : ∫ τ in S₁ ∪ S₂, |w τ| ≤ ∫ τ in Icc 0 τ_max, |w τ| :=
    setIntegral_mono_set hw_abs (Filter.Eventually.of_forall fun τ ↦ abs_nonneg (w τ))
      (Filter.Eventually.of_forall (union_subset inter_subset_right inter_subset_right))
  linarith

/-- Mean-value Lipschitz bound for `x ↦ exp(-ρ x)` on `[-R, R]`. -/
private lemma abs_exp_neg_mul_sub_le {ρ R x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |Real.exp (-ρ * x) - Real.exp (-ρ * y)| ≤ |ρ| * Real.exp (|ρ| * R) * |x - y| := by
  let f : ℝ → ℝ := fun ξ ↦ Real.exp (-ρ * ξ)
  let f' : ℝ → ℝ := fun ξ ↦ Real.exp (-ρ * ξ) * (-ρ)
  have hf_deriv : ∀ ξ ∈ Icc (-R) R, HasDerivWithinAt f (f' ξ) (Icc (-R) R) ξ := fun ξ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -ρ * s) (-ρ) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-ρ)
    exact hlin.exp.hasDerivWithinAt
  have hbound : ∀ ξ ∈ Icc (-R) R, ‖f' ξ‖ ≤ |ρ| * Real.exp (|ρ| * R) := fun ξ hξ ↦ by
    have hexp_ξ : Real.exp (-ρ * ξ) ≤ Real.exp (|ρ| * R) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hξ) (abs_nonneg ρ)))
    dsimp [f']; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_left hexp_ξ (abs_nonneg ρ)
  simpa only [f, Real.norm_eq_abs] using
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hbound
      (abs_le.mp hy) (abs_le.mp hx)

private lemma abs_weighted_diff_le (s b c p q : ℝ) :
    |s * c * p - b * c * q| ≤ max |s| |b| * |c| * (|p| + |q|) := by
  calc
    |s * c * p - b * c * q| ≤ |s * c * p| + |b * c * q| := abs_sub _ _
    _ = |s| * |c| * |p| + |b| * |c| * |q| := by simp only [abs_mul]
    _ ≤ max |s| |b| * |c| * |p| + max |s| |b| * |c| * |q| :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (abs_nonneg c)) (abs_nonneg p))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (abs_nonneg c)) (abs_nonneg q))
    _ = max |s| |b| * |c| * (|p| + |q|) := by ring

/-- Local Lipschitz estimate for the prey right-hand side `rhsF1` on the ball of radius `R`. -/
theorem abs_rhsF1_sub_le (r a s b τ_star τ_max : ℝ) {R : ℝ} {z₁ z₂ : PreyPredatorSpace τ_max}
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    |rhsF1 r a s b τ_star τ_max z₁ - rhsF1 r a s b τ_star τ_max z₂| ≤
      |z₁.fst - z₂.fst| * (|r| + 2 * |a| * R) +
        max |s| |b| * R * (|z₁.fst - z₂.fst| + ‖z₁.snd - z₂.snd‖) := by
  have hR : 0 ≤ R := le_trans (norm_nonneg z₁) hz₁
  have hx₁ : |z₁.fst| ≤ R := (abs_fst_le_norm_preyPredatorSpace τ_max z₁).trans hz₁
  have hx₂ : |z₂.fst| ≤ R := (abs_fst_le_norm_preyPredatorSpace τ_max z₂).trans hz₂
  have hv : ‖z₂.snd‖ ≤ R := (norm_snd_le_norm_preyPredatorSpace τ_max z₂).trans hz₂
  set u₁ := ∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, z₁.snd τ
  set u₂ := ∫ τ in Ici τ_star ∩ Icc 0 τ_max, z₁.snd τ
  set v₁ := ∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, z₂.snd τ
  set v₂ := ∫ τ in Ici τ_star ∩ Icc 0 τ_max, z₂.snd τ
  set d₁ := u₁ - v₁
  set d₂ := u₂ - v₂
  have halg : rhsF1 r a s b τ_star τ_max z₁ - rhsF1 r a s b τ_star τ_max z₂ =
      (z₁.fst - z₂.fst) * (r - a * (z₁.fst + z₂.fst)) +
        (s * z₁.fst * d₁ - b * z₁.fst * d₂) +
        (s * (z₁.fst - z₂.fst) * v₁ - b * (z₁.fst - z₂.fst) * v₂) := by
    rw [rhsF1_apply, rhsF1_apply]
    change z₁.fst * (r - a * z₁.fst + s * u₁ - b * u₂) -
        z₂.fst * (r - a * z₂.fst + s * v₁ - b * v₂) = _
    dsimp [d₁, d₂]; ring
  let diffLp : AgeLpSpace τ_max := z₁.snd - z₂.snd
  have hsub_int : ∀ S : Set ℝ, S ⊆ Icc 0 τ_max →
      (∫ τ in S, z₁.snd τ) - (∫ τ in S, z₂.snd τ) = ∫ τ in S, diffLp τ := fun S hS ↦ by
    rw [← integral_sub ((integrableOn_ageLpSpace τ_max z₁.snd).mono_set hS)
      ((integrableOn_ageLpSpace τ_max z₂.snd).mono_set hS)]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono hS le_rfl)
      (Lp.coeFn_sub z₁.snd z₂.snd).symm)
  have hd_sum : |d₁| + |d₂| ≤ ‖z₁.snd - z₂.snd‖ := by
    rw [show d₁ = ∫ τ in Ico 0 τ_star ∩ Icc 0 τ_max, diffLp τ from hsub_int _ inter_subset_right,
      show d₂ = ∫ τ in Ici τ_star ∩ Icc 0 τ_max, diffLp τ from hsub_int _ inter_subset_right,
      show z₁.snd - z₂.snd = diffLp from rfl, norm_ageLpSpace_eq τ_max diffLp]
    exact abs_juvenile_add_abs_adult_integral_le (integrableOn_ageLpSpace τ_max diffLp)
  have hv_sum : |v₁| + |v₂| ≤ R := by
    refine le_trans ?_ hv; rw [norm_ageLpSpace_eq τ_max z₂.snd]
    exact abs_juvenile_add_abs_adult_integral_le (integrableOn_ageLpSpace τ_max z₂.snd)
  have hlin : |(z₁.fst - z₂.fst) * (r - a * (z₁.fst + z₂.fst))| ≤
      |z₁.fst - z₂.fst| * (|r| + 2 * |a| * R) := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsum : |z₁.fst + z₂.fst| ≤ R + R := (abs_add_le _ _).trans (add_le_add hx₁ hx₂)
    have ha_mul : |a * (z₁.fst + z₂.fst)| ≤ 2 * |a| * R := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg a)]
    linarith [abs_sub r (a * (z₁.fst + z₂.fst))]
  have hmax_nonneg : 0 ≤ max |s| |b| := le_trans (abs_nonneg s) (le_max_left _ _)
  have hquad₁ : |s * z₁.fst * d₁ - b * z₁.fst * d₂| ≤ max |s| |b| * R * ‖z₁.snd - z₂.snd‖ :=
    (abs_weighted_diff_le s b z₁.fst d₁ d₂).trans (by gcongr)
  have hquad₂ : |s * (z₁.fst - z₂.fst) * v₁ - b * (z₁.fst - z₂.fst) * v₂| ≤
      max |s| |b| * R * |z₁.fst - z₂.fst| := by
    refine (abs_weighted_diff_le s b (z₁.fst - z₂.fst) v₁ v₂).trans ?_
    rw [mul_right_comm]; gcongr
  rw [halg]
  linarith [abs_add_le ((z₁.fst - z₂.fst) * (r - a * (z₁.fst + z₂.fst)) +
      (s * z₁.fst * d₁ - b * z₁.fst * d₂))
      (s * (z₁.fst - z₂.fst) * v₁ - b * (z₁.fst - z₂.fst) * v₂),
    abs_add_le ((z₁.fst - z₂.fst) * (r - a * (z₁.fst + z₂.fst)))
      (s * z₁.fst * d₁ - b * z₁.fst * d₂)]

/-- Local Lipschitz estimate for the predator mortality operator `rhsF2` on the ball of radius `R`.
-/
theorem norm_rhsF2_sub_le (g μ_M ρ ν τ_star τ_max : ℝ) {M_B R : ℝ} {μ_B : ℝ → ℝ}
    {z₁ z₂ : PreyPredatorSpace τ_max} (hμB_cont : ContinuousOn μ_B (Icc 0 τ_max))
    (hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B)
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    ‖rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₁ - rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₂‖ ≤
      (|g| * R + M_B + |μ_M| * Real.exp (|ρ| * R)) * ‖z₁.snd - z₂.snd‖ +
        (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * R * |z₁.fst - z₂.fst| := by
  have hx₁ : |z₁.fst| ≤ R := (abs_fst_le_norm_preyPredatorSpace τ_max z₁).trans hz₁
  have hx₂ : |z₂.fst| ≤ R := (abs_fst_le_norm_preyPredatorSpace τ_max z₂).trans hz₂
  have hv : ‖z₂.snd‖ ≤ R := (norm_snd_le_norm_preyPredatorSpace τ_max z₂).trans hz₂
  have hexp₁ : Real.exp (-ρ * z₁.fst) ≤ Real.exp (|ρ| * R) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx₁ (abs_nonneg ρ)))
  have hexp_lip := abs_exp_neg_mul_sub_le (ρ := ρ) hx₁ hx₂
  let C₁ : ℝ := |g| * R + M_B + |μ_M| * Real.exp (|ρ| * R)
  let C₂ : ℝ := (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * |z₁.fst - z₂.fst|
  have hC₂ : 0 ≤ C₂ := by positivity
  have hpt_ae : ∀ᵐ τ ∂(AgeMeasure τ_max),
      |(rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₁ : ℝ → ℝ) τ -
        (rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₂ : ℝ → ℝ) τ| ≤
        C₁ * |(z₁.snd - z₂.snd : AgeLpSpace τ_max) τ| + C₂ * |z₂.snd τ| := by
    filter_upwards [rhsF2_coe_ae hμB_cont z₁, rhsF2_coe_ae hμB_cont z₂,
      Lp.coeFn_sub z₁.snd z₂.snd, ae_restrict_mem measurableSet_Icc] with τ h₁ h₂ hsub hτ
    rw [h₁, h₂, hsub, Pi.sub_apply]
    have hφ : |smoothJuvenileIndicator ν τ_star τ| ≤ 1 := by
      rw [abs_of_nonneg (smoothJuvenileIndicator_nonneg ν τ_star τ)]
      exact smoothJuvenileIndicator_le_one ν τ_star τ
    have hgφ : |g * smoothJuvenileIndicator ν τ_star τ| ≤ |g| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg g) hφ
    let A := g * smoothJuvenileIndicator ν τ_star τ * z₁.fst + μ_B τ +
      μ_M * Real.exp (-ρ * z₁.fst)
    let B := g * smoothJuvenileIndicator ν τ_star τ * (z₁.fst - z₂.fst) +
      μ_M * (Real.exp (-ρ * z₁.fst) - Real.exp (-ρ * z₂.fst))
    have hdecomp : (-deathRate g μ_M ρ ν τ_star μ_B z₁.fst τ * z₁.snd τ) -
        (-deathRate g μ_M ρ ν τ_star μ_B z₂.fst τ * z₂.snd τ) =
        -(A * (z₁.snd τ - z₂.snd τ) + B * z₂.snd τ) := by
      dsimp [A, B]; rw [deathRate_apply, deathRate_apply]; ring
    have hA : |A| ≤ C₁ := by
      have ha1 : |g * smoothJuvenileIndicator ν τ_star τ * z₁.fst| ≤ |g| * R := by
        rw [abs_mul]; exact mul_le_mul hgφ hx₁ (abs_nonneg _) (abs_nonneg g)
      have ha3 : |μ_M * Real.exp (-ρ * z₁.fst)| ≤ |μ_M| * Real.exp (|ρ| * R) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; gcongr
      dsimp [A, C₁]
      linarith [hμB_bdd τ hτ, abs_add_le (g * smoothJuvenileIndicator ν τ_star τ * z₁.fst + μ_B τ)
        (μ_M * Real.exp (-ρ * z₁.fst)),
        abs_add_le (g * smoothJuvenileIndicator ν τ_star τ * z₁.fst) (μ_B τ)]
    have hB : |B| ≤ C₂ := by
      have hb1 : |g * smoothJuvenileIndicator ν τ_star τ * (z₁.fst - z₂.fst)| ≤
          |g| * |z₁.fst - z₂.fst| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgφ (abs_nonneg _)
      have hb2 : |μ_M * (Real.exp (-ρ * z₁.fst) - Real.exp (-ρ * z₂.fst))| ≤
          |μ_M| * (|ρ| * Real.exp (|ρ| * R) * |z₁.fst - z₂.fst|) := by rw [abs_mul]; gcongr
      dsimp [B, C₂]
      linarith [abs_add_le (g * smoothJuvenileIndicator ν τ_star τ * (z₁.fst - z₂.fst))
        (μ_M * (Real.exp (-ρ * z₁.fst) - Real.exp (-ρ * z₂.fst)))]
    rw [hdecomp, abs_neg]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
  have hint_lhs : Integrable
      (fun τ ↦ |(rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₁ : ℝ → ℝ) τ -
        (rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₂ : ℝ → ℝ) τ|) (AgeMeasure τ_max) :=
    ((integrableOn_ageLpSpace τ_max _).sub (integrableOn_ageLpSpace τ_max _)).norm
  have hint_du : Integrable
      (fun τ ↦ |(z₁.snd - z₂.snd : AgeLpSpace τ_max) τ|) (AgeMeasure τ_max) :=
    (integrableOn_ageLpSpace τ_max (z₁.snd - z₂.snd)).norm
  have hint_v : Integrable (fun τ ↦ |z₂.snd τ|) (AgeMeasure τ_max) :=
    (integrableOn_ageLpSpace τ_max z₂.snd).norm
  rw [norm_ageLpSpace_sub_eq]
  calc
    ∫ τ in Icc 0 τ_max,
        |(rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₁ : ℝ → ℝ) τ -
          (rhsF2 g μ_M ρ ν τ_star τ_max μ_B z₂ : ℝ → ℝ) τ|
        ≤ ∫ τ in Icc 0 τ_max,
            (C₁ * |(z₁.snd - z₂.snd : AgeLpSpace τ_max) τ| + C₂ * |z₂.snd τ|) :=
      integral_mono_ae hint_lhs ((hint_du.const_mul C₁).add (hint_v.const_mul C₂)) hpt_ae
    _ = C₁ * ‖z₁.snd - z₂.snd‖ + C₂ * ‖z₂.snd‖ := by
      rw [integral_add (hint_du.const_mul C₁) (hint_v.const_mul C₂), integral_const_mul,
        integral_const_mul, ← norm_ageLpSpace_eq τ_max (z₁.snd - z₂.snd),
        ← norm_ageLpSpace_eq τ_max z₂.snd]
    _ ≤ C₁ * ‖z₁.snd - z₂.snd‖ + C₂ * R :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hC₂)
    _ = (|g| * R + M_B + |μ_M| * Real.exp (|ρ| * R)) * ‖z₁.snd - z₂.snd‖ +
          (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * R * |z₁.fst - z₂.fst| := by
      dsimp [C₁, C₂]; ring

/-- Local Lipschitz bound for the combined evolution operator `rhsOp` on any ball of radius `R`
in `PreyPredatorSpace τ_max`. -/
theorem lemma_lip (r a s b g μ_M ρ ν τ_star τ_max : ℝ) {M_B R : ℝ} {μ_B : ℝ → ℝ}
    {z₁ z₂ : PreyPredatorSpace τ_max} (hR : 0 ≤ R) (hMB : 0 ≤ M_B)
    (hμB_cont : ContinuousOn μ_B (Icc 0 τ_max))
    (hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B)
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    ‖rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z₁ -
        rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z₂‖ ≤
      rhsLipschitzConst r a s b g μ_M ρ M_B R * ‖z₁ - z₂‖ := by
  rw [norm_preyPredatorSpace_eq, norm_preyPredatorSpace_eq,
    WithLp.sub_fst, WithLp.sub_snd, rhsOp_fst, rhsOp_fst, rhsOp_snd, rhsOp_snd,
    WithLp.sub_fst, WithLp.sub_snd, rhsLipschitzConst_apply]
  have hf1 := abs_rhsF1_sub_le r a s b τ_star τ_max hz₁ hz₂
  have hf2 := norm_rhsF2_sub_le g μ_M ρ ν τ_star τ_max hμB_cont hμB_bdd hz₁ hz₂
  set dx := |z₁.fst - z₂.fst|
  set du := ‖z₁.snd - z₂.snd‖
  have hextra_x : 0 ≤ (M_B + |μ_M| * Real.exp (|ρ| * R)) * dx := by positivity
  have hextra_u : 0 ≤ (|r| + R * (2 * |a| + |μ_M| * |ρ| * Real.exp (|ρ| * R))) * du := by
    positivity
  linarith

/-- Metric `LipschitzOnWith` formulation of `lemma_lip` on `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_rhsOp (r a s b g μ_M ρ ν τ_star τ_max : ℝ) {M_B R : ℝ}
    {μ_B : ℝ → ℝ} (hR : 0 ≤ R) (hMB : 0 ≤ M_B)
    (hμB_cont : ContinuousOn μ_B (Icc 0 τ_max))
    (hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B) :
    LipschitzOnWith (Real.toNNReal (rhsLipschitzConst r a s b g μ_M ρ M_B R))
      (rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
  rw [dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (rhsLipschitzConst_nonneg r a s b g μ_M ρ hMB hR)]
  exact lemma_lip r a s b g μ_M ρ ν τ_star τ_max hR hMB hμB_cont hμB_bdd hz₁ hz₂

/-- Linear growth bound `‖F(x, u)‖ ≤ L_{F, R} ‖(x, u)‖` on the ball `‖z‖ ≤ R`. -/
theorem norm_rhsOp_le (r a s b g μ_M ρ ν τ_star τ_max : ℝ) {M_B R : ℝ} {μ_B : ℝ → ℝ}
    {z : PreyPredatorSpace τ_max} (hR : 0 ≤ R) (hMB : 0 ≤ M_B)
    (hμB_cont : ContinuousOn μ_B (Icc 0 τ_max))
    (hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B) (hz : ‖z‖ ≤ R) :
    ‖rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z‖ ≤
      rhsLipschitzConst r a s b g μ_M ρ M_B R * ‖z‖ := by
  have hzero : ‖(0 : PreyPredatorSpace τ_max)‖ ≤ R := by rwa [norm_zero]
  have hlip := lemma_lip r a s b g μ_M ρ ν τ_star τ_max hR hMB hμB_cont hμB_bdd hz hzero
  simpa [rhsOp_zero, sub_zero] using hlip

/-- Uniform radius bound `‖F(x, u)‖ ≤ L_{F, R} R` on the ball `‖z‖ ≤ R`. -/
theorem norm_rhsOp_le_mul_radius (r a s b g μ_M ρ ν τ_star τ_max : ℝ) {M_B R : ℝ}
    {μ_B : ℝ → ℝ} {z : PreyPredatorSpace τ_max} (hR : 0 ≤ R) (hMB : 0 ≤ M_B)
    (hμB_cont : ContinuousOn μ_B (Icc 0 τ_max))
    (hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B) (hz : ‖z‖ ≤ R) :
    ‖rhsOp r a s b g μ_M ρ ν τ_star τ_max μ_B z‖ ≤
      rhsLipschitzConst r a s b g μ_M ρ M_B R * R := by
  refine (norm_rhsOp_le r a s b g μ_M ρ ν τ_star τ_max hR hMB hμB_cont hμB_bdd hz).trans ?_
  exact mul_le_mul_of_nonneg_left hz (rhsLipschitzConst_nonneg r a s b g μ_M ρ hMB hR)

end Papers.arxiv_2502_19748
