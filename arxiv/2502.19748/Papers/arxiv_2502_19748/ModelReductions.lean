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

public import Papers.arxiv_2502_19748.Defs
public import PaperLib.Statistics.Classification.LinearDiscriminant
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# ODE and DDE Reductions, Saturated Rates, and Range-Adjusted LDA

This module formalizes the analytical model reductions, numerical rate specifications, saturated
functional responses, and range-adjusted Linear Discriminant Analysis from Sections 4, 5, 6.1,
7.1–7.2, and Appendix B of Luis Suarez, Maria K. Cameron, William F. Fagan, and Doron Levy,
*A predator-prey model with age-structured role reversal* (`arXiv:2502.19748v2`), proved under
standard Lean axioms:

* **Section 4 (Eqs. (4.1)–(4.12c))**: Age-integrated balance laws `juvenile_balance_law` and
  `adult_balance_law`, sharp-indicator rates `sharpDeathRate` and `sharpBirthRate` with
  subpopulation integrals, age-averaged rates `ageAvgTransition` (`D = ū(τ_star) / y₁` at an
  equilibrium profile `ū`), `ageAvgAdultBirth`, `ageAvgJuvenileDeath`, `ageAvgAdultDeath`,
  reduced ODE `reducedOdeField`, exact closure `reducedOdeField_ageAvg_eq`, and specialization
  `reducedOdeField_eq_llwField`.
* **Section 5 (Eqs. (5.1)–(5.4e))**: Exact log-characteristic derivative
  `hasDerivAt_log_sharpCohort`, `juvenileBaseMortality`, `trapezoidalCohortSurvival` bridged to
  `intervalIntegral.trapezoidalRule`, `g`-corrected compiled DDE flux `compiledDdeMaturationFlux`
  and `ddeField`, initial-time discrepancy `compiledDdeMaturationFlux_zero_lt_init`,
  initial-consistent repair `repairedDdeMaturationFlux`, `t ≥ τ_star` agreement
  `compiledDdeMaturationFlux_eq_repaired_of_ge`, and equilibrium `τ_star`-dependence
  `compiledDdeMaturationFlux_const_eq`.
* **Sections 6.1 and 7.1 (Eq. (6.6), Eqs. (7.1)–(7.2))**: Concrete rates `cutoffBaseBirth`,
  `expBaseDeath`, and `twoStageInitAge` with bounded piecewise `C¹` proofs on `[0, τ_max]`,
  saturated responses `saturatedPreyRhs` and `saturatedBirthRate` (`mul_tanh_div_zero`,
  `abs_mul_tanh_div_le`, `hasDerivAt_mul_tanh_div_zero`, `saturatedBirthRate_le`), and
  dominance/boundedness bounds `saturatedPreyRhs_le`, `saturatedPrey_upper_bound_max`,
  `saturatedPrey_upper_bound`, and `deathRate_expBaseDeath_ge`.
* **Section 7.2 and Appendix B (Eq. (7.3), Appendix B)**: Normalized Latin Hypercube matrix
  `lhsNormalizedMatrix` with `[0, 1]` bounds, affine range decomposition `lhs_range_decomposition`,
  four-category discriminant rank bound `rank_betweenClassScatter_four_categories`, and
  range-adjusted scatter, Fisher–Rayleigh quotient, and generalized eigenvector equivariance.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory PaperLib Set
open scoped Matrix Topology

/-! ## Section 4: Reduction to an ODE -/

private lemma age_interval_balance_law {a b : ℝ} {v v_t v_τ μ : ℝ → ℝ} (hab : a ≤ b)
    (hderiv : ∀ τ ∈ Icc a b, HasDerivAt v (v_τ τ) τ)
    (hvt : IntervalIntegrable v_t volume a b) (hvτ : IntervalIntegrable v_τ volume a b)
    (hpde : ∀ τ ∈ Icc a b, v_t τ + v_τ τ = -μ τ * v τ) :
    (∫ τ in a..b, v_t τ) + v b - v a = -∫ τ in a..b, μ τ * v τ := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hftc : ∫ τ in a..b, v_τ τ = v b - v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hderiv) hvτ
  have hsum : (∫ τ in a..b, v_t τ) + ∫ τ in a..b, v_τ τ = ∫ τ in a..b, -(μ τ * v τ) := by
    rw [← intervalIntegral.integral_add hvt hvτ]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by linarith [hpde τ (huIcc ▸ hτ)]
  rw [intervalIntegral.integral_neg, hftc] at hsum; linarith

/-- Juvenile age-integrated predator balance law on `[0, τ_star]` from integrating
`v_t + v_τ = -μ v` across juvenile ages. -/
theorem juvenile_balance_law {τ_star : ℝ} {v v_t v_τ μ : ℝ → ℝ} (hτ : 0 ≤ τ_star)
    (hderiv : ∀ τ ∈ Icc 0 τ_star, HasDerivAt v (v_τ τ) τ)
    (hvt : IntervalIntegrable v_t volume 0 τ_star) (hvτ : IntervalIntegrable v_τ volume 0 τ_star)
    (hpde : ∀ τ ∈ Icc 0 τ_star, v_t τ + v_τ τ = -μ τ * v τ) :
    (∫ τ in 0..τ_star, v_t τ) + v τ_star - v 0 = -∫ τ in 0..τ_star, μ τ * v τ :=
  age_interval_balance_law hτ hderiv hvt hvτ hpde

/-- Adult age-integrated predator balance law on `[τ_star, τ_max]` when `v τ_max = 0`. -/
theorem adult_balance_law {τ_star τ_max : ℝ} {v v_t v_τ μ : ℝ → ℝ} (hτ : τ_star ≤ τ_max)
    (hderiv : ∀ τ ∈ Icc τ_star τ_max, HasDerivAt v (v_τ τ) τ)
    (hvt : IntervalIntegrable v_t volume τ_star τ_max)
    (hvτ : IntervalIntegrable v_τ volume τ_star τ_max)
    (hpde : ∀ τ ∈ Icc τ_star τ_max, v_t τ + v_τ τ = -μ τ * v τ) (hvanish : v τ_max = 0) :
    (∫ τ in τ_star..τ_max, v_t τ) - v τ_star = -∫ τ in τ_star..τ_max, μ τ * v τ := by
  have h := age_interval_balance_law hτ hderiv hvt hvτ hpde; rw [hvanish] at h; linarith

/-- Sharp-indicator predator mortality rate with exact juvenile cutoff `τ < τ_star`. -/
@[nolint defsWithUnderscore]
noncomputable def sharpDeathRate (g μ_M ρ τ_star : ℝ) (μ_B : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  (if τ < τ_star then g * x else 0) + μ_B τ + μ_M * Real.exp (-ρ * x)
theorem sharpDeathRate_def (g μ_M ρ τ_star : ℝ) (μ_B : ℝ → ℝ) : sharpDeathRate g μ_M ρ τ_star μ_B =
    fun x τ ↦ (if τ < τ_star then g * x else 0) + μ_B τ + μ_M * Real.exp (-ρ * x) := by rfl
@[simp] theorem sharpDeathRate_apply (g μ_M ρ τ_star : ℝ) (μ_B : ℝ → ℝ) (x τ : ℝ) :
    sharpDeathRate g μ_M ρ τ_star μ_B x τ =
      (if τ < τ_star then g * x else 0) + μ_B τ + μ_M * Real.exp (-ρ * x) := by rfl

/-- Sharp-indicator predator birth rate with exact adult cutoff `τ_star ≤ τ`. -/
@[nolint defsWithUnderscore]
noncomputable def sharpBirthRate (k ζ τ_star : ℝ) (B_tilde : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  (if τ_star ≤ τ then k * x else 0) + B_tilde τ * (1 - Real.exp (-ζ * x))
theorem sharpBirthRate_def (k ζ τ_star : ℝ) (B_tilde : ℝ → ℝ) : sharpBirthRate k ζ τ_star B_tilde =
    fun x τ ↦ (if τ_star ≤ τ then k * x else 0) + B_tilde τ * (1 - Real.exp (-ζ * x)) := by rfl
@[simp] theorem sharpBirthRate_apply (k ζ τ_star : ℝ) (B_tilde : ℝ → ℝ) (x τ : ℝ) :
    sharpBirthRate k ζ τ_star B_tilde x τ =
      (if τ_star ≤ τ then k * x else 0) + B_tilde τ * (1 - Real.exp (-ζ * x)) := by rfl

/-- Expansion of the juvenile mortality integral over `[0, τ_star)` under `sharpDeathRate`. -/
theorem integral_sharpDeathRate_juvenile (g μ_M ρ τ_star x : ℝ) {μ_B u : ℝ → ℝ}
    (hu : IntegrableOn u (Ico 0 τ_star) volume)
    (hμu : IntegrableOn (fun τ ↦ μ_B τ * u τ) (Ico 0 τ_star) volume) :
    ∫ τ in Ico 0 τ_star, sharpDeathRate g μ_M ρ τ_star μ_B x τ * u τ =
      g * x * juvenilePop τ_star u + (∫ τ in Ico 0 τ_star, μ_B τ * u τ) +
        μ_M * Real.exp (-ρ * x) * juvenilePop τ_star u := by
  have hcongr : EqOn (fun τ ↦ sharpDeathRate g μ_M ρ τ_star μ_B x τ * u τ)
      (fun τ ↦ (g * x * u τ + μ_B τ * u τ) + μ_M * Real.exp (-ρ * x) * u τ)
      (Ico 0 τ_star) := fun τ hτ ↦ by simp only [sharpDeathRate_apply, hτ.2, ↓reduceIte]; ring
  have h12 : IntegrableOn (fun τ ↦ g * x * u τ + μ_B τ * u τ) (Ico 0 τ_star) volume :=
    (hu.const_mul (g * x)).add hμu
  rw [setIntegral_congr_fun measurableSet_Ico hcongr,
    integral_add h12 (hu.const_mul (μ_M * Real.exp (-ρ * x))),
    integral_add (hu.const_mul (g * x)) hμu, integral_const_mul, integral_const_mul,
    juvenilePop_apply]

/-- Expansion of the adult mortality integral over `[τ_star, ∞)` under `sharpDeathRate`. -/
theorem integral_sharpDeathRate_adult (g μ_M ρ τ_star x : ℝ) {μ_B u : ℝ → ℝ}
    (hu : IntegrableOn u (Ici τ_star) volume)
    (hμu : IntegrableOn (fun τ ↦ μ_B τ * u τ) (Ici τ_star) volume) :
    ∫ τ in Ici τ_star, sharpDeathRate g μ_M ρ τ_star μ_B x τ * u τ =
      (∫ τ in Ici τ_star, μ_B τ * u τ) + μ_M * Real.exp (-ρ * x) * adultPop τ_star u := by
  have hcongr : EqOn (fun τ ↦ sharpDeathRate g μ_M ρ τ_star μ_B x τ * u τ)
      (fun τ ↦ μ_B τ * u τ + μ_M * Real.exp (-ρ * x) * u τ) (Ici τ_star) := fun τ hτ ↦ by
    simp only [sharpDeathRate_apply, not_lt_of_ge hτ, ↓reduceIte, zero_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ici hcongr,
    integral_add hμu (hu.const_mul (μ_M * Real.exp (-ρ * x))), integral_const_mul, adultPop_apply]

/-- Renewal boundary integral expansion over `[0, ∞)` under `sharpBirthRate` when `B_tilde`
vanishes on `[0, τ_star)`. -/
theorem integral_sharpBirthRate (k ζ : ℝ) {τ_star : ℝ} (x : ℝ) {B_tilde u : ℝ → ℝ}
    (hτ : 0 ≤ τ_star) (hB : ∀ τ ∈ Ico 0 τ_star, B_tilde τ = 0)
    (hu : IntegrableOn u (Ici 0) volume)
    (hBu : IntegrableOn (fun τ ↦ B_tilde τ * u τ) (Ici 0) volume) :
    ∫ τ in Ici 0, sharpBirthRate k ζ τ_star B_tilde x τ * u τ =
      k * x * adultPop τ_star u +
        (1 - Real.exp (-ζ * x)) * ∫ τ in Ici τ_star, B_tilde τ * u τ := by
  have hc_j : EqOn (fun τ ↦ 0) (fun τ ↦ sharpBirthRate k ζ τ_star B_tilde x τ * u τ)
      (Ico 0 τ_star) := fun τ hτ' ↦ by simp [sharpBirthRate_apply, not_le_of_gt hτ'.2, hB τ hτ']
  have hc_a : EqOn (fun τ ↦ k * x * u τ + (1 - Real.exp (-ζ * x)) * (B_tilde τ * u τ))
      (fun τ ↦ sharpBirthRate k ζ τ_star B_tilde x τ * u τ) (Ici τ_star) := fun τ hτ' ↦ by
    simp only [sharpBirthRate_apply, mem_Ici.mp hτ', ↓reduceIte]; ring
  have hu_ad : IntegrableOn u (Ici τ_star) volume := hu.mono_set (Ici_subset_Ici.mpr hτ)
  have hBu_ad : IntegrableOn (fun τ ↦ B_tilde τ * u τ) (Ici τ_star) volume :=
    hBu.mono_set (Ici_subset_Ici.mpr hτ)
  have hlin : IntegrableOn (fun τ ↦ k * x * u τ + (1 - Real.exp (-ζ * x)) * (B_tilde τ * u τ))
      (Ici τ_star) volume :=
    (hu_ad.const_mul (k * x)).add (hBu_ad.const_mul (1 - Real.exp (-ζ * x)))
  have hdisj : Disjoint (Ico 0 τ_star) (Ici τ_star) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  rw [← Ico_union_Ici_eq_Ici hτ, setIntegral_union hdisj measurableSet_Ici
      (integrableOn_zero.congr_fun hc_j measurableSet_Ico)
      (hlin.congr_fun hc_a measurableSet_Ici),
    setIntegral_congr_fun measurableSet_Ico hc_j.symm, integral_zero, zero_add,
    setIntegral_congr_fun measurableSet_Ici hc_a.symm,
    integral_add (hu_ad.const_mul (k * x)) (hBu_ad.const_mul (1 - Real.exp (-ζ * x))),
    integral_const_mul, integral_const_mul, adultPop_apply]

/-- Age-averaged maturation transition rate `D = ū(τ_star) / y₁`, evaluated at an equilibrium
profile `ū` in `v2`. -/
@[nolint defsWithUnderscore]
noncomputable def ageAvgTransition (τ_star : ℝ) (u : ℝ → ℝ) : ℝ := u τ_star / juvenilePop τ_star u
theorem ageAvgTransition_def (τ_star : ℝ) :
    ageAvgTransition τ_star = fun u ↦ u τ_star / juvenilePop τ_star u := by rfl
@[simp] theorem ageAvgTransition_apply (τ_star : ℝ) (u : ℝ → ℝ) :
    ageAvgTransition τ_star u = u τ_star / juvenilePop τ_star u := by rfl

/-- Age-averaged adult base birth rate `b₂ = (∫_[τ_star, ∞) B_tilde * u) / y₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ageAvgAdultBirth (τ_star : ℝ) (B_tilde u : ℝ → ℝ) : ℝ :=
  (∫ τ in Ici τ_star, B_tilde τ * u τ) / adultPop τ_star u
theorem ageAvgAdultBirth_def (τ_star : ℝ) (B_tilde : ℝ → ℝ) : ageAvgAdultBirth τ_star B_tilde =
    fun u ↦ (∫ τ in Ici τ_star, B_tilde τ * u τ) / adultPop τ_star u := by rfl
@[simp] theorem ageAvgAdultBirth_apply (τ_star : ℝ) (B_tilde u : ℝ → ℝ) :
    ageAvgAdultBirth τ_star B_tilde u =
      (∫ τ in Ici τ_star, B_tilde τ * u τ) / adultPop τ_star u := by rfl

/-- Age-averaged juvenile base mortality rate `m₁ = (∫_[0, τ_star) μ_B * u) / y₁`. -/
@[nolint defsWithUnderscore]
noncomputable def ageAvgJuvenileDeath (τ_star : ℝ) (μ_B u : ℝ → ℝ) : ℝ :=
  (∫ τ in Ico 0 τ_star, μ_B τ * u τ) / juvenilePop τ_star u
theorem ageAvgJuvenileDeath_def (τ_star : ℝ) (μ_B : ℝ → ℝ) : ageAvgJuvenileDeath τ_star μ_B =
    fun u ↦ (∫ τ in Ico 0 τ_star, μ_B τ * u τ) / juvenilePop τ_star u := by rfl
@[simp] theorem ageAvgJuvenileDeath_apply (τ_star : ℝ) (μ_B u : ℝ → ℝ) :
    ageAvgJuvenileDeath τ_star μ_B u =
      (∫ τ in Ico 0 τ_star, μ_B τ * u τ) / juvenilePop τ_star u := by rfl

/-- Age-averaged adult base mortality rate `m₂ = (∫_[τ_star, ∞) μ_B * u) / y₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ageAvgAdultDeath (τ_star : ℝ) (μ_B u : ℝ → ℝ) : ℝ :=
  (∫ τ in Ici τ_star, μ_B τ * u τ) / adultPop τ_star u
theorem ageAvgAdultDeath_def (τ_star : ℝ) (μ_B : ℝ → ℝ) : ageAvgAdultDeath τ_star μ_B =
    fun u ↦ (∫ τ in Ici τ_star, μ_B τ * u τ) / adultPop τ_star u := by rfl
@[simp] theorem ageAvgAdultDeath_apply (τ_star : ℝ) (μ_B u : ℝ → ℝ) :
    ageAvgAdultDeath τ_star μ_B u =
      (∫ τ in Ici τ_star, μ_B τ * u τ) / adultPop τ_star u := by rfl

/-- Vector field of the reduced stage-structured ODE for `(x, y₁, y₂)` with natural adult
reproduction `b₂` and starvation mortality `μ_M * exp(-ρ x)`. -/
@[nolint defsWithUnderscore]
noncomputable def reducedOdeField (r a s b k g ζ μ_M ρ D b₂ m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![z 0 * (r - a * z 0 + s * z 1 - b * z 2),
    k * z 0 * z 2 + (1 - Real.exp (-ζ * z 0)) * b₂ * z 2 - g * z 0 * z 1 - m₁ * z 1 -
      μ_M * Real.exp (-ρ * z 0) * z 1 - D * z 1,
    D * z 1 - m₂ * z 2 - μ_M * Real.exp (-ρ * z 0) * z 2]
theorem reducedOdeField_def (r a s b k g ζ μ_M ρ D b₂ m₁ m₂ : ℝ) :
    reducedOdeField r a s b k g ζ μ_M ρ D b₂ m₁ m₂ = fun z ↦
      ![z 0 * (r - a * z 0 + s * z 1 - b * z 2),
        k * z 0 * z 2 + (1 - Real.exp (-ζ * z 0)) * b₂ * z 2 - g * z 0 * z 1 - m₁ * z 1 -
          μ_M * Real.exp (-ρ * z 0) * z 1 - D * z 1,
        D * z 1 - m₂ * z 2 - μ_M * Real.exp (-ρ * z 0) * z 2] := by rfl
@[simp] theorem reducedOdeField_apply_zero (r a s b k g ζ μ_M ρ D b₂ m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    reducedOdeField r a s b k g ζ μ_M ρ D b₂ m₁ m₂ z 0 =
      z 0 * (r - a * z 0 + s * z 1 - b * z 2) := by rfl
@[simp] theorem reducedOdeField_apply_one (r a s b k g ζ μ_M ρ D b₂ m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    reducedOdeField r a s b k g ζ μ_M ρ D b₂ m₁ m₂ z 1 =
      k * z 0 * z 2 + (1 - Real.exp (-ζ * z 0)) * b₂ * z 2 - g * z 0 * z 1 - m₁ * z 1 -
        μ_M * Real.exp (-ρ * z 0) * z 1 - D * z 1 := by rfl
@[simp] theorem reducedOdeField_apply_two (r a s b k g ζ μ_M ρ D b₂ m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    reducedOdeField r a s b k g ζ μ_M ρ D b₂ m₁ m₂ z 2 =
      D * z 1 - m₂ * z 2 - μ_M * Real.exp (-ρ * z 0) * z 2 := by rfl

/-- Evaluating `reducedOdeField` at `![x, juvenilePop τ_star u, adultPop τ_star u]` with the four
age-averaged rates reproduces the exact sharp-indicator integro-ODE right-hand sides whenever
`juvenilePop τ_star u ≠ 0` and `adultPop τ_star u ≠ 0`. -/
theorem reducedOdeField_ageAvg_eq (r a s b k g ζ μ_M ρ τ_star x : ℝ) (B_tilde μ_B u : ℝ → ℝ)
    (hy₁ : juvenilePop τ_star u ≠ 0) (hy₂ : adultPop τ_star u ≠ 0) :
    reducedOdeField r a s b k g ζ μ_M ρ (ageAvgTransition τ_star u)
      (ageAvgAdultBirth τ_star B_tilde u) (ageAvgJuvenileDeath τ_star μ_B u)
      (ageAvgAdultDeath τ_star μ_B u) ![x, juvenilePop τ_star u, adultPop τ_star u] =
      ![preyRhs r a s b τ_star x u,
        k * x * adultPop τ_star u +
          (1 - Real.exp (-ζ * x)) * (∫ τ in Ici τ_star, B_tilde τ * u τ) -
          g * x * juvenilePop τ_star u - (∫ τ in Ico 0 τ_star, μ_B τ * u τ) -
          μ_M * Real.exp (-ρ * x) * juvenilePop τ_star u - u τ_star,
        u τ_star - (∫ τ in Ici τ_star, μ_B τ * u τ) -
          μ_M * Real.exp (-ρ * x) * adultPop τ_star u] := by
  ext i; fin_cases i
  · simp [preyRhs_apply, preyGrowthRate_apply]
  · simp; field_simp [hy₁, hy₂]
  · simp [div_mul_cancel₀ _ hy₁, div_mul_cancel₀ _ hy₂]

/-- Setting `μ_M = 0` and `b₂ = 0` reduces `reducedOdeField` identically to `llwField`. -/
theorem reducedOdeField_eq_llwField (r a s b k g ζ ρ D m₁ m₂ : ℝ) :
    reducedOdeField r a s b k g ζ 0 ρ D 0 m₁ m₂ = llwField r a s b k g D m₁ m₂ := by
  ext z i; fin_cases i <;> simp; ring

/-! ## Section 5: Reduction to a Delayed Differential Equation -/

/-- Exact logarithmic derivative along a juvenile cohort characteristic `σ ↦ (t₀ + σ, σ)` for
`s < τ_star` under `sharpDeathRate`, exhibiting the juvenile predation rate `g`. -/
theorem hasDerivAt_log_sharpCohort {g μ_M ρ τ_star t₀ s : ℝ} {μ_B x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hs : s < τ_star) (hu_pos : 0 < u (t₀ + s) s)
    (hderiv : HasDerivAt (fun σ ↦ u (t₀ + σ) σ)
      (-sharpDeathRate g μ_M ρ τ_star μ_B (x (t₀ + s)) s * u (t₀ + s) s) s) :
    HasDerivAt (fun σ ↦ Real.log (u (t₀ + σ) σ))
      (-g * x (t₀ + s) - μ_B s - μ_M * Real.exp (-ρ * x (t₀ + s))) s := by
  refine (hderiv.log hu_pos.ne').congr_deriv ?_
  simp only [sharpDeathRate_apply, hs, ↓reduceIte]; rw [mul_div_cancel_right₀ _ hu_pos.ne']; ring

/-- Total base mortality `M_B = ∫ τ in 0..τ_star, μ_B τ` across juvenile ages. -/
@[nolint defsWithUnderscore]
noncomputable def juvenileBaseMortality (μ_B : ℝ → ℝ) (τ_star : ℝ) : ℝ := ∫ τ in 0..τ_star, μ_B τ
theorem juvenileBaseMortality_def :
    juvenileBaseMortality = fun (μ_B : ℝ → ℝ) (τ_star : ℝ) ↦ ∫ τ in 0..τ_star, μ_B τ := by rfl
@[simp] theorem juvenileBaseMortality_apply (μ_B : ℝ → ℝ) (τ_star : ℝ) :
    juvenileBaseMortality μ_B τ_star = ∫ τ in 0..τ_star, μ_B τ := by rfl

/-- Exponential cohort survival factor obtained by applying the single-panel trapezoidal rule over
an age span of width `τ_star` with prey values `x_start` and `x_end`. -/
@[nolint defsWithUnderscore]
noncomputable def trapezoidalCohortSurvival (rate μ_M ρ τ_star M_B x_start x_end : ℝ) : ℝ :=
  Real.exp (-(rate * τ_star / 2) * (x_start + x_end) - M_B -
    (μ_M * τ_star / 2) * (Real.exp (-ρ * x_start) + Real.exp (-ρ * x_end)))
theorem trapezoidalCohortSurvival_def : trapezoidalCohortSurvival =
    fun rate μ_M ρ τ_star M_B x_start x_end ↦
      Real.exp (-(rate * τ_star / 2) * (x_start + x_end) - M_B -
        (μ_M * τ_star / 2) * (Real.exp (-ρ * x_start) + Real.exp (-ρ * x_end))) := by rfl
@[simp] theorem trapezoidalCohortSurvival_apply (rate μ_M ρ τ_star M_B x_start x_end : ℝ) :
    trapezoidalCohortSurvival rate μ_M ρ τ_star M_B x_start x_end =
      Real.exp (-(rate * τ_star / 2) * (x_start + x_end) - M_B -
        (μ_M * τ_star / 2) * (Real.exp (-ρ * x_start) + Real.exp (-ρ * x_end))) := by rfl

/-- Algebraic identity equating the single-panel `intervalIntegral.trapezoidalRule` approximation
along `s ↦ t - τ_star + s` on `[0, τ_star]` to the exponent of `trapezoidalCohortSurvival`. -/
theorem trapezoidalCohortSurvival_exponent_eq_trapezoidalRule
    (rate μ_M ρ τ_star M_B t : ℝ) (x : ℝ → ℝ) :
    -((rate * intervalIntegral.trapezoidalRule (fun s ↦ x (t - τ_star + s)) 0 τ_star) + M_B +
        μ_M * intervalIntegral.trapezoidalRule
          (fun s ↦ Real.exp (-ρ * x (t - τ_star + s))) 0 τ_star) =
      -(rate * τ_star / 2) * (x (t - τ_star) + x t) - M_B -
        (μ_M * τ_star / 2) * (Real.exp (-ρ * x (t - τ_star)) + Real.exp (-ρ * x t)) := by
  rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def]
  simp only [add_zero, sub_add_cancel]; ring

/-- Compiled DDE maturation flux formula for `u(t, τ_star)` across `τ_star ≤ t` and `t < τ_star`,
using juvenile predation rate `g` in the cohort survival exponent. -/
@[nolint defsWithUnderscore]
noncomputable def compiledDdeMaturationFlux (k g ζ μ_M ρ τ_star b₂ M_B : ℝ)
    (u₀ x y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if τ_star ≤ t then
    (k * x (t - τ_star) * y₂ (t - τ_star) +
      (1 - Real.exp (-ζ * x (t - τ_star))) * b₂ * y₂ (t - τ_star)) *
      trapezoidalCohortSurvival g μ_M ρ τ_star M_B (x (t - τ_star)) (x t)
  else u₀ (τ_star - t) * trapezoidalCohortSurvival g μ_M ρ τ_star M_B (x (τ_star - t)) (x t)
theorem compiledDdeMaturationFlux_def (k g ζ μ_M ρ τ_star b₂ M_B : ℝ) (u₀ x y₂ : ℝ → ℝ) :
    compiledDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ M_B u₀ x y₂ = fun t ↦
      if τ_star ≤ t then
        (k * x (t - τ_star) * y₂ (t - τ_star) +
          (1 - Real.exp (-ζ * x (t - τ_star))) * b₂ * y₂ (t - τ_star)) *
          trapezoidalCohortSurvival g μ_M ρ τ_star M_B (x (t - τ_star)) (x t)
      else u₀ (τ_star - t) *
        trapezoidalCohortSurvival g μ_M ρ τ_star M_B (x (τ_star - t)) (x t) := by rfl
@[simp] theorem compiledDdeMaturationFlux_apply (k g ζ μ_M ρ τ_star b₂ M_B : ℝ)
    (u₀ x y₂ : ℝ → ℝ) (t : ℝ) :
    compiledDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ M_B u₀ x y₂ t =
      if τ_star ≤ t then
        (k * x (t - τ_star) * y₂ (t - τ_star) +
          (1 - Real.exp (-ζ * x (t - τ_star))) * b₂ * y₂ (t - τ_star)) *
          trapezoidalCohortSurvival g μ_M ρ τ_star M_B (x (t - τ_star)) (x t)
      else u₀ (τ_star - t) *
        trapezoidalCohortSurvival g μ_M ρ τ_star M_B (x (τ_star - t)) (x t) := by rfl

/-- Vector field of the three-component DDE system for `(x, y₁, y₂)` driven by `flux`. -/
@[nolint defsWithUnderscore]
noncomputable def ddeField (r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 0 * (r - a * z 0 + s * z 1 - b * z 2),
    k * z 0 * z 2 + (1 - Real.exp (-ζ * z 0)) * b₂ * z 2 - g * z 0 * z 1 - m₁ * z 1 -
      μ_M * Real.exp (-ρ * z 0) * z 1 - flux,
    -m₂ * z 2 - μ_M * Real.exp (-ρ * z 0) * z 2 + flux]
theorem ddeField_def (r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux : ℝ) :
    ddeField r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux = fun z ↦
      ![z 0 * (r - a * z 0 + s * z 1 - b * z 2),
        k * z 0 * z 2 + (1 - Real.exp (-ζ * z 0)) * b₂ * z 2 - g * z 0 * z 1 - m₁ * z 1 -
          μ_M * Real.exp (-ρ * z 0) * z 1 - flux,
        -m₂ * z 2 - μ_M * Real.exp (-ρ * z 0) * z 2 + flux] := by rfl
@[simp] theorem ddeField_apply_zero (r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux : ℝ) (z : Fin 3 → ℝ) :
    ddeField r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux z 0 =
      z 0 * (r - a * z 0 + s * z 1 - b * z 2) := by rfl
@[simp] theorem ddeField_apply_one (r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux : ℝ) (z : Fin 3 → ℝ) :
    ddeField r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux z 1 =
      k * z 0 * z 2 + (1 - Real.exp (-ζ * z 0)) * b₂ * z 2 - g * z 0 * z 1 - m₁ * z 1 -
        μ_M * Real.exp (-ρ * z 0) * z 1 - flux := by rfl
@[simp] theorem ddeField_apply_two (r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux : ℝ) (z : Fin 3 → ℝ) :
    ddeField r a s b k g ζ μ_M ρ b₂ m₁ m₂ flux z 2 =
      -m₂ * z 2 - μ_M * Real.exp (-ρ * z 0) * z 2 + flux := by rfl

/-- Substituting `flux = D * z 1` into `ddeField` recovers `reducedOdeField`. -/
theorem ddeField_eq_reducedOdeField (r a s b k g ζ μ_M ρ D b₂ m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    ddeField r a s b k g ζ μ_M ρ b₂ m₁ m₂ (D * z 1) z =
      reducedOdeField r a s b k g ζ μ_M ρ D b₂ m₁ m₂ z := by ext i; fin_cases i <;> simp; ring

/-- Genuine-carrier initial-time discrepancy for `compiledDdeMaturationFlux`: for any
`IsCharacteristicSolution` with `0 < τ_star`, `0 < μ_M`, `0 ≤ g`, `0 ≤ M_B`, `0 ≤ x 0`,
`0 ≤ x τ_star`, and `0 < u₀ τ_star`, `u 0 τ_star = u₀ τ_star` while `compiledDdeMaturationFlux` at
`t = 0` is strictly smaller than `u 0 τ_star`. -/
theorem compiledDdeMaturationFlux_zero_lt_init
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ} (b₂ : ℝ) {M_B : ℝ}
    {B_tilde μ_B u₀ x : ℝ → ℝ} (y₂ : ℝ → ℝ) {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hτ : 0 < τ_star) (hμM : 0 < μ_M) (hg : 0 ≤ g) (hMB : 0 ≤ M_B)
    (hx₀ : 0 ≤ x 0) (hxτ : 0 ≤ x τ_star) (hu₀ : 0 < u₀ τ_star) :
    u 0 τ_star = u₀ τ_star ∧
      compiledDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ M_B u₀ x y₂ 0 < u 0 τ_star := by
  have hinit : u 0 τ_star = u₀ τ_star := hsol.predator_init hτ.le
  refine ⟨hinit, ?_⟩
  rw [hinit, compiledDdeMaturationFlux_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ)), sub_zero,
    trapezoidalCohortSurvival_apply]
  have hg_nn : 0 ≤ (g * τ_star / 2) * (x τ_star + x 0) :=
    mul_nonneg (div_nonneg (mul_nonneg hg hτ.le) zero_le_two) (add_nonneg hxτ hx₀)
  have hμ_pos : 0 < (μ_M * τ_star / 2) * (Real.exp (-ρ * x τ_star) + Real.exp (-ρ * x 0)) :=
    mul_pos (div_pos (mul_pos hμM hτ) zero_lt_two) (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hexp_lt : Real.exp (-(g * τ_star / 2) * (x τ_star + x 0) - M_B -
      (μ_M * τ_star / 2) * (Real.exp (-ρ * x τ_star) + Real.exp (-ρ * x 0))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  simpa using mul_lt_mul_of_pos_left hexp_lt hu₀

/-- Repaired DDE maturation flux integrating along `s ↦ (s, τ_star - t + s)` over `[0, t]` with
juvenile predation rate `g` for `t < τ_star`. -/
@[nolint defsWithUnderscore]
noncomputable def repairedDdeMaturationFlux (k g ζ μ_M ρ τ_star b₂ : ℝ)
    (μ_B u₀ x y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if τ_star ≤ t then
    (k * x (t - τ_star) * y₂ (t - τ_star) +
      (1 - Real.exp (-ζ * x (t - τ_star))) * b₂ * y₂ (t - τ_star)) *
      trapezoidalCohortSurvival g μ_M ρ τ_star (juvenileBaseMortality μ_B τ_star)
        (x (t - τ_star)) (x t)
  else u₀ (τ_star - t) *
    trapezoidalCohortSurvival g μ_M ρ t (∫ τ in (τ_star - t)..τ_star, μ_B τ) (x 0) (x t)
theorem repairedDdeMaturationFlux_def (k g ζ μ_M ρ τ_star b₂ : ℝ) (μ_B u₀ x y₂ : ℝ → ℝ) :
    repairedDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ μ_B u₀ x y₂ = fun t ↦
      if τ_star ≤ t then
        (k * x (t - τ_star) * y₂ (t - τ_star) +
          (1 - Real.exp (-ζ * x (t - τ_star))) * b₂ * y₂ (t - τ_star)) *
          trapezoidalCohortSurvival g μ_M ρ τ_star (juvenileBaseMortality μ_B τ_star)
            (x (t - τ_star)) (x t)
      else u₀ (τ_star - t) *
        trapezoidalCohortSurvival g μ_M ρ t (∫ τ in (τ_star - t)..τ_star, μ_B τ)
          (x 0) (x t) := by rfl
@[simp] theorem repairedDdeMaturationFlux_apply (k g ζ μ_M ρ τ_star b₂ : ℝ)
    (μ_B u₀ x y₂ : ℝ → ℝ) (t : ℝ) :
    repairedDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ μ_B u₀ x y₂ t =
      if τ_star ≤ t then
        (k * x (t - τ_star) * y₂ (t - τ_star) +
          (1 - Real.exp (-ζ * x (t - τ_star))) * b₂ * y₂ (t - τ_star)) *
          trapezoidalCohortSurvival g μ_M ρ τ_star (juvenileBaseMortality μ_B τ_star)
            (x (t - τ_star)) (x t)
      else u₀ (τ_star - t) *
        trapezoidalCohortSurvival g μ_M ρ t (∫ τ in (τ_star - t)..τ_star, μ_B τ)
          (x 0) (x t) := by rfl

/-- For `0 < τ_star`, `repairedDdeMaturationFlux` agrees with `u 0 τ_star = u₀ τ_star`
at `t = 0`. -/
theorem repairedDdeMaturationFlux_zero_eq_init
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ} (b₂ : ℝ)
    {B_tilde μ_B u₀ x : ℝ → ℝ} (y₂ : ℝ → ℝ) {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hτ : 0 < τ_star) :
    repairedDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ μ_B u₀ x y₂ 0 = u 0 τ_star := by
  rw [hsol.predator_init hτ.le, repairedDdeMaturationFlux_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ)), sub_zero,
    intervalIntegral.integral_same, trapezoidalCohortSurvival_apply]; simp

/-- On `τ_star ≤ t` with `M_B = juvenileBaseMortality μ_B τ_star`, the `v2` compiled DDE
maturation flux agrees identically with `repairedDdeMaturationFlux`. -/
theorem compiledDdeMaturationFlux_eq_repaired_of_ge (k g ζ μ_M ρ τ_star b₂ : ℝ)
    (μ_B u₀ x y₂ : ℝ → ℝ) {t : ℝ} (ht : τ_star ≤ t) :
    compiledDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ (juvenileBaseMortality μ_B τ_star)
        u₀ x y₂ t =
      repairedDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ μ_B u₀ x y₂ t := by
  rw [compiledDdeMaturationFlux_apply, repairedDdeMaturationFlux_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- At constant equilibrium trajectories `(x_eq, y₂_eq)` and `τ_star ≤ t`, `τ_star` enters the
DDE equilibrium system explicitly via the survival exponential. -/
theorem compiledDdeMaturationFlux_const_eq (k g ζ μ_M ρ τ_star b₂ M_B x_eq y₂_eq : ℝ)
    (u₀ : ℝ → ℝ) {t : ℝ} (ht : τ_star ≤ t) :
    compiledDdeMaturationFlux k g ζ μ_M ρ τ_star b₂ M_B u₀ (fun _ ↦ x_eq) (fun _ ↦ y₂_eq) t =
      (k * x_eq * y₂_eq + (1 - Real.exp (-ζ * x_eq)) * b₂ * y₂_eq) *
        Real.exp (-(g * x_eq + μ_M * Real.exp (-ρ * x_eq)) * τ_star - M_B) := by
  rw [compiledDdeMaturationFlux_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
    trapezoidalCohortSurvival_apply]
  have hexp :
      -(g * τ_star / 2) * (x_eq + x_eq) - M_B -
        (μ_M * τ_star / 2) * (Real.exp (-ρ * x_eq) + Real.exp (-ρ * x_eq)) =
      -(g * x_eq + μ_M * Real.exp (-ρ * x_eq)) * τ_star - M_B := by ring
  rw [hexp]

/-! ## Sections 6.1 and 7.1: Numerical Rate Settings & Saturated Functional Responses -/

/-- Age-cutoff base predator birth rate vanishing below `τ_star` and decaying exponentially to
`b_p` above `τ_star`. -/
@[nolint defsWithUnderscore]
noncomputable def cutoffBaseBirth (b_p b_ep τ_star τ : ℝ) : ℝ :=
  if τ < τ_star then 0 else b_p * (Real.exp (-b_ep * (τ - τ_star)) + 1)
theorem cutoffBaseBirth_def (b_p b_ep τ_star : ℝ) : cutoffBaseBirth b_p b_ep τ_star =
    fun τ ↦ if τ < τ_star then 0 else b_p * (Real.exp (-b_ep * (τ - τ_star)) + 1) := by rfl
@[simp] theorem cutoffBaseBirth_apply (b_p b_ep τ_star τ : ℝ) :
    cutoffBaseBirth b_p b_ep τ_star τ =
      if τ < τ_star then 0 else b_p * (Real.exp (-b_ep * (τ - τ_star)) + 1) := by rfl

/-- Exponentially growing base predator mortality rate centered at lifespan `L`. -/
@[nolint defsWithUnderscore]
noncomputable def expBaseDeath (d_p d_ep L τ : ℝ) : ℝ := d_p * Real.exp (d_ep * (τ - L))
theorem expBaseDeath_def (d_p d_ep L : ℝ) :
    expBaseDeath d_p d_ep L = fun τ ↦ d_p * Real.exp (d_ep * (τ - L)) := by rfl
@[simp] theorem expBaseDeath_apply (d_p d_ep L τ : ℝ) :
    expBaseDeath d_p d_ep L τ = d_p * Real.exp (d_ep * (τ - L)) := by rfl

/-- Two-stage step initial predator age distribution equal to `c₁` on `[0, τ_star)`, `c₂` on
`[τ_star, L]`, and `0` elsewhere. -/
@[nolint defsWithUnderscore]
noncomputable def twoStageInitAge (c₁ c₂ τ_star L τ : ℝ) : ℝ :=
  if τ ∈ Ico 0 τ_star then c₁ else if τ ∈ Icc τ_star L then c₂ else 0
theorem twoStageInitAge_def (c₁ c₂ τ_star L : ℝ) : twoStageInitAge c₁ c₂ τ_star L =
    fun τ ↦ if τ ∈ Ico 0 τ_star then c₁ else if τ ∈ Icc τ_star L then c₂ else 0 := by rfl
@[simp] theorem twoStageInitAge_apply (c₁ c₂ τ_star L τ : ℝ) :
    twoStageInitAge c₁ c₂ τ_star L τ =
      if τ ∈ Ico 0 τ_star then c₁ else if τ ∈ Icc τ_star L then c₂ else 0 := by rfl

/-- `cutoffBaseBirth` is bounded and piecewise `C¹` on `[0, τ_max]` when `0 ≤ τ_star ≤ τ_max`. -/
theorem isPiecewiseSmoothOn_cutoffBaseBirth (b_p b_ep : ℝ) {τ_star τ_max : ℝ}
    (hτ : 0 ≤ τ_star) (hmax : τ_star ≤ τ_max) :
    IsPiecewiseSmoothOn (cutoffBaseBirth b_p b_ep τ_star) 0 τ_max := by
  classical
  rw [isPiecewiseSmoothOn_iff]; intro _
  let g₂ : ℝ → ℝ := fun τ ↦ b_p * (Real.exp (-b_ep * (τ - τ_star)) + 1)
  have hg₂ : ContDiff ℝ 1 g₂ := contDiff_const.mul
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp).add contDiff_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg₂.continuous.continuousOn (s := Icc 0 τ_max))
  refine ⟨⟨max M 0, fun τ hτ_mem ↦ ?_⟩, {0, τ_star, τ_max}, by simp, by simp, ?_, ?_⟩
  · rw [cutoffBaseBirth_apply]; split_ifs
    · simp
    · exact le_trans (by simpa [Real.norm_eq_abs, g₂] using hM τ hτ_mem) (le_max_left M 0)
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨le_rfl, hτ.trans hmax⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hτ, hmax⟩
      · rcases Finset.mem_singleton.mp hp with rfl; exact ⟨hτ.trans hmax, le_rfl⟩
  · intro u _ v _ _ hadj
    rcases not_and_or.mp (hadj τ_star (by simp)) with hu_ge | hv_le
    · refine ⟨g₂, hg₂.contDiffOn, fun τ hτ_oo ↦ ?_⟩
      simp [cutoffBaseBirth_apply, not_lt_of_ge (le_trans (not_lt.mp hu_ge) hτ_oo.1.le), g₂]
    · refine ⟨fun _ ↦ 0, contDiffOn_const, fun τ hτ_oo ↦ ?_⟩
      simp [cutoffBaseBirth_apply, lt_of_lt_of_le hτ_oo.2 (not_lt.mp hv_le)]

/-- `expBaseDeath` is smooth, hence bounded and piecewise `C¹`, on `[0, τ_max]`. -/
theorem isPiecewiseSmoothOn_expBaseDeath (d_p d_ep L τ_max : ℝ) :
    IsPiecewiseSmoothOn (expBaseDeath d_p d_ep L) 0 τ_max := by
  refine IsPiecewiseSmoothOn.of_contDiffOn ?_; rw [expBaseDeath_def]
  exact (contDiff_const.mul
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)).contDiffOn

/-- `twoStageInitAge` is bounded and piecewise `C¹` on `[0, τ_max]` when
`0 ≤ τ_star ≤ L ≤ τ_max`. -/
theorem isPiecewiseSmoothOn_twoStageInitAge (c₁ c₂ : ℝ) {τ_star L τ_max : ℝ}
    (hτ : 0 ≤ τ_star) (hL : τ_star ≤ L) (hmax : L ≤ τ_max) :
    IsPiecewiseSmoothOn (twoStageInitAge c₁ c₂ τ_star L) 0 τ_max := by
  classical
  rw [isPiecewiseSmoothOn_iff]; intro _
  have hP : ∀ p ∈ ({0, τ_star, L, τ_max} : Finset ℝ), p ∈ Icc 0 τ_max := by
    intro p hp; have h0m : 0 ≤ τ_max := hτ.trans (hL.trans hmax)
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨le_rfl, h0m⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hτ, hL.trans hmax⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hτ.trans hL, hmax⟩
        · rcases Finset.mem_singleton.mp hp with rfl; exact ⟨h0m, le_rfl⟩
  refine ⟨⟨max |c₁| |c₂|, fun τ _ ↦ ?_⟩, {0, τ_star, L, τ_max}, by simp, by simp, hP, ?_⟩
  · rw [twoStageInitAge_apply]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [abs_zero]; exact le_trans (abs_nonneg c₁) (le_max_left _ _)
  · intro u hu v _ _ hadj
    rcases not_and_or.mp (hadj τ_star (by simp)) with hu_τ | hv_τ
    · rcases not_and_or.mp (hadj L (by simp)) with hu_L | hv_L
      · refine ⟨fun _ ↦ 0, contDiffOn_const, fun τ hτ_oo ↦ ?_⟩
        have hgt : L < τ := lt_of_le_of_lt (not_lt.mp hu_L) hτ_oo.1
        simp [twoStageInitAge_apply, show τ ∉ Ico 0 τ_star from fun hm ↦
          not_lt_of_ge (hL.trans hgt.le) hm.2, show τ ∉ Icc τ_star L from fun hm ↦
          not_le_of_gt hgt hm.2]
      · refine ⟨fun _ ↦ c₂, contDiffOn_const, fun τ hτ_oo ↦ ?_⟩
        have hge : τ_star ≤ τ := le_trans (not_lt.mp hu_τ) hτ_oo.1.le
        have hle : τ ≤ L := le_of_lt (lt_of_lt_of_le hτ_oo.2 (not_lt.mp hv_L))
        simp [twoStageInitAge_apply, show τ ∉ Ico 0 τ_star from fun hm ↦ not_lt_of_ge hge hm.2,
          show τ ∈ Icc τ_star L from ⟨hge, hle⟩]
    · refine ⟨fun _ ↦ c₁, contDiffOn_const, fun τ hτ_oo ↦ ?_⟩
      simp [twoStageInitAge_apply, show τ ∈ Ico 0 τ_star from
        ⟨le_trans (hP u hu).1 hτ_oo.1.le, lt_of_lt_of_le hτ_oo.2 (not_lt.mp hv_τ)⟩]

/-- Saturated prey ODE right-hand side replacing `s * y₁` by `s * y₁_hat * tanh(y₁ / y₁_hat)`. -/
@[nolint defsWithUnderscore]
noncomputable def saturatedPreyRhs (r a s b y₁_hat τ_star : ℝ) (x : ℝ) (u : ℝ → ℝ) : ℝ :=
  x * (r - a * x + s * y₁_hat * Real.tanh (juvenilePop τ_star u / y₁_hat) - b * adultPop τ_star u)
theorem saturatedPreyRhs_def (r a s b y₁_hat τ_star : ℝ) : saturatedPreyRhs r a s b y₁_hat τ_star =
    fun x u ↦ x * (r - a * x + s * y₁_hat * Real.tanh (juvenilePop τ_star u / y₁_hat) -
      b * adultPop τ_star u) := by rfl
@[simp] theorem saturatedPreyRhs_apply (r a s b y₁_hat τ_star : ℝ) (x : ℝ) (u : ℝ → ℝ) :
    saturatedPreyRhs r a s b y₁_hat τ_star x u =
      x * (r - a * x + s * y₁_hat * Real.tanh (juvenilePop τ_star u / y₁_hat) -
        b * adultPop τ_star u) := by rfl

/-- Saturated predator birth rate replacing `k * x` by `k * x_hat * tanh(x / x_hat)`. -/
@[nolint defsWithUnderscore]
noncomputable def saturatedBirthRate (k ζ x_hat ν τ_star : ℝ) (B_tilde : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  k * x_hat * Real.tanh (x / x_hat) * smoothAdultIndicator ν τ_star τ +
    B_tilde τ * (1 - Real.exp (-ζ * x))
theorem saturatedBirthRate_def (k ζ x_hat ν τ_star : ℝ) (B_tilde : ℝ → ℝ) :
    saturatedBirthRate k ζ x_hat ν τ_star B_tilde = fun x τ ↦
      k * x_hat * Real.tanh (x / x_hat) * smoothAdultIndicator ν τ_star τ +
        B_tilde τ * (1 - Real.exp (-ζ * x)) := by rfl
@[simp] theorem saturatedBirthRate_apply (k ζ x_hat ν τ_star : ℝ)
    (B_tilde : ℝ → ℝ) (x τ : ℝ) :
    saturatedBirthRate k ζ x_hat ν τ_star B_tilde x τ =
      k * x_hat * Real.tanh (x / x_hat) * smoothAdultIndicator ν τ_star τ +
        B_tilde τ * (1 - Real.exp (-ζ * x)) := by rfl

/-- The hyperbolic-tangent saturation response `y_hat * tanh(y / y_hat)` vanishes at `y = 0`. -/
theorem mul_tanh_div_zero (y_hat : ℝ) : y_hat * Real.tanh (0 / y_hat) = 0 := by simp

/-- Uniform bound `|y_hat * tanh(y / y_hat)| ≤ y_hat` for `0 < y_hat`. -/
theorem abs_mul_tanh_div_le {y_hat : ℝ} (hy : 0 < y_hat) (y : ℝ) :
    |y_hat * Real.tanh (y / y_hat)| ≤ y_hat := by
  have htanh : |Real.tanh (y / y_hat)| ≤ 1 :=
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
  rw [abs_mul, abs_of_pos hy]; simpa using mul_le_mul_of_nonneg_left htanh hy.le

private lemma hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact ((Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)).congr_deriv (by simp)

/-- At `y = 0`, `y ↦ y_hat * tanh(y / y_hat)` has unit derivative `1` whenever `y_hat ≠ 0`. -/
theorem hasDerivAt_mul_tanh_div_zero {y_hat : ℝ} (hy : y_hat ≠ 0) :
    HasDerivAt (fun y ↦ y_hat * Real.tanh (y / y_hat)) 1 0 := by
  have htanh : HasDerivAt Real.tanh 1 (0 / y_hat) := by rw [zero_div]; exact hasDerivAt_tanh_zero
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.tanh (y / y_hat)) (1 * (1 / y_hat)) 0 :=
    HasDerivAt.comp (h₂ := Real.tanh) 0 htanh ((hasDerivAt_id 0).div_const y_hat)
  exact (hcomp.const_mul y_hat).congr_deriv (by field_simp [hy])

/-- Uniform upper bound `saturatedBirthRate ≤ k * x_hat + B_tilde τ` for `0 ≤ k`, `0 < x_hat`,
and `0 ≤ B_tilde τ`. -/
theorem saturatedBirthRate_le {k ζ x_hat x : ℝ} (ν τ_star : ℝ) {B_tilde : ℝ → ℝ} {τ : ℝ}
    (hk : 0 ≤ k) (hx_hat : 0 < x_hat) (hB : 0 ≤ B_tilde τ) :
    saturatedBirthRate k ζ x_hat ν τ_star B_tilde x τ ≤ k * x_hat + B_tilde τ := by
  rw [saturatedBirthRate_apply]
  have hprod : (x_hat * Real.tanh (x / x_hat)) * smoothAdultIndicator ν τ_star τ ≤ x_hat := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_of_nonneg (smoothAdultIndicator_nonneg ν τ_star τ)]
    simpa using mul_le_mul (abs_mul_tanh_div_le hx_hat x)
      (smoothAdultIndicator_le_one ν τ_star τ) (smoothAdultIndicator_nonneg ν τ_star τ) hx_hat.le
  have htanh_le : k * x_hat * Real.tanh (x / x_hat) * smoothAdultIndicator ν τ_star τ ≤
      k * x_hat := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod hk
  nlinarith [Real.exp_pos (-ζ * x)]

/-- Upper bound `saturatedPreyRhs ≤ x * (r + s * y₁_hat) - a * x ^ 2` for `0 ≤ x`, `0 ≤ s`,
`0 ≤ b`, `0 < y₁_hat`, and `0 ≤ adultPop τ_star u`. -/
theorem saturatedPreyRhs_le {r a s b y₁_hat τ_star x : ℝ} {u : ℝ → ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hb : 0 ≤ b) (hy₁_hat : 0 < y₁_hat)
    (hy₂ : 0 ≤ adultPop τ_star u) :
    saturatedPreyRhs r a s b y₁_hat τ_star x u ≤ x * (r + s * y₁_hat) - a * x ^ 2 := by
  rw [saturatedPreyRhs_apply]
  have htanh : s * y₁_hat * Real.tanh (juvenilePop τ_star u / y₁_hat) ≤ s * y₁_hat := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_mul_tanh_div_le hy₁_hat _)) hs
  have hby₂ : 0 ≤ b * adultPop τ_star u := mul_nonneg hb hy₂
  have hgrowth : r - a * x + s * y₁_hat * Real.tanh (juvenilePop τ_star u / y₁_hat) -
      b * adultPop τ_star u ≤ r - a * x + s * y₁_hat := by linarith
  calc
    x * (r - a * x + s * y₁_hat * Real.tanh (juvenilePop τ_star u / y₁_hat) -
        b * adultPop τ_star u)
      ≤ x * (r - a * x + s * y₁_hat) := mul_le_mul_of_nonneg_left hgrowth hx
    _ = x * (r + s * y₁_hat) - a * x ^ 2 := by ring

/-- Comparison upper bound on `[0, T]` for solutions of `x' ≤ x * M_p - a * x ^ 2` with
`0 < a` and `0 ≤ M_p`, without assuming `x 0 ≤ M_p / a`. -/
theorem saturatedPrey_upper_bound_max {a M_p T : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hM : 0 ≤ M_p) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (x' t) (Icc 0 T) t)
    (hle : ∀ t ∈ Icc 0 T, x' t ≤ x t * M_p - a * x t ^ 2) :
    ∀ t ∈ Icc 0 T, x t ≤ max (x 0) (M_p / a) := by
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hcont
  have hmax' : ∀ s ∈ Icc 0 T, x s ≤ x t_max := isMaxOn_iff.mp hmax
  by_cases hbound : x t_max ≤ max (x 0) (M_p / a)
  · exact fun t ht ↦ (hmax' t ht).trans hbound
  · exfalso
    have hgt_max : max (x 0) (M_p / a) < x t_max := not_le.mp hbound
    have hgt : M_p / a < x t_max := (le_max_right _ _).trans_lt hgt_max
    have ht_pos : 0 < t_max := lt_of_le_of_ne ht_max.1 (fun ht0 ↦
      not_lt_of_ge (ht0 ▸ le_max_left (x 0) (M_p / a)) hgt_max)
    have hderiv_left : HasDerivWithinAt x (x' t_max) (Ico 0 t_max) t_max :=
      (hderiv t_max ht_max).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans ht_max.2⟩
    have ht_nmem : t_max ∉ Ico 0 t_max := fun h ↦ lt_irrefl t_max h.2
    have htend : Tendsto (slope x t_max) (𝓝[Ico 0 t_max] t_max) (𝓝 (x' t_max)) :=
      (hasDerivWithinAt_iff_tendsto_slope' ht_nmem).mp hderiv_left
    have : NeBot (𝓝[Ico 0 t_max] t_max) := right_nhdsWithin_Ico_neBot ht_pos
    have hslope_nn : ∀ᶠ s in 𝓝[Ico 0 t_max] t_max, 0 ≤ slope x t_max s := by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (hmax' s ⟨hs.1, hs.2.le.trans ht_max.2⟩))
        (sub_nonpos.mpr hs.2.le)
    have hderiv_nn : 0 ≤ x' t_max := ge_of_tendsto htend hslope_nn
    have hx_pos : 0 < x t_max := lt_of_le_of_lt (div_nonneg hM ha.le) hgt
    have hMa : M_p < x t_max * a := (div_lt_iff₀ ha).mp hgt
    have hfac : M_p - a * x t_max < 0 := by linarith
    have hquad_neg : x t_max * M_p - a * x t_max ^ 2 < 0 := by
      calc x t_max * M_p - a * x t_max ^ 2 = x t_max * (M_p - a * x t_max) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hx_pos hfac
    exact lt_irrefl 0 (hderiv_nn.trans_lt ((hle t_max ht_max).trans_lt hquad_neg))

/-- Comparison upper bound on `[0, T]` for solutions of `x' ≤ x * M_p - a * x ^ 2` with
`0 < a`, `0 ≤ M_p`, and `x 0 ≤ M_p / a`. -/
theorem saturatedPrey_upper_bound {a M_p T : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hM : 0 ≤ M_p) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (x' t) (Icc 0 T) t)
    (hle : ∀ t ∈ Icc 0 T, x' t ≤ x t * M_p - a * x t ^ 2)
    (hx₀ : x 0 ≤ M_p / a) : ∀ t ∈ Icc 0 T, x t ≤ M_p / a := fun t ht ↦
  (saturatedPrey_upper_bound_max ha hM hT hderiv hle t ht).trans_eq (max_eq_right hx₀)

/-- Uniform lower bound `d_p * exp(-d_ep * L) ≤ deathRate` for `μ_B = expBaseDeath d_p d_ep L`
at nonnegative predator age `0 ≤ τ`. -/
theorem deathRate_expBaseDeath_ge {g μ_M ρ ν τ_star d_p d_ep L x τ : ℝ}
    (hg : 0 ≤ g) (hx : 0 ≤ x) (hμM : 0 ≤ μ_M) (hdp : 0 ≤ d_p)
    (hdep : 0 ≤ d_ep) (hτ : 0 ≤ τ) :
    d_p * Real.exp (-d_ep * L) ≤
      deathRate g μ_M ρ ν τ_star (expBaseDeath d_p d_ep L) x τ := by
  rw [deathRate_apply, expBaseDeath_apply]
  have hj : 0 ≤ g * x * smoothJuvenileIndicator ν τ_star τ :=
    mul_nonneg (mul_nonneg hg hx) (smoothJuvenileIndicator_nonneg ν τ_star τ)
  have hμ : 0 ≤ μ_M * Real.exp (-ρ * x) := mul_nonneg hμM (Real.exp_pos _).le
  have hexp : Real.exp (-d_ep * L) ≤ Real.exp (d_ep * (τ - L)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hbase : d_p * Real.exp (-d_ep * L) ≤ d_p * Real.exp (d_ep * (τ - L)) :=
    mul_le_mul_of_nonneg_left hexp hdp
  linarith

/-! ## Section 7.2 & Appendix B: LHS Affine Range Decomposition & Range-Adjusted LDA -/

/-- Normalized `[0, 1]`-scaled Latin Hypercube sample matrix with entries
`(X k j - x_min j) / (x_max j - x_min j)`. -/
@[nolint defsWithUnderscore]
noncomputable def lhsNormalizedMatrix {ι δ : Type*} (X : Matrix ι δ ℝ)
    (x_min x_max : δ → ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun k j ↦ (X k j - x_min j) / (x_max j - x_min j)
theorem lhsNormalizedMatrix_def {ι δ : Type*} (X : Matrix ι δ ℝ) (x_min x_max : δ → ℝ) :
    lhsNormalizedMatrix X x_min x_max =
      Matrix.of fun k j ↦ (X k j - x_min j) / (x_max j - x_min j) := by rfl
@[simp] theorem lhsNormalizedMatrix_apply {ι δ : Type*} (X : Matrix ι δ ℝ)
    (x_min x_max : δ → ℝ) (k : ι) (j : δ) :
    lhsNormalizedMatrix X x_min x_max k j = (X k j - x_min j) / (x_max j - x_min j) := by rfl

/-- Entries of `lhsNormalizedMatrix` lie in `[0, 1]` whenever `x_min j < x_max j` and
`X k j ∈ [x_min j, x_max j]`. -/
theorem lhsNormalizedMatrix_mem_Icc {ι δ : Type*} (X : Matrix ι δ ℝ)
    (x_min x_max : δ → ℝ) (k : ι) {j : δ}
    (hrange : x_min j < x_max j) (hX : X k j ∈ Icc (x_min j) (x_max j)) :
    lhsNormalizedMatrix X x_min x_max k j ∈ Icc 0 1 := by
  have hpos : 0 < x_max j - x_min j := sub_pos.mpr hrange
  rw [lhsNormalizedMatrix_apply, mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hX.1) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hX.2 _)⟩

/-- Affine parameter-range decomposition `X = Z * diagonal (x_max - x_min) + 1 * x_min`
recovering `X` from `Z = lhsNormalizedMatrix X x_min x_max`. -/
theorem lhs_range_decomposition {ι δ : Type*} [Fintype δ] [DecidableEq δ]
    (X : Matrix ι δ ℝ) {x_min x_max : δ → ℝ} (hrange : ∀ j, x_min j < x_max j) :
    Statistics.translateRows
      (lhsNormalizedMatrix X x_min x_max * Matrix.diagonal (x_max - x_min)) x_min = X := by
  ext k j; have hne : x_max j - x_min j ≠ 0 := (sub_pos.mpr (hrange j)).ne'
  rw [Statistics.translateRows_apply, Matrix.mul_diagonal, lhsNormalizedMatrix_apply,
    Pi.sub_apply, div_mul_cancel₀ _ hne, sub_add_cancel]

/-- Four-category discriminant rank bound: for any nonempty sample set partitioned into four
long-term dynamical regimes (`Fin 4`), the between-class scatter matrix has rank at most `3`. -/
theorem rank_betweenClassScatter_four_categories {ι δ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype δ] (label : ι → Fin 4) (X : Matrix ι δ ℝ) :
    (Statistics.betweenClassScatter (Statistics.classFiber label) X).rank ≤ 3 := by
  simpa using Statistics.rank_betweenClassScatter_le
    (Statistics.pairwise_disjoint_classFiber label)
    (Statistics.exists_mem_classFiber label) X

/-- Range-adjusted congruence of the within-class scatter matrix under
`X = translateRows (Z * diagonal rangeVec) x_min`. -/
theorem withinClassScatter_rangeAdjusted {ι κ δ : Type*} [Fintype κ] [Fintype δ]
    [DecidableEq δ] (I : κ → Finset ι) {X Z : Matrix ι δ ℝ} {rangeVec x_min : δ → ℝ}
    (hX : X = Statistics.translateRows (Z * Matrix.diagonal rangeVec) x_min) :
    Statistics.withinClassScatter I X =
      Matrix.diagonal rangeVec * Statistics.withinClassScatter I Z * Matrix.diagonal rangeVec := by
  rw [hX, Statistics.withinClassScatter_translateRows, Statistics.withinClassScatter_mul,
    Matrix.diagonal_transpose]

/-- Range-adjusted congruence of the between-class scatter matrix under
`X = translateRows (Z * diagonal rangeVec) x_min`. -/
theorem betweenClassScatter_rangeAdjusted {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    [Fintype δ] [DecidableEq δ] (I : κ → Finset ι) {X Z : Matrix ι δ ℝ} {rangeVec x_min : δ → ℝ}
    (hX : X = Statistics.translateRows (Z * Matrix.diagonal rangeVec) x_min) :
    Statistics.betweenClassScatter I X =
      Matrix.diagonal rangeVec * Statistics.betweenClassScatter I Z *
        Matrix.diagonal rangeVec := by
  rw [hX, Statistics.betweenClassScatter_translateRows, Statistics.betweenClassScatter_mul,
    Matrix.diagonal_transpose]

/-- Range-adjusted equivariance of the Fisher–Rayleigh discriminant quotient: evaluating `J` on
`X` at projection vector `w` equals evaluating `J` on normalized `Z` at `diagonal rangeVec *ᵥ w`. -/
theorem fisherRayleighQuotient_rangeAdjusted {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    [Fintype δ] [DecidableEq δ] (I : κ → Finset ι) {X Z : Matrix ι δ ℝ} {rangeVec x_min : δ → ℝ}
    (hX : X = Statistics.translateRows (Z * Matrix.diagonal rangeVec) x_min) (w : δ → ℝ) :
    Statistics.fisherRayleighQuotient (Statistics.betweenClassScatter I X)
      (Statistics.withinClassScatter I X) w =
      Statistics.fisherRayleighQuotient (Statistics.betweenClassScatter I Z)
        (Statistics.withinClassScatter I Z) (Matrix.diagonal rangeVec *ᵥ w) := by
  rw [betweenClassScatter_rangeAdjusted I hX, withinClassScatter_rangeAdjusted I hX]
  simpa [Matrix.diagonal_transpose] using
    Statistics.fisherRayleighQuotient_conjTranspose_mul
      (Statistics.betweenClassScatter I Z) (Statistics.withinClassScatter I Z)
      (Matrix.diagonal rangeVec) w

/-- Generalized LDA eigenvector correspondence under range adjustment: for nonzero parameter
ranges `∀ j, rangeVec j ≠ 0`, `w` solves `S_b(X) w = μ S_w(X) w` if and only if
`diagonal rangeVec *ᵥ w` solves `S_b(Z) (R w) = μ S_w(Z) (R w)`. -/
theorem genEigenvec_rangeAdjusted_iff {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq δ] (I : κ → Finset ι) {X Z : Matrix ι δ ℝ} {rangeVec x_min : δ → ℝ}
    (hX : X = Statistics.translateRows (Z * Matrix.diagonal rangeVec) x_min)
    (hrange : ∀ j, rangeVec j ≠ 0) (μ : ℝ) (w : δ → ℝ) :
    Statistics.betweenClassScatter I X *ᵥ w = μ • (Statistics.withinClassScatter I X *ᵥ w) ↔
      Statistics.betweenClassScatter I Z *ᵥ (Matrix.diagonal rangeVec *ᵥ w) =
        μ • (Statistics.withinClassScatter I Z *ᵥ (Matrix.diagonal rangeVec *ᵥ w)) := by
  rw [betweenClassScatter_rangeAdjusted I hX, withinClassScatter_rangeAdjusted I hX,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by rw [h]⟩
  have hj := congrFun h j; simp only [Matrix.mulVec_diagonal] at hj
  exact mul_left_cancel₀ (hrange j) hj

end Papers.arxiv_2502_19748
