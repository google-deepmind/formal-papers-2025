module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.DoobTimeReversal
public import Papers.arxiv_2501_17054.KernelAndForward

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Reverse Terminal Expectation `ouCevV` and Kolmogorov Backward PDE

Formalization in Lean 4 under standard Lean axioms of the reverse terminal expectation
$\cev{v}(x, s) = \mathbb{E}[\varphi(X_0) \mid X_{T_* - s} = x]$ (Section 2.2.2,
Proposition 2.1, Eq. (2.25)) from
`reverse_diff.tex`.

## Main declarations

* `Papers.arxiv_2501_17054.ouForwardDensity_pos_of_ne_zero`.
* `Papers.arxiv_2501_17054.ouCevV`,
  `Papers.arxiv_2501_17054.ouCevV_def`,
  `Papers.arxiv_2501_17054.ouCevV_of_lt`,
  `Papers.arxiv_2501_17054.ouCevV_of_le`,
  `Papers.arxiv_2501_17054.ouCevV_terminal`,
  `Papers.arxiv_2501_17054.measurable_ouCevV`,
  `Papers.arxiv_2501_17054.abs_ouCevV_le`.
* `Papers.arxiv_2501_17054.ouForwardDensity_mul_ouCevV`,
  `Papers.arxiv_2501_17054.ouForwardDensity_mul_ouCevV_withDensity`,
  `Papers.arxiv_2501_17054.ouCevV_eq_integral_bayes_withDensity`,
  `Papers.arxiv_2501_17054.integral_mul_ouCevV_eq_ouJointLaw`,
  `Papers.arxiv_2501_17054.setIntegral_ouJointLaw_univ_prod`,
  `Papers.arxiv_2501_17054.condExp_fst_ouJointLaw_eq_ouCevV`.
* `Papers.arxiv_2501_17054.contDiff_two_ouCevV`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouCevV`,
  `Papers.arxiv_2501_17054.tendsto_ouCevV_terminal`.

## Source correspondence

`reverse_diff.tex`:
* Section 2.2.2 (Reverse SDE):
  * Eq. (2.21)--Eq. (2.22): `ouCevV`, `condExp_fst_ouJointLaw_eq_ouCevV`.
  * Proposition 2.1 (Eq. (2.25)): `ouForwardDensity_mul_ouCevV`,
    `contDiff_two_ouCevV`, `hasDerivAt_ouCevV`, `tendsto_ouCevV_terminal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open Topology WithLp
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Positivity and Differentiation Helpers -/

section Helpers

/-- Strict positivity of `ouForwardDensity μ₀ t x` for nonzero finite `μ₀` and `t > 0`. -/
theorem ouForwardDensity_pos_of_ne_zero {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {t : ℝ} (ht : 0 < t) (x : Euc(d)) : 0 < ouForwardDensity μ₀ t x := by
  rw [ouForwardDensity_apply, integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun y ↦ ouTransitionDensity_nonneg t y x)
    (integrable_ouTransitionDensity_left μ₀ ht x),
    show Function.support (fun y ↦ ouTransitionDensity t y x) = Set.univ from by
      ext y; simp [(ouTransitionDensity_pos ht y x).ne']]
  exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hμ₀)

private lemma integrable_mul_ouTransitionDensity_left {d : ℕ} (μ : Measure (Euc(d)))
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) {f : Euc(d) → ℝ} (hf : IsBoundedMeasurable f)
    (x : Euc(d)) : Integrable (fun y ↦ f y * ouTransitionDensity t y x) μ := by
  rcases hf.exists_abs_le with ⟨M, hM⟩
  refine ((integrable_ouTransitionDensity_left μ ht x).const_mul M).mono'
    (hf.measurable.mul (continuous_ouTransitionDensity_left ht x).measurable).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg t y x)]
  exact mul_le_mul_of_nonneg_right (hM y) (ouTransitionDensity_nonneg t y x)

/-- Reverse-time derivative $\partial_s \rho(x, T_* - s) = -L^*[\rho(\cdot, T_* - s)](x)$
for `s < T_star`. -/
lemma hasDerivAt_ouForwardDensity_sub {d : ℕ} (μ : Measure (Euc(d))) [IsFiniteMeasure μ]
    {T_star s : ℝ} (hs : s < T_star) (x : Euc(d)) :
    HasDerivAt (fun u ↦ ouForwardDensity μ (T_star - u) x)
      (-ouFokkerPlanckOp (ouForwardDensity μ (T_star - s)) x) s :=
  ((hasDerivAt_ouForwardDensity μ (sub_pos.mpr hs) x).comp s
    (by simpa using (hasDerivAt_const s T_star).fun_sub (hasDerivAt_id s))).congr_deriv (by ring)

private lemma ouFokkerPlanckOp_mul_sub_eq_reverseGenerator {d : ℕ} {ρ : Euc(d) → ℝ → ℝ}
    {T_star s : ℝ} {u : Euc(d) → ℝ} (x : Euc(d))
    (hp : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s))) (hpos : 0 < ρ x (T_star - s))
    (hu : ContDiff ℝ 2 u) :
    ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s) * u y) x -
        ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x * u x =
      ρ x (T_star - s) * reverseGenerator ρ T_star u s x := by
  let p : Euc(d) → ℝ := fun y ↦ ρ y (T_star - s)
  have hmul := ouFokkerPlanckOp_mul hp hu x
  have hlog := smul_eucGrad_log ((hp.contDiffAt (x := x)).differentiableAt (by norm_num)) hpos
  have h2 : (2 : ℝ) * ⟪eucGrad p x, eucGrad u x⟫ =
      p x * ((2 : ℝ) * ⟪eucGrad (fun y ↦ Real.log (p y)) x, eucGrad u x⟫) := by
    rw [← hlog, inner_smul_left, RCLike.conj_to_real]; ring
  rw [reverseGenerator_apply, inner_add_left, inner_smul_left]
  rw [inner_add_left, inner_smul_left, inner_smul_left] at hmul
  simp only [RCLike.conj_to_real] at *; linarith [hmul, h2]

end Helpers

/-! ### 2. Reverse Terminal Expectation `ouCevV` and Kolmogorov Backward PDE -/

section ReverseTerminalExpectation

/-- Reverse terminal expectation $\cev{v}(x, s) = \mathbb{E}[\varphi(X_0) \mid X_{T_* - s} = x]$
for `s < T_star`, extending to $\varphi(x)$ for `T_star ≤ s`. -/
def ouCevV {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ) (φ : Euc(d) → ℝ)
    (s : ℝ) (x : Euc(d)) : ℝ :=
  if s < T_star then
    (∫ y : Euc(d), φ y * ouTransitionDensity (T_star - s) y x ∂μ₀) /
      ouForwardDensity μ₀ (T_star - s) x
  else φ x

/-- Definitional unfolding of `ouCevV`. -/
theorem ouCevV_def {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ) (φ : Euc(d) → ℝ) (s : ℝ) :
    ouCevV μ₀ T_star φ s = fun x ↦ if s < T_star then
      (∫ y : Euc(d), φ y * ouTransitionDensity (T_star - s) y x ∂μ₀) /
        ouForwardDensity μ₀ (T_star - s) x else φ x := by
  unfold ouCevV; rfl

/-- Evaluation of `ouCevV` when `s < T_star`. -/
theorem ouCevV_of_lt {d : ℕ} (μ₀ : Measure (Euc(d))) {T_star s : ℝ} (hs : s < T_star)
    (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouCevV μ₀ T_star φ s x = (∫ y : Euc(d), φ y * ouTransitionDensity (T_star - s) y x ∂μ₀) /
      ouForwardDensity μ₀ (T_star - s) x := ite_eq_left hs

/-- Evaluation of `ouCevV` when `T_star ≤ s`. -/
theorem ouCevV_of_le {d : ℕ} (μ₀ : Measure (Euc(d))) {T_star s : ℝ} (hs : T_star ≤ s)
    (φ : Euc(d) → ℝ) (x : Euc(d)) : ouCevV μ₀ T_star φ s x = φ x := ite_eq_right (not_lt_of_ge hs)

/-- Terminal condition $\cev{v}(x, T_*) = \varphi(x)$. -/
@[simp, grind =]
theorem ouCevV_terminal {d : ℕ} (μ₀ : Measure (Euc(d))) (T_star : ℝ) (φ : Euc(d) → ℝ)
    (x : Euc(d)) : ouCevV μ₀ T_star φ T_star x = φ x := ouCevV_of_le μ₀ le_rfl φ x

/-- Measurability of `ouCevV μ₀ T_star φ s` for measurable `φ`. -/
@[fun_prop]
theorem measurable_ouCevV {d : ℕ} (μ₀ : Measure (Euc(d))) [SFinite μ₀] (T_star : ℝ)
    {φ : Euc(d) → ℝ} (hφ : Measurable φ) (s : ℝ) : Measurable (ouCevV μ₀ T_star φ s) := by
  by_cases hs : s < T_star
  · rw [show ouCevV μ₀ T_star φ s = fun x ↦
        (∫ y : Euc(d), φ y * ouTransitionDensity (T_star - s) y x ∂μ₀) /
          ouForwardDensity μ₀ (T_star - s) x from funext (ouCevV_of_lt μ₀ hs φ),
      ouForwardDensity_def]
    exact ((hφ.comp measurable_fst).mul (measurable_ouTransitionDensity_pair
      (T_star - s))).stronglyMeasurable.integral_prod_left.measurable.div
      (measurable_ouTransitionDensity_pair
        (T_star - s)).stronglyMeasurable.integral_prod_left.measurable
  · rwa [show ouCevV μ₀ T_star φ s = φ from funext (ouCevV_of_le μ₀ (le_of_not_gt hs) φ)]

/-- Uniform bound on `|ouCevV μ₀ T_star φ s x|` when `|φ y| ≤ M`. -/
theorem abs_ouCevV_le {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (T_star : ℝ) {φ : Euc(d) → ℝ} (hφ : Measurable φ) {M : ℝ} (hbdd : ∀ y, |φ y| ≤ M)
    (s : ℝ) (x : Euc(d)) : |ouCevV μ₀ T_star φ s x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (φ x)).trans (hbdd x)
  by_cases hs : s < T_star
  · rw [ouCevV_of_lt μ₀ hs]
    by_cases hμ₀ : μ₀ = 0
    · simp [hμ₀, ouForwardDensity_apply, hM0]
    · have ht : 0 < T_star - s := sub_pos.mpr hs
      have hden := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht x
      have hint := integrable_mul_ouTransitionDensity_left μ₀ ht ⟨hφ, M, hbdd⟩ x
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      calc |∫ y, φ y * ouTransitionDensity (T_star - s) y x ∂μ₀|
          ≤ ∫ y, |φ y * ouTransitionDensity (T_star - s) y x| ∂μ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ y, M * ouTransitionDensity (T_star - s) y x ∂μ₀ :=
            integral_mono hint.abs ((integrable_ouTransitionDensity_left μ₀ ht x).const_mul M)
              fun y ↦ by
                rw [abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg _ y x)]
                exact mul_le_mul_of_nonneg_right (hbdd y) (ouTransitionDensity_nonneg _ y x)
        _ = M * ouForwardDensity μ₀ (T_star - s) x := by
            rw [integral_const_mul, ← ouForwardDensity_apply]
  · rw [ouCevV_of_le μ₀ (le_of_not_gt hs)]; exact hbdd x

/-- Clearing the denominator in `ouCevV`:
$\rho(x, T_* - s)\,\cev{v}(x, s) = \int \varphi(y)\,p_{T_* - s}(y, x)\,\mathrm{d}\mu_0(y)$. -/
theorem ouForwardDensity_mul_ouCevV {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s : ℝ} (hs : s < T_star) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouForwardDensity μ₀ (T_star - s) x * ouCevV μ₀ T_star φ s x =
      ∫ y : Euc(d), φ y * ouTransitionDensity (T_star - s) y x ∂μ₀ := by
  rw [ouCevV_of_lt μ₀ hs]
  exact mul_div_cancel₀ _ (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ (sub_pos.mpr hs) x).ne'

/-- Lebesgue density version of `ouForwardDensity_mul_ouCevV` when $\mu_0 = \rho_0\,\mathrm{d}y$. -/
theorem ouForwardDensity_mul_ouCevV_withDensity {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    (hρ₀_m : Measurable ρ₀) (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y)
    [IsFiniteMeasure (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y))]
    (hμ₀ : volume.withDensity (fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)) ≠ 0)
    {T_star s : ℝ} (hs : s < T_star) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouForwardDensity (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) (T_star - s) x *
        ouCevV (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) T_star φ s x =
      ∫ y : Euc(d), φ y * ouTransitionDensity (T_star - s) y x * ρ₀ y ∂volume := by
  rw [ouForwardDensity_mul_ouCevV _ hμ₀ hs φ x, integral_withDensity_eq_integral_toReal_smul
    hρ₀_m.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hρ₀_nn y), smul_eq_mul]; ring)

/-- Bayes integral representation of `ouCevV` when $\mu_0 = \rho_0\,\mathrm{d}y$ and $s < T_*$. -/
theorem ouCevV_eq_integral_bayes_withDensity {d : ℕ} {ρ₀ : Euc(d) → ℝ}
    (hρ₀_m : Measurable ρ₀) (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y)
    [IsFiniteMeasure (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y))]
    (hμ₀ : volume.withDensity (fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)) ≠ 0)
    {T_star s : ℝ} (hs : s < T_star) (φ : Euc(d) → ℝ) (x : Euc(d)) :
    ouCevV (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) T_star φ s x =
      ∫ y : Euc(d), φ y * (ouTransitionDensity (T_star - s) y x * ρ₀ y /
        ouForwardDensity (volume.withDensity fun z ↦ ENNReal.ofReal (ρ₀ z)) (T_star - s) x)
        ∂volume := by
  let μ₀ := volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)
  have hden := (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ (sub_pos.mpr hs) x).ne'
  rw [← mul_div_cancel_left₀ (ouCevV μ₀ T_star φ s x) hden,
    ouForwardDensity_mul_ouCevV_withDensity hρ₀_m hρ₀_nn hμ₀ hs φ x, ← integral_div]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [μ₀]; field_simp [hden])

/-- Disintegration identity linking `ouJointLaw μ₀ (T_star - s)` and `ouCevV`. -/
theorem integral_mul_ouCevV_eq_ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s : ℝ} (hs : s < T_star) {φ ψ : Euc(d) → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    ∫ p : Euc(d) × Euc(d), ψ p.2 * φ p.1 ∂(ouJointLaw μ₀ (T_star - s)) =
      ∫ x : Euc(d), ψ x * ouCevV μ₀ T_star φ s x ∂(ouForwardMeasure μ₀ (T_star - s)) := by
  by_cases hμ₀ : μ₀ = 0
  · subst hμ₀; simp [ouJointLaw_def, ouForwardMeasure_def, Measure.compProd_zero_left,
      Measure.bind_zero_left]
  · set t := T_star - s; have ht : 0 < t := sub_pos.mpr hs
    have : IsFiniteMeasure (ouJointLaw μ₀ t) := by rw [ouJointLaw_def]; infer_instance
    rcases hφ.exists_abs_le with ⟨Mφ, hMφ⟩; rcases hψ.exists_abs_le with ⟨Mψ, hMψ⟩
    have hMψ0 : 0 ≤ Mψ := (abs_nonneg (ψ 0)).trans (hMψ 0)
    have hint_j : Integrable (fun p : Euc(d) × Euc(d) ↦ ψ p.2 * φ p.1) (ouJointLaw μ₀ t) :=
      Integrable.of_bound ((hψ.measurable.comp measurable_snd).mul
        (hφ.measurable.comp measurable_fst)).aestronglyMeasurable (Mψ * Mφ) (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMψ p.2) (hMφ p.1) (abs_nonneg _) hMψ0)
    have hb_y (y : Euc(d)) : Integrable (fun x ↦ ψ x * φ y * ouTransitionDensity t y x) volume :=
      ((integrable_ouTransitionDensity ht y).const_mul (Mψ * Mφ)).mono'
        ((hψ.measurable.mul measurable_const).mul
          (continuous_ouTransitionDensity_right ht y).measurable).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ouTransitionDensity_nonneg t y x)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hMψ x) (hMφ y) (abs_nonneg _) hMψ0) (ouTransitionDensity_nonneg t y x))
    have hint_prod : Integrable (fun q : Euc(d) × Euc(d) ↦
        ψ q.2 * φ q.1 * ouTransitionDensity t q.1 q.2) (μ₀.prod volume) := by
      refine (integrable_prod_iff (((hψ.measurable.comp measurable_snd).mul
        (hφ.measurable.comp measurable_fst)).mul
        (measurable_ouTransitionDensity_pair t)).aestronglyMeasurable).mpr ⟨.of_forall hb_y, ?_⟩
      refine (integrable_const (Mψ * Mφ)).mono' ((((hψ.measurable.comp measurable_snd).mul
        (hφ.measurable.comp measurable_fst)).mul (measurable_ouTransitionDensity_pair
          t)).stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x, ‖ψ x * φ y * ouTransitionDensity t y x‖ ∂volume
          ≤ ∫ x, Mψ * Mφ * ouTransitionDensity t y x ∂volume :=
            integral_mono (hb_y y).norm ((integrable_ouTransitionDensity ht y).const_mul _)
              fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (ouTransitionDensity_nonneg t y x)]
                exact mul_le_mul_of_nonneg_right (mul_le_mul (hMψ x) (hMφ y) (abs_nonneg _) hMψ0)
                  (ouTransitionDensity_nonneg t y x)
        _ = Mψ * Mφ := by rw [integral_const_mul, integral_ouTransitionDensity_eq_one ht y, mul_one]
    have hlhs : ∫ p : Euc(d) × Euc(d), ψ p.2 * φ p.1 ∂(ouJointLaw μ₀ t) =
        ∫ y, ∫ x, ψ x * φ y * ouTransitionDensity t y x ∂volume ∂μ₀ := by
      rw [ouJointLaw_def] at hint_j ⊢
      rw [Measure.integral_compProd hint_j]
      refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
      rw [ouTransitionKernel_of_nonneg ht.le,
        ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht y,
        integral_withDensity_eq_integral_toReal_smul
          (continuous_ouTransitionDensity_right ht y).measurable.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (ouTransitionDensity_nonneg t y x), smul_eq_mul]
        ring)
    rw [hlhs, integral_integral_swap hint_prod, show (fun x ↦ ∫ y, ψ x * φ y *
        ouTransitionDensity t y x ∂μ₀) = fun x ↦ (ψ x * ouCevV μ₀ T_star φ s x) *
        ouForwardDensity μ₀ t x from funext fun x ↦ by
      rw [show (fun y ↦ ψ x * φ y * ouTransitionDensity t y x) =
          fun y ↦ ψ x * (φ y * ouTransitionDensity t y x) from funext fun y ↦ by ring,
        integral_const_mul, ← ouForwardDensity_mul_ouCevV μ₀ hμ₀ hs φ x]; ring,
      ouForwardMeasure_eq_withDensity μ₀ ht, integral_withDensity_eq_integral_toReal_smul
        (continuous_ouForwardDensity μ₀ ht).measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (ouForwardDensity_nonneg μ₀ t x), smul_eq_mul]; ring)

/-- Set-integral disintegration over `univ ×ˢ B` under `ouJointLaw μ₀ (T_star - s)`. -/
theorem setIntegral_ouJointLaw_univ_prod {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s : ℝ} (hs : s < T_star) {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ)
    {B : Set (Euc(d))} (hB : MeasurableSet B) :
    ∫ p in Set.univ ×ˢ B, φ p.1 ∂(ouJointLaw μ₀ (T_star - s)) =
      ∫ x in B, ouCevV μ₀ T_star φ s x ∂(ouForwardMeasure μ₀ (T_star - s)) := by
  have hBbm : IsBoundedMeasurable (B.indicator (fun _ ↦ (1 : ℝ))) :=
    ⟨measurable_const.indicator hB, 1, fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩
  rw [← integral_indicator (MeasurableSet.univ.prod hB), ← integral_indicator hB,
    show (Set.univ ×ˢ B).indicator (fun p : Euc(d) × Euc(d) ↦ φ p.1) =
      fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.2 * φ p.1 from by
      ext p; by_cases hp : p.2 ∈ B <;> simp [Set.mem_prod, hp],
    show B.indicator (ouCevV μ₀ T_star φ s) =
      fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x * ouCevV μ₀ T_star φ s x from by
      ext x; by_cases hx : x ∈ B <;> simp [hx]]
  exact integral_mul_ouCevV_eq_ouJointLaw μ₀ hs hφ hBbm

/-- **Regular conditional expectation characterization of `ouCevV`**:
$\cev{v}(X_{T_* - s}, s) = \mathbb{E}[\varphi(X_0) \mid X_{T_* - s}]$ a.s. under `ouJointLaw`. -/
theorem condExp_fst_ouJointLaw_eq_ouCevV {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {T_star s : ℝ} (hs : s ≤ T_star) {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ) :
    (ouJointLaw μ₀ (T_star - s))[fun p : Euc(d) × Euc(d) ↦ φ p.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[ouJointLaw μ₀ (T_star - s)]
      fun p ↦ ouCevV μ₀ T_star φ s p.2 := by
  have hm : MeasurableSpace.comap (Prod.snd : Euc(d) × Euc(d) → Euc(d)) inferInstance ≤
      (inferInstance : MeasurableSpace (Euc(d) × Euc(d))) :=
    (measurable_snd (α := Euc(d)) (β := Euc(d))).comap_le
  have : IsFiniteMeasure (ouJointLaw μ₀ (T_star - s)) := by rw [ouJointLaw_def]; infer_instance
  rcases hφ.exists_abs_le with ⟨M, hM⟩
  have hφ_int : Integrable (fun p : Euc(d) × Euc(d) ↦ φ p.1) (ouJointLaw μ₀ (T_star - s)) :=
    Integrable.of_bound (hφ.measurable.comp measurable_fst).aestronglyMeasurable M
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM p.1)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
      (fun p : Euc(d) × Euc(d) ↦ ouCevV μ₀ T_star φ s p.2) :=
    ((measurable_ouCevV μ₀ T_star hφ.measurable s).comp
      (comap_measurable Prod.snd)).stronglyMeasurable
  have hg_int : Integrable (fun p : Euc(d) × Euc(d) ↦ ouCevV μ₀ T_star φ s p.2)
      (ouJointLaw μ₀ (T_star - s)) :=
    Integrable.of_bound (hg_sm.mono hm).aestronglyMeasurable M (.of_forall fun p ↦ by
      simpa [Real.norm_eq_abs] using abs_ouCevV_le μ₀ T_star hφ.measurable hM s p.2)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hφ_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases MeasurableSpace.measurableSet_comap.mp hS with ⟨B, hB, rfl⟩
  rcases lt_or_eq_of_le hs with hlt | rfl
  · have hg_eq : ∫ p in Prod.snd ⁻¹' B, ouCevV μ₀ T_star φ s p.2 ∂(ouJointLaw μ₀ (T_star - s)) =
        ∫ x in B, ouCevV μ₀ T_star φ s x ∂(ouForwardMeasure μ₀ (T_star - s)) := by
      rw [← integral_indicator (hm _ hS), show (Prod.snd ⁻¹' B).indicator
          (fun p : Euc(d) × Euc(d) ↦ ouCevV μ₀ T_star φ s p.2) =
          fun p ↦ B.indicator (ouCevV μ₀ T_star φ s) p.2 from by
          ext p; by_cases hp : p.2 ∈ B <;> simp [hp],
        ← integral_indicator hB, ← ouJointLaw_snd μ₀ (T_star - s), Measure.snd,
        integral_map measurable_snd.aemeasurable
          ((measurable_ouCevV μ₀ T_star hφ.measurable s).indicator hB).aestronglyMeasurable]
    rw [hg_eq, show (Prod.snd ⁻¹' B : Set (Euc(d) × Euc(d))) = Set.univ ×ˢ B from by ext p; simp,
      setIntegral_ouJointLaw_univ_prod μ₀ hlt hφ hB]
  · simp only [sub_self, ouCevV_terminal, ouJointLaw_zero]
    have hSB : MeasurableSet (Prod.snd ⁻¹' B : Set (Euc(d) × Euc(d))) := measurable_snd hB
    have hm2 : AEStronglyMeasurable
        ((Prod.snd ⁻¹' B).indicator (fun p : Euc(d) × Euc(d) ↦ φ p.2))
        (Measure.map (fun y : Euc(d) ↦ (y, y)) μ₀) :=
      ((hφ.measurable.comp measurable_snd).indicator hSB).aestronglyMeasurable
    have hm1 : AEStronglyMeasurable
        ((Prod.snd ⁻¹' B).indicator (fun p : Euc(d) × Euc(d) ↦ φ p.1))
        (Measure.map (fun y : Euc(d) ↦ (y, y)) μ₀) :=
      ((hφ.measurable.comp measurable_fst).indicator hSB).aestronglyMeasurable
    have hdiag : AEMeasurable (fun y : Euc(d) ↦ (y, y)) μ₀ :=
      (measurable_id.prodMk measurable_id : Measurable fun y : Euc(d) ↦ (y, y)).aemeasurable
    rw [← integral_indicator hSB, ← integral_indicator hSB,
      integral_map hdiag hm2, integral_map hdiag hm1]
    exact integral_congr_ae (.of_forall fun y ↦ by
      by_cases hy : (y, y) ∈ Prod.snd ⁻¹' B <;> simp [hy])

/-- Shifted forward-density quotient identity for `ouCevV` when `φ + c ≥ 0`. -/
lemma ouForwardDensity_shift_eq {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star u : ℝ} (hu : u < T_star) {φ : Euc(d) → ℝ}
    (hφ : IsBoundedMeasurable φ) (c : ℝ) (hc : ∀ y, 0 ≤ φ y + c) (y : Euc(d)) :
    let muPlus := μ₀.withDensity fun z ↦ ENNReal.ofReal (φ z + c)
    ouCevV μ₀ T_star φ u y =
      ouForwardDensity muPlus (T_star - u) y / ouForwardDensity μ₀ (T_star - u) y - c := by
  intro muPlus; have ht : 0 < T_star - u := sub_pos.mpr hu
  have hden := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht y
  have hnum : ouForwardDensity muPlus (T_star - u) y =
      (∫ z, φ z * ouTransitionDensity (T_star - u) z y ∂μ₀) +
        c * ouForwardDensity μ₀ (T_star - u) y := by
    dsimp only [muPlus]
    rw [ouForwardDensity_apply, integral_withDensity_eq_integral_toReal_smul
      (hφ.measurable.add_const c).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun z ↦ (ENNReal.ofReal (φ z + c)).toReal • ouTransitionDensity (T_star - u) z y) =
        fun z ↦ φ z * ouTransitionDensity (T_star - u) z y +
          c * ouTransitionDensity (T_star - u) z y from funext fun z ↦ by
        rw [ENNReal.toReal_ofReal (hc z), smul_eq_mul]; ring,
      integral_add (integrable_mul_ouTransitionDensity_left μ₀ ht hφ y)
        ((integrable_ouTransitionDensity_left μ₀ ht y).const_mul c),
      integral_const_mul, ← ouForwardDensity_apply]
  rw [ouCevV_of_lt μ₀ hu, hnum, add_div, mul_div_cancel_right₀ _ hden.ne', add_sub_cancel_right]

private lemma isFiniteMeasure_withDensity_shift {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ) :
    ∃ c : ℝ, (∀ z, 0 ≤ φ z + c) ∧ (∀ z, φ z + c ≤ c + c - 1) ∧
      IsFiniteMeasure (μ₀.withDensity fun z ↦ ENNReal.ofReal (φ z + c)) := by
  rcases hφ.exists_abs_le with ⟨M, hM⟩; let c : ℝ := max M 0 + 1
  have hcb : ∀ z, φ z + c ≤ c + c - 1 := fun z ↦ by
    have hz : φ z ≤ max M 0 := (le_abs_self (φ z)).trans ((hM z).trans (le_max_left M 0))
    dsimp only [c]; linarith
  refine ⟨c, fun z ↦ by linarith [abs_le.mp ((hM z).trans (le_max_left M 0))], hcb, ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hcb z)).trans_lt (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ _))⟩⟩

/-- Spatial $C^2$ regularity of $\cev{v}(\cdot, s)$ for $s < T_*$. -/
theorem contDiff_two_ouCevV {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s : ℝ} (hs : s < T_star) {φ : Euc(d) → ℝ}
    (hφ : IsBoundedMeasurable φ) : ContDiff ℝ 2 (ouCevV μ₀ T_star φ s) := by
  obtain ⟨c, hc, _, _⟩ := isFiniteMeasure_withDensity_shift μ₀ hφ
  rw [show ouCevV μ₀ T_star φ s = fun y ↦ ouForwardDensity (μ₀.withDensity fun z ↦
      ENNReal.ofReal (φ z + c)) (T_star - s) y / ouForwardDensity μ₀ (T_star - s) y - c from
    funext (ouForwardDensity_shift_eq μ₀ hμ₀ hs hφ c hc)]
  have ht : 0 < T_star - s := sub_pos.mpr hs
  exact ((contDiff_two_ouForwardDensity _ ht).div (contDiff_two_ouForwardDensity μ₀ ht)
    fun y ↦ (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht y).ne').sub contDiff_const

/-- **Reverse Kolmogorov backward PDE for `ouCevV`**:
$\partial_s \cev{v}(x, s) = -R[\cev{v}(\cdot, s), s](x)$. -/
theorem hasDerivAt_ouCevV {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ ≠ 0) {T_star s : ℝ} (hs : s < T_star) {φ : Euc(d) → ℝ}
    (hφ : IsBoundedMeasurable φ) (x : Euc(d)) :
    HasDerivAt (fun u ↦ ouCevV μ₀ T_star φ u x)
      (-reverseGenerator (fun y t ↦ ouForwardDensity μ₀ t y) T_star
        (ouCevV μ₀ T_star φ s) s x) s := by
  obtain ⟨c, hc, _, _⟩ := isFiniteMeasure_withDensity_shift μ₀ hφ
  let muPlus := μ₀.withDensity fun z ↦ ENNReal.ofReal (φ z + c)
  have ht : 0 < T_star - s := sub_pos.mpr hs
  have hden_pos := ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht x
  have hev : (fun u ↦ ouCevV μ₀ T_star φ u x) =ᶠ[𝓝 s] fun u ↦
      ouForwardDensity muPlus (T_star - u) x / ouForwardDensity μ₀ (T_star - u) x - c :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun u hu ↦
      ouForwardDensity_shift_eq μ₀ hμ₀ hu hφ c hc x
  have hd_quot := by
    simpa only [Pi.div_apply, sub_zero] using
      ((hasDerivAt_ouForwardDensity_sub muPlus hs x).div
        (hasDerivAt_ouForwardDensity_sub μ₀ hs x) hden_pos.ne').sub_const c
  have hc2_v := contDiff_two_ouCevV μ₀ hμ₀ hs hφ
  have hrhoPlus_eq : ouForwardDensity muPlus (T_star - s) = fun y ↦
      ouForwardDensity μ₀ (T_star - s) y * (ouCevV μ₀ T_star φ s y + c) := funext fun y ↦ by
    have h1 := ouForwardDensity_shift_eq μ₀ hμ₀ hs hφ c hc y
    dsimp only [muPlus] at h1 ⊢; rw [h1, sub_add_cancel]
    exact (mul_div_cancel₀ _ (ouForwardDensity_pos_of_ne_zero μ₀ hμ₀ ht y).ne').symm
  have hdiff := ouFokkerPlanckOp_mul_sub_eq_reverseGenerator
    (ρ := fun y t ↦ ouForwardDensity μ₀ t y) (T_star := T_star) (s := s)
    (u := fun y ↦ ouCevV μ₀ T_star φ s y + c) x (contDiff_two_ouForwardDensity μ₀ ht) hden_pos
    (hc2_v.add (contDiff_const (c := c)))
  have hpi : ∀ i : Fin d, eucPartial i (fun y ↦ ouCevV μ₀ T_star φ s y + c) =
      eucPartial i (ouCevV μ₀ T_star φ s) := fun i ↦ funext fun y ↦ by
    rw [eucPartial_apply, eucPartial_apply,
      (((hc2_v.contDiffAt (x := y)).differentiableAt (by norm_num)).hasFDerivAt.add_const c).fderiv]
  have hgen_c : reverseGenerator (fun y t ↦ ouForwardDensity μ₀ t y) T_star
      (fun y ↦ ouCevV μ₀ T_star φ s y + c) s x =
      reverseGenerator (fun y t ↦ ouForwardDensity μ₀ t y) T_star
        (ouCevV μ₀ T_star φ s) s x := by
    have hgc : eucGrad (fun y ↦ ouCevV μ₀ T_star φ s y + c) x =
        eucGrad (ouCevV μ₀ T_star φ s) x := by ext i; simp [eucGrad_coord]
    have hlc : eucLaplacian (fun y ↦ ouCevV μ₀ T_star φ s y + c) x =
        eucLaplacian (ouCevV μ₀ T_star φ s) x := by
      simp [eucLaplacian_apply, eucHessian_apply, hpi]
    simp only [reverseGenerator_apply, hgc, hlc]
  refine (hd_quot.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hrhoPlus_eq, ← hgen_c]
  have hnum_eq : -ouFokkerPlanckOp (fun y ↦ ouForwardDensity μ₀ (T_star - s) y *
        (ouCevV μ₀ T_star φ s y + c)) x * ouForwardDensity μ₀ (T_star - s) x -
      ouForwardDensity μ₀ (T_star - s) x * (ouCevV μ₀ T_star φ s x + c) *
        (-ouFokkerPlanckOp (ouForwardDensity μ₀ (T_star - s)) x) =
      -(ouForwardDensity μ₀ (T_star - s) x ^ 2 *
        reverseGenerator (fun y t ↦ ouForwardDensity μ₀ t y) T_star
          (fun y ↦ ouCevV μ₀ T_star φ s y + c) s x) := by
    linear_combination -(ouForwardDensity μ₀ (T_star - s) x) * hdiff
  rw [hnum_eq, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hden_pos.ne')]

/-- Terminal convergence of `ouCevV` as $s \to T_*^-$. -/
theorem tendsto_ouCevV_terminal {d : ℕ} {ρ₀ : Euc(d) → ℝ} (hρ₀_m : Measurable ρ₀)
    (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y) {Mρ : ℝ} (hρ₀_le : ∀ y, ρ₀ y ≤ Mρ)
    [IsFiniteMeasure (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y))]
    (T_star : ℝ) {x : Euc(d)} (hρ₀_cont : ContinuousAt ρ₀ x) (hρ₀_pos : 0 < ρ₀ x)
    {φ : Euc(d) → ℝ} (hφ : IsBoundedMeasurable φ) (hφ_cont : ContinuousAt φ x) :
    Filter.Tendsto
      (fun s ↦ ouCevV (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)) T_star φ s x)
      (𝓝[<] T_star) (𝓝 (φ x)) := by
  let μ₀ := volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)
  have hμ₀ : μ₀ ≠ 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hρ₀_cont (ρ₀ x / 2) (half_pos hρ₀_pos)
    have hpos_μ₀ : 0 < μ₀ (Metric.ball x δ) := by
      rw [withDensity_apply _ measurableSet_ball, setLIntegral_pos_iff hρ₀_m.ennreal_ofReal]
      exact (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (Set.subset_inter
        (fun y hy ↦ by simp [show 0 < ρ₀ y by
          linarith [abs_sub_lt_iff.mp (Real.dist_eq (ρ₀ y) (ρ₀ x) ▸ hball hy)]]) fun _ h ↦ h))
    intro h0; simp [h0] at hpos_μ₀
  obtain ⟨c, hc, hcb, _⟩ := isFiniteMeasure_withDensity_shift μ₀ hφ
  let muPlus : Measure (Euc(d)) := volume.withDensity fun z ↦ ENNReal.ofReal ((φ z + c) * ρ₀ z)
  have hmuPlus_eq : muPlus = μ₀.withDensity (fun z ↦ ENNReal.ofReal (φ z + c)) := by
    dsimp only [muPlus, μ₀]
    rw [← withDensity_mul volume hρ₀_m.ennreal_ofReal (hφ.measurable.add_const c).ennreal_ofReal]
    exact withDensity_congr_ae (.of_forall fun z ↦ by
      simp only [Pi.mul_apply]; rw [mul_comm (φ z + c) (ρ₀ z), ENNReal.ofReal_mul (hρ₀_nn z)])
  have ht_tend : Filter.Tendsto (fun s : ℝ ↦ T_star - s) (𝓝[<] T_star) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa [sub_self] using ((tendsto_const_nhds (x := T_star)).sub
        (tendsto_id (x := 𝓝 T_star))).mono_left nhdsWithin_le_nhds),
        eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr hs⟩
  have h1 := (tendsto_ouForwardDensity_zero ((hφ.measurable.add_const c).mul hρ₀_m)
    (fun z ↦ mul_nonneg (hc z) (hρ₀_nn z)) (fun z ↦ mul_le_mul (hcb z)
      ((hρ₀_le z).trans (le_max_left Mρ 0)) (hρ₀_nn z) (by linarith [hc z, hcb z]))
    ((hφ_cont.add continuousAt_const).mul hρ₀_cont)).comp ht_tend
  have h2 := (tendsto_ouForwardDensity_zero hρ₀_m hρ₀_nn hρ₀_le hρ₀_cont).comp ht_tend
  have hlim := (h1.div h2 hρ₀_pos.ne').sub_const c
  simp only [Pi.mul_apply] at hlim
  rw [show (φ x + c) * ρ₀ x / ρ₀ x - c = φ x by field_simp [hρ₀_pos.ne']; ring] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < T_star) ↦ ?_)
  rw [show (volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal ((φ y + c) * ρ₀ y)) = muPlus from
    rfl, hmuPlus_eq]
  exact (ouForwardDensity_shift_eq μ₀ hμ₀ hs hφ c hc x).symm

end ReverseTerminalExpectation

end Papers.arxiv_2501_17054

end
