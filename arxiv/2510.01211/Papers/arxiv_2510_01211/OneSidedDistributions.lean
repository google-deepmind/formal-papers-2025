module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.SubordinatorFourier
public import PaperLib.Probability.LevyProcess.TemperedStable
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Gamma.CharFun

import PaperLib.Probability.Density.Convolution
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.ComplexMGF

/-!
# One-Sided Tempered Stable Distributions, Densities, and Cosine Integral Bounds

Formalization of the one-sided tempered stable theory in Section 2.2.1
(`sections/2_ts_distributions.tex`) and the trigonometric power-exponential upper bound in
Appendix A.1 (`sections/10_appendix.tex`, lines 1–99) of Agazzotti and Aguilar
(`arXiv:2510.01211v2`) under standard Lean axioms:

- **One-sided positive tempered stable laws** (`tsPlusLevyDensity`, `tsPlusLevyMeasure`,
  `tsPlusMeasure`, `tsPlusProcess`, `tsPlusDensity`): Lévy–Khintchine characteristic function,
  bridges to `ProbabilityTheory.gammaLevyMeasure`, `ProbabilityTheory.gammaMeasure`, and
  `ProbabilityTheory.temperedStableLevyMeasure`, closed-form characteristic function, Poisson
  random measure subordinator realization with stationary independent increments, continuous
  Fourier-inversion density supported on $[0, \infty)$, Esscher exponential tilting, and Laplace
  transform on $(-\lambda, \infty)$.
- **Trigonometric power-exponential upper bound** (`tsCosineBound`,
  `integral_cos_sub_one_mul_rpow_exp_le_Ioc`, `integral_cos_sub_one_mul_rpow_exp_le`,
  `norm_charFun_tsPlusMeasure_le`, `integrable_exp_mul_tsCosineBound`,
  `integrable_charFun_tsPlusMeasure`): Taylor estimation on $(0, 1/\lvert u\rvert]$ and
  stretched-exponential high-frequency decay of one-sided tempered stable characteristic functions.
- **One-sided negative tempered stable laws** (`tsMinusLevyDensity`, `tsMinusLevyMeasure`,
  `tsMinusMeasure`, `tsMinusDensity`): reflection duality, Lévy–Khintchine and closed-form
  characteristic functions, density reflection, and `HasLaw` sign equivalence.

## Main declarations

- `Papers.arxiv_2510_01211.tsPlusLevyDensity`, `Papers.arxiv_2510_01211.tsPlusLevyMeasure`,
  `Papers.arxiv_2510_01211.tsPlusMeasure`, `Papers.arxiv_2510_01211.tsPlusProcess`,
  `Papers.arxiv_2510_01211.tsPlusDensity`
- `Papers.arxiv_2510_01211.charFun_tsPlusMeasure_eq_levyKhintchine`,
  `Papers.arxiv_2510_01211.tsPlusMeasure_zero_beta`,
  `Papers.arxiv_2510_01211.charFun_tsPlusMeasure`,
  `Papers.arxiv_2510_01211.hasLaw_tsPlusProcess_sub`,
  `Papers.arxiv_2510_01211.integral_Ioi_exp_neg_mul_tsPlusDensity`
- `Papers.arxiv_2510_01211.tsCosineBound`,
  `Papers.arxiv_2510_01211.integral_cos_sub_one_mul_rpow_exp_le_Ioc`,
  `Papers.arxiv_2510_01211.integral_cos_sub_one_mul_rpow_exp_le`,
  `Papers.arxiv_2510_01211.norm_charFun_tsPlusMeasure_le`,
  `Papers.arxiv_2510_01211.integrable_exp_mul_tsCosineBound`,
  `Papers.arxiv_2510_01211.integrable_charFun_tsPlusMeasure`
- `Papers.arxiv_2510_01211.tsMinusLevyDensity`, `Papers.arxiv_2510_01211.tsMinusLevyMeasure`,
  `Papers.arxiv_2510_01211.tsMinusMeasure`, `Papers.arxiv_2510_01211.tsMinusDensity`,
  `Papers.arxiv_2510_01211.charFun_tsMinusMeasure`

## Source correspondence

- `sections/2_ts_distributions.tex`: `\label{eq:chf-levy-measure}`,
  `\label{char_TS-}`.
- `sections/10_appendix.tex`: `\label{lem:bound-integral}` and `\label{eq:bound-cos-integral}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Elementary measure and real-analysis helpers -/

private lemma withDensity_map_neg {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity fun x ↦ f (-x) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  nth_rw 1 [← Measure.map_neg_eq_self (μ := volume)]
  rw [lintegral_map (hf.indicator (measurable_neg hs)) measurable_neg]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma cos_sub_one_le_quad_quartic (s : ℝ) :
    Real.cos s - 1 ≤ -s ^ 2 / 2 + s ^ 4 / 24 := by
  have hnonneg {t : ℝ} (ht : 0 ≤ t) : Real.cos t - 1 ≤ -t ^ 2 / 2 + t ^ 4 / 24 := by
    have hsin : ∀ u ∈ Ici (0 : ℝ), u - u ^ 3 / 6 ≤ Real.sin u := fun u hu ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (f := fun v : ℝ ↦ Real.sin v - (v - v ^ 3 / 6)) (by fun_prop)
        (fun v _ ↦ by fun_prop) fun v _ ↦ by
          have hd0 := (Real.hasDerivAt_sin v).sub
            ((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6))
          have hd : HasDerivAt (fun w : ℝ ↦ Real.sin w - (w - w ^ 3 / 6))
              (Real.cos v - (1 - v ^ 2 / 2)) v :=
            (hd0.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun w ↦ by simp)).congr_deriv (by push_cast; ring)
          rw [hd.deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := v)]
      have h0 := hm (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu; simp at h0; linarith
    have hcos := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (f := fun u : ℝ ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (by fun_prop)
      (fun u _ ↦ by fun_prop) fun u hu ↦ by
        have hd0 := (((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
        have hd : HasDerivAt (fun w : ℝ ↦ (1 - w ^ 2 / 2 + w ^ 4 / 24) - Real.cos w)
            (-(u - u ^ 3 / 6) + Real.sin u) u :=
          (hd0.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ by simp)).congr_deriv (by push_cast; ring)
        rw [hd.deriv]; linarith [hsin u (interior_subset hu)]
    have h0 := hcos (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht; simp at h0; linarith
  have habs := hnonneg (abs_nonneg s)
  rwa [Real.cos_abs, sq_abs, show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs,
    show (s ^ 2) ^ 2 = s ^ 4 by ring] at habs

private lemma cos_sub_one_le_eleven_div_twenty_four {s : ℝ} (hs : |s| ≤ 1) :
    Real.cos s - 1 ≤ -(11 / 24 : ℝ) * s ^ 2 := by
  have hsq : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have h4 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s, show s ^ 4 = s ^ 2 * s ^ 2 by ring]
  linarith [cos_sub_one_le_quad_quartic s]

private lemma prmSubordinator_law_congr {ν₁ ν₂ : Measure ℝ} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h : ν₁ = ν₂) (t : ℝ) :
    Measure.map (ProbabilityTheory.prmSubordinator ν₁ t)
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod ν₁).poissonLaw) =
      Measure.map (ProbabilityTheory.prmSubordinator ν₂ t)
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod ν₂).poissonLaw) := by
  subst h; rfl

private lemma charFun_map_neg (μ : Measure ℝ) (u : ℝ) :
    charFun (μ.map Neg.neg) u = charFun μ (-u) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))

/-! ### Part 1: One-sided positive tempered stable Lévy measures and processes -/

/-- Lévy density $\alpha e^{-\lambda x} / x^{1+\beta}\,\mathbf{1}_{(0,\infty)}(x)$ of the
one-sided positive tempered stable law for $\alpha > 0$, $0 \le \beta < 1$, and $\lambda > 0$
(zero outside the admissible parameter and jump domain). -/
def tsPlusLevyDensity (α β lam x : ℝ) : ℝ :=
  if 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam ∧ 0 < x then α * Real.exp (-(lam * x)) / x ^ (1 + β) else 0

theorem tsPlusLevyDensity_def (α β lam x : ℝ) :
    tsPlusLevyDensity α β lam x =
      if 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam ∧ 0 < x then
        α * Real.exp (-(lam * x)) / x ^ (1 + β)
      else 0 := by rfl

@[simp, grind =] theorem tsPlusLevyDensity_of_pos {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hx : 0 < x) :
    tsPlusLevyDensity α β lam x = α * Real.exp (-(lam * x)) / x ^ (1 + β) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, hβ0, hβ1, hlam, hx⟩ h

@[simp, grind =] theorem tsPlusLevyDensity_of_nonpos {α β lam x : ℝ} (hx : x ≤ 0) :
    tsPlusLevyDensity α β lam x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.2 (not_lt.mpr hx)

/-- Nonnegativity of `tsPlusLevyDensity` for all parameters and jump sizes. -/
theorem tsPlusLevyDensity_nonneg (α β lam x : ℝ) : 0 ≤ tsPlusLevyDensity α β lam x := by
  rw [tsPlusLevyDensity_def]; split_ifs with h
  · exact div_nonneg (mul_nonneg h.1.le (Real.exp_nonneg _)) (Real.rpow_nonneg h.2.2.2.2.le _)
  · exact le_rfl

/-- Measurability of `tsPlusLevyDensity α β lam`. -/
@[fun_prop] theorem measurable_tsPlusLevyDensity (α β lam : ℝ) :
    Measurable (tsPlusLevyDensity α β lam) := by
  by_cases hp : 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam
  · rw [show tsPlusLevyDensity α β lam =
        fun x ↦ if 0 < x then α * Real.exp (-(lam * x)) / x ^ (1 + β) else 0 by
      ext x; simp [tsPlusLevyDensity_def, hp]]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · rw [show tsPlusLevyDensity α β lam = fun _ ↦ 0 by
      ext x; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hp]
    exact measurable_const

/-- At $\beta = 0$, `tsPlusLevyDensity` coincides with `ProbabilityTheory.gammaLevyDensity` at
scale $\lambda^{-1}$. -/
theorem tsPlusLevyDensity_zero_beta (α lam x : ℝ) :
    tsPlusLevyDensity α 0 lam x = ProbabilityTheory.gammaLevyDensity α lam⁻¹ x := by
  rw [tsPlusLevyDensity_def, ProbabilityTheory.gammaLevyDensity_def]
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < x
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h.1, le_rfl, zero_lt_one, h.2.1, h.2.2⟩ hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h.1, inv_pos.mpr h.2.1, h.2.2⟩ hc,
      add_zero, Real.rpow_one, div_inv_eq_mul, mul_comm x lam]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2⟩ h,
      ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, inv_pos.mp hc.2.1, hc.2.2⟩ h]

/-- For $0 < \beta < 1$, `tsPlusLevyDensity` coincides with
`ProbabilityTheory.temperedStableLevyDensity β α lam`. -/
theorem tsPlusLevyDensity_pos_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (α lam x : ℝ) :
    tsPlusLevyDensity α β lam x = ProbabilityTheory.temperedStableLevyDensity β α lam x := by
  rw [tsPlusLevyDensity_def, ProbabilityTheory.temperedStableLevyDensity_def]
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < x
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h.1, hβ0.le, hβ1, h.2.1, h.2.2⟩ hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hβ0, by linarith, h.1, h.2.1, h.2.2⟩ hc, add_comm]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2⟩ h,
      ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩ h]

/-- Lévy measure of the one-sided positive tempered stable distribution on $\mathbb{R}$. -/
def tsPlusLevyMeasure (α β lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (tsPlusLevyDensity α β lam x)

theorem tsPlusLevyMeasure_def (α β lam : ℝ) :
    tsPlusLevyMeasure α β lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (tsPlusLevyDensity α β lam x) := by rfl

/-- Every `tsPlusLevyMeasure` is $\sigma$-finite. -/
theorem sigmaFinite_tsPlusLevyMeasure (α β lam : ℝ) :
    SigmaFinite (tsPlusLevyMeasure α β lam) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

local instance instSigmaFiniteTsPlusLevyMeasure (α β lam : ℝ) :
    SigmaFinite (tsPlusLevyMeasure α β lam) :=
  sigmaFinite_tsPlusLevyMeasure α β lam

/-- At $\beta = 0$, `tsPlusLevyMeasure` coincides with `ProbabilityTheory.gammaLevyMeasure` at
scale $\lambda^{-1}$. -/
theorem tsPlusLevyMeasure_zero_beta (α lam : ℝ) :
    tsPlusLevyMeasure α 0 lam = ProbabilityTheory.gammaLevyMeasure α lam⁻¹ := by
  simp_rw [tsPlusLevyMeasure_def, ProbabilityTheory.gammaLevyMeasure_def,
    tsPlusLevyDensity_zero_beta]

/-- For $0 < \beta < 1$, `tsPlusLevyMeasure` coincides with
`ProbabilityTheory.temperedStableLevyMeasure β α lam`. -/
theorem tsPlusLevyMeasure_pos_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (α lam : ℝ) :
    tsPlusLevyMeasure α β lam = ProbabilityTheory.temperedStableLevyMeasure β α lam := by
  simp_rw [tsPlusLevyMeasure_def, ProbabilityTheory.temperedStableLevyMeasure_def,
    tsPlusLevyDensity_pos_beta hβ0 hβ1]

/-- For $\alpha > 0$, $0 \le \beta < 1$, and $\lambda > 0$, `tsPlusLevyMeasure α β lam` is a
subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_tsPlusLevyMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) :
    ProbabilityTheory.IsSubordinatorLevyMeasure (tsPlusLevyMeasure α β lam) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · rw [tsPlusLevyMeasure_zero_beta]
    exact ProbabilityTheory.isSubordinatorLevyMeasure_gammaLevyMeasure hα (inv_pos.mpr hlam)
  · rw [tsPlusLevyMeasure_def]
    refine ProbabilityTheory.isSubordinatorLevyMeasure_withDensity
      (measurable_tsPlusLevyDensity α β lam) (tsPlusLevyDensity_nonneg α β lam)
      (fun _ hx ↦ tsPlusLevyDensity_of_nonpos hx) ?_ ?_
    · refine (((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
          (show -1 < -β by linarith)).const_mul α).mono'
        ((measurable_id.mul (measurable_tsPlusLevyDensity α β lam)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [tsPlusLevyDensity_of_pos hα hβpos.le hβ1 hlam hx.1,
        Real.norm_of_nonneg (mul_nonneg hx.1.le (div_nonneg (mul_nonneg hα.le (Real.exp_nonneg _))
          (Real.rpow_nonneg hx.1.le _))),
        show x * (α * Real.exp (-(lam * x)) / x ^ (1 + β)) =
          (α * x ^ (-β)) * Real.exp (-(lam * x)) by
          rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le,
            show x * (α * Real.exp (-(lam * x)) * x ^ (-(1 + β))) =
              α * (x ^ (1 : ℝ) * x ^ (-(1 + β))) * Real.exp (-(lam * x)) by
              rw [Real.rpow_one]; ring,
            ← Real.rpow_add hx.1]; ring_nf]
      exact mul_le_of_le_one_right (mul_nonneg hα.le (Real.rpow_nonneg hx.1.le _))
        (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
    · have hexp : IntegrableOn (fun x : ℝ ↦ α * Real.exp (-(lam * x))) (Ici 1) := by
        have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-lam * x)) (Ici 1) :=
          (integrableOn_Ici_iff_integrableOn_Ioi).mpr
            (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 1)
        exact IntegrableOn.congr_fun (h0.const_mul α) (fun x _ ↦ by ring_nf) measurableSet_Ici
      refine hexp.mono' (measurable_tsPlusLevyDensity α β lam).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : (1 : ℝ) ≤ x)
      rw [tsPlusLevyDensity_of_pos hα hβpos.le hβ1 hlam (zero_lt_one.trans_le hx),
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hα.le (Real.exp_nonneg _))
          (Real.rpow_nonneg (zero_le_one.trans hx) _))]
      exact div_le_self (mul_nonneg hα.le (Real.exp_nonneg _))
        (Real.one_le_rpow hx (by linarith))

private lemma restrict_Ioi_tsPlusLevyMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) :
    (tsPlusLevyMeasure α β lam).restrict (Ioi (0 : ℝ)) = tsPlusLevyMeasure α β lam := by
  have hQ := isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0 hβ1 hlam
  refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr ?_)
  change tsPlusLevyMeasure α β lam (Ioi (0 : ℝ))ᶜ = 0
  rw [compl_Ioi]
  exact hQ.1.2

/-- One-sided positive tempered stable probability distribution $\mathrm{TS}_+(\alpha, \beta,
\lambda)$ on $\mathbb{R}$, realized at unit time via the canonical Poisson random measure
subordinator. -/
def tsPlusMeasure (α β lam : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam then
    Measure.map (ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam) 1)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw)
  else 0

theorem tsPlusMeasure_def (α β lam : ℝ) :
    tsPlusMeasure α β lam =
      if 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam then
        Measure.map (ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam) 1)
          (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw)
      else 0 := by rfl

theorem tsPlusMeasure_of_valid {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    tsPlusMeasure α β lam =
      Measure.map (ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam) 1)
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, hβ0, hβ1, hlam⟩ h

/-- For $\alpha > 0$, $0 \le \beta < 1$, and $\lambda > 0$, `tsPlusMeasure α β lam` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_tsPlusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) : IsProbabilityMeasure (tsPlusMeasure α β lam) := by
  rw [tsPlusMeasure_of_valid hα hβ0 hβ1 hlam]
  have hsub := ProbabilityTheory.isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0 hβ1 hlam)
  exact (Measure.isProbabilityMeasure_map_iff
    (hsub.isLevyProcess.measurable_eval zero_le_one).aemeasurable).mpr inferInstance

/-- Support of `tsPlusMeasure α β lam` on $[0, \infty)$: the negative half-line $(-\infty, 0)$
has measure zero. -/
theorem tsPlusMeasure_Iio_zero {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) : tsPlusMeasure α β lam (Set.Iio 0) = 0 := by
  have hsub := ProbabilityTheory.isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0 hβ1 hlam)
  rw [tsPlusMeasure_of_valid hα hβ0 hβ1 hlam,
    Measure.map_apply (hsub.isLevyProcess.measurable_eval zero_le_one) measurableSet_Iio]
  exact measure_mono_null
    (fun ω (hω : _ < 0) ↦ False.elim (not_lt_of_ge (hsub.nonneg ω zero_le_one) hω)) measure_empty

/-- Lévy–Khintchine representation of the characteristic function of `tsPlusMeasure α β lam`. -/
theorem charFun_tsPlusMeasure_eq_levyKhintchine {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) (u : ℝ) :
    charFun (tsPlusMeasure α β lam) u =
      Complex.exp (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂tsPlusLevyMeasure α β lam) := by
  have hQ := isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0 hβ1 hlam
  have hsub := ProbabilityTheory.isSubordinator_prmSubordinator hQ
  rw [tsPlusMeasure_of_valid hα hβ0 hβ1 hlam, charFun_apply_real,
    integral_map (hsub.isLevyProcess.measurable_eval zero_le_one).aemeasurable (by fun_prop),
    show (fun ω ↦ Complex.exp ((u : ℂ) *
        (ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam) 1 ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (Complex.I * (u : ℂ) *
        (ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam) 1 ω : ℂ)) by
      ext ω; ring_nf,
    ProbabilityTheory.charFun_prmSubordinator hQ zero_le_one u]
  congr 1
  rw [ProbabilityTheory.subordinatorCharExponent_def,
    restrict_Ioi_tsPlusLevyMeasure hα hβ0 hβ1 hlam, Complex.ofReal_one, neg_one_mul,
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- At $\beta = 0$, `tsPlusMeasure α 0 lam` coincides with `ProbabilityTheory.gammaMeasure α lam`.
-/
theorem tsPlusMeasure_zero_beta {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    tsPlusMeasure α 0 lam = ProbabilityTheory.gammaMeasure α lam := by
  rw [tsPlusMeasure_of_valid hα le_rfl zero_lt_one hlam,
    prmSubordinator_law_congr (tsPlusLevyMeasure_zero_beta α lam) 1]
  simpa [ProbabilityTheory.gammaProcess_def, mul_one, inv_inv] using
    (ProbabilityTheory.hasLaw_gammaProcess hα (inv_pos.mpr hlam) one_pos).map_eq

/-- Characteristic function of `tsPlusMeasure α 0 lam` in the gamma case $\beta = 0$. -/
theorem charFun_tsPlusMeasure_zero_beta {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (u : ℝ) :
    charFun (tsPlusMeasure α 0 lam) u =
      ((lam : ℂ) / ((lam : ℂ) - Complex.I * u)) ^ (α : ℂ) := by
  rw [tsPlusMeasure_zero_beta hα hlam, TauCeti.Probability.charFun_gammaMeasure hα hlam u]
  set z : ℂ := 1 - Complex.I * (u : ℂ) / lam
  have hz_re : 0 < z.re := by simp [z, Complex.div_ofReal_re]
  have harg : z.arg ≠ Real.pi := by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))).2, Real.pi_pos]
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hinv : z⁻¹ = (lam : ℂ) / ((lam : ℂ) - Complex.I * u) := by
    rw [show z = ((lam : ℂ) - Complex.I * u) / lam by dsimp [z]; field_simp [hlam_ne], inv_div]
  rw [← hinv, Complex.cpow_def_of_ne_zero (Complex.ne_zero_of_re_pos hz_re),
    Complex.cpow_def_of_ne_zero (inv_ne_zero (Complex.ne_zero_of_re_pos hz_re)),
    Complex.log_inv z harg]
  congr 1; ring

private lemma integral_Ioi_one_sub_exp_tsPlusLevyMeasure {α β lam r : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hr : 0 ≤ r) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-r * x)) ∂tsPlusLevyMeasure α β lam =
      -α * Real.Gamma (-β) * ((lam + r) ^ β - lam ^ β) := by
  have hftc_exp (x : ℝ) : ∫ v in (0 : ℝ)..r, x * Real.exp (-v * x) = 1 - Real.exp (-r * x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ ↦ -Real.exp (-v * x))
      (fun v _ ↦ by
        have hd0 := (((hasDerivAt_id v).neg.mul_const x).exp).neg
        exact (hd0.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp)).congr_deriv (by simp; ring))
      ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _)]; simp; ring
  have hprod_int : Integrable (uncurry fun x v : ℝ ↦
      α * (x ^ (-β) * Real.exp (-((lam + v) * x))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 r))) := by
    have hx_int : IntegrableOn (fun x : ℝ ↦ α * (x ^ (-β) * Real.exp (-(lam * x)))) (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -β) (b := lam)
        (by linarith) one_pos hlam).congr_fun
        (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul α
    refine (hx_int.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 r))).mono'
      (by fun_prop : Measurable (uncurry fun x v : ℝ ↦
        α * (x ^ (-β) * Real.exp (-((lam + v) * x))))).aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ ⟨hx, hv⟩
    dsimp only [uncurry_apply_pair]
    rw [Real.norm_of_nonneg (mul_nonneg hα.le
      (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))), mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hx.le, hv.1])) (Real.rpow_nonneg hx.le _)) hα.le
  rw [tsPlusLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_tsPlusLevyDensity α β lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (ENNReal.ofReal (tsPlusLevyDensity α β lam x)).toReal • (1 - Real.exp (-r * x))) =
      ∫ x in Ioi (0 : ℝ), ∫ v in Ioc 0 r,
        α * (x ^ (-β) * Real.exp (-((lam + v) * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (tsPlusLevyDensity_nonneg α β lam x),
      tsPlusLevyDensity_of_pos hα hβ0.le hβ1 hlam hx, smul_eq_mul, ← hftc_exp x,
      intervalIntegral.integral_of_le hr, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le,
      show (α * Real.exp (-(lam * x)) * x ^ (-(1 + β))) * (x * Real.exp (-v * x)) =
        α * ((x ^ (1 : ℝ) * x ^ (-(1 + β))) * (Real.exp (-(lam * x)) * Real.exp (-v * x))) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add hx, ← Real.exp_add]
    ring_nf
  rw [hcongr, integral_integral_swap hprod_int]
  have hinner : ∀ v ∈ Ioc (0 : ℝ) r,
      (∫ x in Ioi (0 : ℝ), α * (x ^ (-β) * Real.exp (-((lam + v) * x)))) =
        α * Real.Gamma (1 - β) * (lam + v) ^ (β - 1) := fun v hv ↦ by
    have hlv : 0 < lam + v := by linarith [hv.1]
    rw [integral_const_mul, show (-β : ℝ) = (1 - β) - 1 by ring,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hlv, one_div,
      Real.inv_rpow hlv.le, ← Real.rpow_neg hlv.le, show -(1 - β) = β - 1 by ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hr]
  have hΓ : Real.Gamma (1 - β) = -β * Real.Gamma (-β) := by
    simpa [show -β + 1 = 1 - β by ring] using Real.Gamma_add_one (neg_ne_zero.mpr hβ0.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ ↦ -α * Real.Gamma (-β) * (lam + v) ^ β)
    (f' := fun v : ℝ ↦ α * Real.Gamma (1 - β) * (lam + v) ^ (β - 1))
    (fun v hv ↦ by
      rw [uIcc_of_le hr] at hv
      have hlv : 0 < lam + v := by linarith [hv.1]
      have hd0 := (((hasDerivAt_id v).const_add lam).rpow_const (p := β)
        (Or.inl hlv.ne')).const_mul (-α * Real.Gamma (-β))
      exact (hd0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp)).congr_deriv (by rw [id_eq, hΓ]; ring))
    ((ContinuousOn.intervalIntegrable_of_Icc hr) (continuousOn_const.mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun v hv ↦
        Or.inl (by linarith [hv.1]))))]
  simp; ring

private lemma complexMGF_tsPlusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) {z : ℂ} (hz : z.re ≤ 0) :
    complexMGF id (tsPlusMeasure α β lam) z =
      Complex.exp ((α : ℂ) * Complex.Gamma (-(β : ℂ)) *
        (((lam : ℂ) - z) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))) := by
  have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
    isProbabilityMeasure_tsPlusMeasure hα hβ0.le hβ1 hlam
  have hnn_ae : ∀ᵐ x ∂tsPlusMeasure α β lam, 0 ≤ id x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_le.mp hx)
      (tsPlusMeasure_Iio_zero hα hβ0.le hβ1 hlam)
  let g (w : ℂ) : ℂ := Complex.exp ((α : ℂ) * Complex.Gamma (-(β : ℂ)) *
    (((lam : ℂ) - w) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)))
  have hsub : Iio (0 : ℝ) ⊆ integrableExpSet id (tsPlusMeasure α β lam) := fun t (ht : t < 0) ↦ by
    refine Integrable.of_bound (by fun_prop) 1 (hnn_ae.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith [ht.le]
  have hg_an : AnalyticOnNhd ℂ g {w : ℂ | w.re ∈ Iio (0 : ℝ)} :=
    .cexp (analyticOnNhd_const.mul ((AnalyticOnNhd.cpow (analyticOnNhd_const.sub analyticOnNhd_id)
      analyticOnNhd_const fun w (hw : w.re < 0) ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))).sub analyticOnNhd_const))
  have hmgf : ∀ t ∈ Iio (0 : ℝ), g t = mgf id (tsPlusMeasure α β lam) t := fun t (ht : t < 0) ↦ by
    have hQ := isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0.le hβ1 hlam
    have hsubP := ProbabilityTheory.isSubordinator_prmSubordinator hQ
    rw [mgf, tsPlusMeasure_of_valid hα hβ0.le hβ1 hlam,
      integral_map (hsubP.isLevyProcess.measurable_eval zero_le_one).aemeasurable (by fun_prop)]
    simp_rw [id_eq, show ∀ x : ℝ, t * x = -(-t) * x by intro x; ring]
    rw [ProbabilityTheory.laplace_prmSubordinator hQ zero_le_one (by linarith : 0 ≤ -t),
      integral_Ioi_one_sub_exp_tsPlusLevyMeasure hα hβ0 hβ1 hlam (by linarith)]
    dsimp [g]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_cpow (by linarith),
      ← Complex.ofReal_cpow hlam.le, ← Complex.ofReal_neg, Complex.Gamma_ofReal]
    push_cast; congr 1; rw [show lam + -t = lam - t by ring]; ring
  have heq_lt := TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio 0) hsub hg_an hmgf
  let seq (n : ℕ) : ℂ := z - (((n : ℝ) + 1)⁻¹ : ℝ)
  have hseq_lt (n : ℕ) : (seq n).re ∈ Iio (0 : ℝ) := by
    simp only [seq, Complex.sub_re, Complex.ofReal_re, mem_Iio]
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hseq_lim : Tendsto seq atTop (𝓝 z) := by
    simpa [seq] using (tendsto_const_nhds (x := z)).sub
      ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
  have hg_cont : ContinuousAt g z := by
    refine ContinuousAt.cexp (continuousAt_const.mul ((ContinuousAt.cpow (by fun_prop)
      continuousAt_const ?_).sub continuousAt_const))
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  exact tendsto_nhds_unique
    (((TauCeti.continuousOn_complexMGF_of_nonneg aemeasurable_id hnn_ae).continuousWithinAt hz
      |>.tendsto).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (.of_forall fun n ↦ (hseq_lt n).le)))
    ((hg_cont.tendsto.comp hseq_lim).congr fun n ↦ (heq_lt (hseq_lt n)).symm)

/-- Closed-form characteristic function of `tsPlusMeasure α β lam` for $0 < \beta < 1$. -/
theorem charFun_tsPlusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (u : ℝ) :
    charFun (tsPlusMeasure α β lam) u =
      Complex.exp ((α : ℂ) * Complex.Gamma (-(β : ℂ)) *
        (((lam : ℂ) - Complex.I * u) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))) := by
  have h := complexMGF_tsPlusMeasure hα hβ0 hβ1 hlam (z := Complex.I * (u : ℂ)) (by simp)
  simpa [complexMGF, charFun_apply_real, mul_comm, mul_left_comm, mul_assoc] using h

/-- Canonical one-sided positive tempered stable subordinator process
`prmSubordinator (tsPlusLevyMeasure α β lam)`. -/
def tsPlusProcess (α β lam : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ :=
  ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam)

theorem tsPlusProcess_def (α β lam : ℝ) :
    tsPlusProcess α β lam =
      ProbabilityTheory.prmSubordinator (tsPlusLevyMeasure α β lam) := by rfl

/-- For $\alpha > 0$, $0 \le \beta < 1$, and $\lambda > 0$, `tsPlusProcess α β lam` is a
subordinator on its canonical Poisson random measure probability space. -/
theorem isSubordinator_tsPlusProcess {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    ProbabilityTheory.IsSubordinator
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw)
      (tsPlusProcess α β lam) :=
  ProbabilityTheory.isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0 hβ1 hlam)

/-- Stationary independent increments of `tsPlusProcess α β lam`: for $0 \le s < t$, the increment
$X^+_t - X^+_s$ has law `tsPlusMeasure (α * (t - s)) β lam`. -/
theorem hasLaw_tsPlusProcess_sub {α β lam s t : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω ↦ tsPlusProcess α β lam t ω - tsPlusProcess α β lam s ω)
      (tsPlusMeasure (α * (t - s)) β lam)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw) := by
  let r : ℝ := t - s
  have hr : 0 < r := sub_pos.mpr hst
  have hQ := isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0 hβ1 hlam
  have hsub := isSubordinator_tsPlusProcess hα hβ0 hβ1 hlam
  have hm_inc := (hsub.isLevyProcess.measurable_eval (hs.trans hst.le)).sub
    (hsub.isLevyProcess.measurable_eval hs)
  have hm_r := hsub.isLevyProcess.measurable_eval hr.le
  refine ⟨hm_inc.aemeasurable, (hsub.isLevyProcess.map_sub_eq hs hst.le).trans ?_⟩
  have : IsProbabilityMeasure (Measure.map (tsPlusProcess α β lam r)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw)) :=
    (Measure.isProbabilityMeasure_map_iff hm_r.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (tsPlusMeasure (α * r) β lam) :=
    isProbabilityMeasure_tsPlusMeasure (mul_pos hα hr) hβ0 hβ1 hlam
  refine Measure.ext_of_charFun <| funext fun u ↦ ?_
  rw [charFun_apply_real, integral_map hm_r.aemeasurable (by fun_prop),
    show (fun ω ↦ Complex.exp ((u : ℂ) * (tsPlusProcess α β lam r ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (tsPlusProcess α β lam r ω : ℂ)) by ext; ring_nf,
    tsPlusProcess_def, ProbabilityTheory.charFun_prmSubordinator hQ hr.le u,
    charFun_tsPlusMeasure_eq_levyKhintchine (mul_pos hα hr) hβ0 hβ1 hlam u]
  congr 1
  have hscale : tsPlusLevyMeasure (α * r) β lam = ENNReal.ofReal r • tsPlusLevyMeasure α β lam := by
    rw [tsPlusLevyMeasure_def, tsPlusLevyMeasure_def,
      ← withDensity_smul _ (measurable_tsPlusLevyDensity α β lam).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
    congr 1
    by_cases hx : 0 < x
    · rw [tsPlusLevyDensity_of_pos (mul_pos hα hr) hβ0 hβ1 hlam hx,
        tsPlusLevyDensity_of_pos hα hβ0 hβ1 hlam hx]; ring
    · simp [tsPlusLevyDensity_of_nonpos (not_lt.mp hx)]
  rw [ProbabilityTheory.subordinatorCharExponent_def,
    restrict_Ioi_tsPlusLevyMeasure hα hβ0 hβ1 hlam, hscale,
    integral_smul_measure, ENNReal.toReal_ofReal hr.le, Complex.real_smul, ← integral_const_mul,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Closed-form characteristic function of `tsPlusProcess α β lam t` for $0 < \beta < 1$ and
$t > 0$. -/
theorem charFun_tsPlusProcess {α β lam t : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (ht : 0 < t) (u : ℝ) :
    charFun (Measure.map (tsPlusProcess α β lam t)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (tsPlusLevyMeasure α β lam)).poissonLaw)) u =
      Complex.exp ((t : ℂ) * (α : ℂ) * Complex.Gamma (-(β : ℂ)) *
        (((lam : ℂ) - Complex.I * u) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))) := by
  have hlaw := hasLaw_tsPlusProcess_sub hα hβ0.le hβ1 hlam le_rfl ht
  have h0 : ∀ ω, tsPlusProcess α β lam 0 ω = 0 :=
    (isSubordinator_tsPlusProcess hα hβ0.le hβ1 hlam).isLevyProcess.zero_apply
  simp only [h0, sub_zero] at hlaw
  rw [hlaw.map_eq, charFun_tsPlusMeasure (mul_pos hα ht) hβ0 hβ1 hlam u]; push_cast; ring_nf

/-! ### Part 2: Cosine power-exponential integral bound -/

/-- Explicit upper-bound function $g(u; \beta, \lambda)$ for the tempered power-law cosine
integral: $0$ for $\lvert u\rvert \le 1$ and
$-\frac{11}{24(2-\beta)} e^{-\lambda} \lvert u\rvert^\beta$ for $\lvert u\rvert > 1$. -/
def tsCosineBound (β lam u : ℝ) : ℝ :=
  if |u| ≤ 1 then 0 else -(11 / (24 * (2 - β))) * Real.exp (-lam) * |u| ^ β

theorem tsCosineBound_def (β lam u : ℝ) :
    tsCosineBound β lam u =
      if |u| ≤ 1 then 0 else -(11 / (24 * (2 - β))) * Real.exp (-lam) * |u| ^ β := by rfl

@[simp, grind =] theorem tsCosineBound_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) (β lam : ℝ) :
    tsCosineBound β lam u = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

theorem tsCosineBound_of_one_lt_abs {u : ℝ} (hu : 1 < |u|) (β lam : ℝ) :
    tsCosineBound β lam u = -(11 / (24 * (2 - β))) * Real.exp (-lam) * |u| ^ β :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)

/-- Measurability of `tsCosineBound β lam`. -/
@[fun_prop] theorem measurable_tsCosineBound (β lam : ℝ) : Measurable (tsCosineBound β lam) := by
  rw [show tsCosineBound β lam = fun u : ℝ ↦
      if |u| ≤ 1 then (0 : ℝ) else -(11 / (24 * (2 - β))) * Real.exp (-lam) * |u| ^ β by
    ext u; exact tsCosineBound_def β lam u]
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const (by fun_prop)

/-- Nonpositivity of `tsCosineBound β lam u` whenever $\beta < 2$. -/
theorem tsCosineBound_nonpos {β : ℝ} (hβ2 : β < 2) (lam u : ℝ) :
    tsCosineBound β lam u ≤ 0 := by
  rw [tsCosineBound_def]; split_ifs with h
  · exact le_rfl
  · have hpos : 0 ≤ (11 / (24 * (2 - β))) * Real.exp (-lam) * |u| ^ β :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.exp_nonneg _))
        (Real.rpow_nonneg (abs_nonneg u) _)
    linarith

/-- Integrability of $(\cos(u x) - 1) x^{-1-\beta} e^{-\lambda x}$ on $(0, \infty)$ for
$0 < \beta < 1$ and $\lambda > 0$. -/
theorem integrableOn_cos_sub_one_mul_rpow_exp {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)))
      (Set.Ioi 0) := by
  have hQ := isSubordinatorLevyMeasure_tsPlusLevyMeasure one_pos hβ0.le hβ1 hlam
  have hint := (hQ.integrableOn_one_sub_cos u).neg
  rw [IntegrableOn, tsPlusLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff (measurable_tsPlusLevyDensity 1 β lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine IntegrableOn.congr_fun hint (fun x hx ↦ ?_) measurableSet_Ioi
  rw [Pi.neg_apply, ENNReal.toReal_ofReal (tsPlusLevyDensity_nonneg 1 β lam x),
    tsPlusLevyDensity_of_pos one_pos hβ0.le hβ1 hlam hx, one_mul, div_eq_mul_inv,
    ← Real.rpow_neg hx.le, show -(1 + β) = -1 - β by ring]
  ring

private lemma integrableOn_rpow_one_sub_mul_exp_Ioc {β lam r : ℝ} (hβ1 : β < 1) (hlam : 0 < lam)
    (hr : 0 ≤ r) :
    IntegrableOn (fun x : ℝ ↦ x ^ (1 - β) * Real.exp (-(lam * x))) (Ioc 0 r) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (1 - β)) (Ioc 0 r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))

/-- Intermediate Taylor truncation bound (`\label{eq:bound-cos-integral}`,
`sections/10_appendix.tex`, lines 50–56) on $(0, 1/\lvert u\rvert]$:
$\int_0^\infty (\cos(u x) - 1) x^{-1-\beta} e^{-\lambda x}\,dx \le
-\frac{11}{24} u^2 \int_0^{1/\lvert u\rvert} x^{1-\beta} e^{-\lambda x}\,dx$
for $0 < \beta < 1$, $\lambda > 0$, and $u \in \mathbb{R}$. -/
theorem integral_cos_sub_one_mul_rpow_exp_le_Ioc {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (u : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)) ≤
      -(11 / 24 : ℝ) * u ^ 2 *
        ∫ x in Set.Ioc (0 : ℝ) (1 / |u|), x ^ (1 - β) * Real.exp (-(lam * x)) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < |u| := abs_pos.mpr hu0
    have hinv_pos : 0 < 1 / |u| := by positivity
    have hint := integrableOn_cos_sub_one_mul_rpow_exp hβ0 hβ1 hlam u
    have hnonpos : ∀ x ∈ Ioi (0 : ℝ),
        (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)) ≤ 0 := fun x hx ↦
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.cos_le_one _)) (Real.rpow_nonneg hx.le _)) (Real.exp_nonneg _)
    have htrunc : ∫ x in Ioi (0 : ℝ),
          (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)) ≤
        ∫ x in Ioc (0 : ℝ) (1 / |u|),
          (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)) := by
      have hm := setIntegral_mono_set hint.neg
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ neg_nonneg.mpr
          (hnonpos x hx)))
        (Filter.Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (1 / |u|) ⊆ Ioi 0))
      simp only [Pi.neg_apply, integral_neg] at hm; linarith
    rw [← integral_const_mul]
    refine htrunc.trans (setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      ((integrableOn_rpow_one_sub_mul_exp_Ioc hβ1 hlam hinv_pos.le).const_mul _)
      measurableSet_Ioc fun x hx ↦ ?_)
    have hux : |u * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx.1]
      exact (mul_le_mul_of_nonneg_left hx.2 hu_pos.le).trans_eq (mul_one_div_cancel hu_pos.ne')
    have hcos := cos_sub_one_le_eleven_div_twenty_four hux
    have hxpow : x ^ 2 * x ^ (-1 - β) = x ^ (1 - β) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]; congr 1; push_cast; ring
    calc (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x))
        ≤ (-(11 / 24 : ℝ) * (u * x) ^ 2) * x ^ (-1 - β) * Real.exp (-(lam * x)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg hx.1.le _)) (Real.exp_nonneg _)
      _ = (-(11 / 24 : ℝ) * u ^ 2) * (x ^ (1 - β) * Real.exp (-(lam * x))) := by
          rw [mul_pow, ← hxpow]; ring

/-- **Lemma A.1** (`\label{lem:bound-integral}`, `sections/10_appendix.tex`, lines 4–28):
$\int_0^\infty (\cos(u x) - 1) x^{-1-\beta} e^{-\lambda x}\,dx \le
\mathrm{tsCosineBound}(\beta, \lambda, u)$ for $0 < \beta < 1$, $\lambda > 0$, and
$u \in \mathbb{R}$. -/
theorem integral_cos_sub_one_mul_rpow_exp_le {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (u : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)) ≤
      tsCosineBound β lam u := by
  refine (integral_cos_sub_one_mul_rpow_exp_le_Ioc hβ0 hβ1 hlam u).trans ?_
  by_cases hu : |u| ≤ 1
  · rw [tsCosineBound_of_abs_le_one hu]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u])
      (setIntegral_nonneg measurableSet_Ioc fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_nonneg _))
  · replace hu := not_le.mp hu
    have hu_pos : 0 < |u| := zero_lt_one.trans hu
    have hinv_pos : 0 < 1 / |u| := by positivity
    have hinv_lt : 1 / |u| < 1 := (div_lt_one hu_pos).mpr hu
    rw [tsCosineBound_of_one_lt_abs hu]
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (1 - β)) (Ioc 0 (1 / |u|)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hint_ge : Real.exp (-lam) * ∫ x in Ioc (0 : ℝ) (1 / |u|), x ^ (1 - β) ≤
        ∫ x in Ioc (0 : ℝ) (1 / |u|), x ^ (1 - β) * Real.exp (-(lam * x)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hdom.const_mul _)
        (integrableOn_rpow_one_sub_mul_exp_Ioc hβ1 hlam hinv_pos.le) measurableSet_Ioc fun x hx ↦ ?_
      rw [mul_comm (Real.exp (-lam))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2, hinv_lt]))
        (Real.rpow_nonneg hx.1.le _)
    have hpow : |u| ^ 2 * (1 / |u|) ^ (2 - β) = |u| ^ β := by
      rw [← Real.rpow_two, one_div, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le,
        ← Real.rpow_add hu_pos]
      ring_nf
    have h2b : (2 - β : ℝ) ≠ 0 := by linarith
    calc -(11 / 24 : ℝ) * u ^ 2 *
          ∫ x in Ioc (0 : ℝ) (1 / |u|), x ^ (1 - β) * Real.exp (-(lam * x))
        ≤ -(11 / 24 : ℝ) * u ^ 2 *
          (Real.exp (-lam) * ∫ x in Ioc (0 : ℝ) (1 / |u|), x ^ (1 - β)) :=
          mul_le_mul_of_nonpos_left hint_ge (by nlinarith [sq_nonneg u])
      _ = -(11 / (24 * (2 - β))) * Real.exp (-lam) * |u| ^ β := by
          rw [Real.setIntegral_Ioc_zero_rpow (by linarith) hinv_pos.le,
            show 1 - β + 1 = 2 - β by ring, ← sq_abs u, ← hpow]
          field_simp [h2b]

/-- Pointwise stretched-exponential upper bound on the modulus of `charFun (tsPlusMeasure α β lam)`
for $\alpha, \lambda > 0$ and $0 < \beta < 1$. -/
theorem norm_charFun_tsPlusMeasure_le {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (u : ℝ) :
    ‖charFun (tsPlusMeasure α β lam) u‖ ≤ Real.exp (α * tsCosineBound β lam u) := by
  have hQ := isSubordinatorLevyMeasure_tsPlusLevyMeasure hα hβ0.le hβ1 hlam
  have hrest := restrict_Ioi_tsPlusLevyMeasure hα hβ0.le hβ1 hlam
  rw [charFun_tsPlusMeasure_eq_levyKhintchine hα hβ0.le hβ1 hlam u, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂tsPlusLevyMeasure α β lam).re =
      α * ∫ x in Ioi (0 : ℝ), (Real.cos (u * x) - 1) * x ^ (-1 - β) * Real.exp (-(lam * x)) := by
    have hint : Integrable (fun x : ℝ ↦ -(1 - Complex.exp (Complex.I * u * x)))
        (tsPlusLevyMeasure α β lam) := by
      have h0 := (hQ.integrableOn_one_sub_exp u).neg
      rwa [IntegrableOn, hrest] at h0
    rw [show (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂tsPlusLevyMeasure α β lam) =
        ∫ x, -(1 - Complex.exp (Complex.I * u * x)) ∂tsPlusLevyMeasure α β lam from
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, ← hrest,
      tsPlusLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_tsPlusLevyDensity α β lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (tsPlusLevyDensity_nonneg α β lam x),
      tsPlusLevyDensity_of_pos hα hβ0.le hβ1 hlam hx, smul_eq_mul, div_eq_mul_inv,
      ← Real.rpow_neg hx.le, show -(1 + β) = -1 - β by ring]
    change _ * (-(1 - Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)))).re = _
    rw [Complex.neg_re, Complex.sub_re, Complex.one_re,
      show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    ring
  rw [hre]
  exact mul_le_mul_of_nonneg_left (integral_cos_sub_one_mul_rpow_exp_le hβ0 hβ1 hlam u) hα.le

/-- Integrability of the stretched-exponential envelope $u \mapsto \exp(\alpha\,g(u; \beta,
\lambda))$ on $\mathbb{R}$ for $\alpha > 0$, $0 < \beta < 2$, and $\lambda \in \mathbb{R}$. -/
theorem integrable_exp_mul_tsCosineBound {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ2 : β < 2) (lam : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (α * tsCosineBound β lam u)) := by
  let c : ℝ := α * (11 / (24 * (2 - β))) * Real.exp (-lam)
  have hc : 0 < c := mul_pos (mul_pos hα (div_pos (by norm_num) (by linarith))) (Real.exp_pos _)
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (α * tsCosineBound β lam u)) (Icc (-2) 2) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hα.le (tsCosineBound_nonpos hβ2 lam u)
  have htail : Integrable (fun u : ℝ ↦ Real.exp (-c * |u| ^ β)) := by
    have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hβ0 (q := 0)).mpr
      (by norm_num)
    simp only [Real.rpow_zero, one_mul] at h0
    have hsc : 0 < c ^ β⁻¹ := Real.rpow_pos_of_pos hc _
    refine (h0.comp_mul_left' hsc.ne').congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_pos hsc, Real.mul_rpow hsc.le (abs_nonneg u), ← Real.rpow_mul hc.le,
      inv_mul_cancel₀ hβ0.ne', Real.rpow_one, neg_mul]
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (α * tsCosineBound β lam u)) (Icc (-2) 2)ᶜ := by
    refine htail.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with u hu
    have hgt : 1 < |u| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), tsCosineBound_of_one_lt_abs hgt]
    exact Real.exp_le_exp.mpr (by dsimp [c]; linarith)
  rw [← integrableOn_univ, ← union_compl_self (Icc (-2) 2)]
  exact h1.union h2

/-- Integrability of `charFun (tsPlusMeasure α β lam)` on $\mathbb{R}$ for $0 < \beta < 1$. -/
theorem integrable_charFun_tsPlusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) : Integrable (charFun (tsPlusMeasure α β lam)) := by
  have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
    isProbabilityMeasure_tsPlusMeasure hα hβ0.le hβ1 hlam
  exact (integrable_exp_mul_tsCosineBound hα hβ0 (by linarith) lam).mono'
    MeasureTheory.continuous_charFun.aestronglyMeasurable
    (ae_of_all _ (norm_charFun_tsPlusMeasure_le hα hβ0 hβ1 hlam))

/-! ### Part 3: One-sided positive tempered stable densities and Laplace transform -/

/-- Probability density function $f_{\mathrm{TS}_+}(x; \alpha, \beta, \lambda)$ of
`tsPlusMeasure α β lam`, given by `ProbabilityTheory.gammaPDFReal α lam` at $\beta = 0$ and by
the inverse-Fourier density `(tsPlusMeasure α β lam).charFunDensity` for $\beta \ne 0$. -/
def tsPlusDensity (α β lam x : ℝ) : ℝ :=
  if β = 0 then ProbabilityTheory.gammaPDFReal α lam x
  else (tsPlusMeasure α β lam).charFunDensity x

theorem tsPlusDensity_def (α β lam x : ℝ) :
    tsPlusDensity α β lam x =
      if β = 0 then ProbabilityTheory.gammaPDFReal α lam x
      else (tsPlusMeasure α β lam).charFunDensity x := by rfl

@[simp, grind =] theorem tsPlusDensity_zero_beta (α lam x : ℝ) :
    tsPlusDensity α 0 lam x = ProbabilityTheory.gammaPDFReal α lam x := by
  simp [tsPlusDensity_def]

theorem tsPlusDensity_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (α lam x : ℝ) :
    tsPlusDensity α β lam x = (tsPlusMeasure α β lam).charFunDensity x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hβ

@[fun_prop] theorem measurable_tsPlusDensity (α β lam : ℝ) :
    Measurable (tsPlusDensity α β lam) := by
  by_cases hβ : β = 0
  · subst hβ
    rw [show tsPlusDensity α 0 lam = ProbabilityTheory.gammaPDFReal α lam by
      ext x; simp [tsPlusDensity_def]]
    exact ProbabilityTheory.measurable_gammaPDFReal α lam
  · rw [show tsPlusDensity α β lam = (tsPlusMeasure α β lam).charFunDensity by
      ext x; exact tsPlusDensity_of_ne_zero hβ α lam x]
    by_cases hp : 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam
    · have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
        isProbabilityMeasure_tsPlusMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      exact Measure.continuous_charFunDensity.measurable
    · have h0 : tsPlusMeasure α β lam = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp
      rw [h0, show (0 : Measure ℝ).charFunDensity = fun _ ↦ 0 by
        ext x; simp [Measure.charFunDensity_def]]
      exact measurable_const

/-- `tsPlusMeasure α β lam` has Lebesgue density `tsPlusDensity α β lam` for all $\alpha > 0$,
$0 \le \beta < 1$, and $\lambda > 0$. -/
theorem tsPlusMeasure_eq_withDensity {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    tsPlusMeasure α β lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (tsPlusDensity α β lam x) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · simpa [tsPlusDensity_zero_beta] using (tsPlusMeasure_zero_beta hα hlam).trans
      (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal α lam)
  · have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
      isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
    simp_rw [tsPlusDensity_of_ne_zero hβpos.ne']
    exact Measure.eq_withDensity_charFunDensity
      (integrable_charFun_tsPlusMeasure hα hβpos hβ1 hlam)

/-- Global continuity of `tsPlusDensity α β lam` on $\mathbb{R}$ for $0 < \beta < 1$. -/
theorem continuous_tsPlusDensity {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) : Continuous (tsPlusDensity α β lam) := by
  have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
    isProbabilityMeasure_tsPlusMeasure hα hβ0.le hβ1 hlam
  rw [show tsPlusDensity α β lam = (tsPlusMeasure α β lam).charFunDensity by
    ext x; exact tsPlusDensity_of_ne_zero hβ0.ne' α lam x]
  exact Measure.continuous_charFunDensity

/-- Pointwise nonnegativity of `tsPlusDensity α β lam`. -/
theorem tsPlusDensity_nonneg {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) (x : ℝ) : 0 ≤ tsPlusDensity α β lam x := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · rw [tsPlusDensity_zero_beta]; exact ProbabilityTheory.gammaPDFReal_nonneg hα hlam x
  · have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
      isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
    rw [tsPlusDensity_of_ne_zero hβpos.ne']; exact Measure.charFunDensity_nonneg x

/-- Integrability of `tsPlusDensity α β lam` on $\mathbb{R}$. -/
theorem integrable_tsPlusDensity {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) : Integrable (tsPlusDensity α β lam) := by
  have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
    isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (tsPlusMeasure_eq_withDensity hα hβ0 hβ1 hlam)
    (measurable_tsPlusDensity α β lam).aemeasurable
    (.of_forall (tsPlusDensity_nonneg hα hβ0 hβ1 hlam))

/-- Vanishing of `tsPlusDensity α β lam` on $(-\infty, 0]$ for $0 < \beta < 1$. -/
theorem tsPlusDensity_eq_zero_of_nonpos {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hx : x ≤ 0) : tsPlusDensity α β lam x = 0 :=
  ProbabilityTheory.continuous_eq_zero_on_Iic_of_withDensity_Iio_eq_zero
    (continuous_tsPlusDensity hα hβ0 hβ1 hlam) (tsPlusDensity_nonneg hα hβ0.le hβ1 hlam)
    (tsPlusMeasure_eq_withDensity hα hβ0.le hβ1 hlam ▸
      tsPlusMeasure_Iio_zero hα hβ0.le hβ1 hlam) x hx

/-- Vanishing of `tsPlusDensity α β lam` on $(-\infty, 0)$ for all $0 \le \beta < 1$. -/
theorem tsPlusDensity_eq_zero_of_neg {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hx : x < 0) : tsPlusDensity α β lam x = 0 := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · simp [tsPlusDensity_zero_beta, ProbabilityTheory.gammaPDFReal, not_le.mpr hx]
  · exact tsPlusDensity_eq_zero_of_nonpos hα hβpos hβ1 hlam hx.le

/-- Esscher exponential-tilting identity for `tsPlusDensity` when $0 < \beta < 1$ and
$-\lambda < q$: $e^{-q x} f_{\mathrm{TS}_+}(x; \alpha, \beta, \lambda) =
\exp(\alpha \Gamma(-\beta)((\lambda+q)^\beta - \lambda^\beta))\,
f_{\mathrm{TS}_+}(x; \alpha, \beta, \lambda + q)$. -/
theorem exp_neg_mul_tsPlusDensity_eq {α β lam q : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hq : -lam < q) (x : ℝ) :
    Real.exp (-(q * x)) * tsPlusDensity α β lam x =
      Real.exp (α * Real.Gamma (-β) * ((lam + q) ^ β - lam ^ β)) *
        tsPlusDensity α β (lam + q) x := by
  have hlamq : 0 < lam + q := by linarith
  have htilt {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (y : ℝ) :
      Real.exp (-(p * y)) * tsPlusDensity α β r y =
        Real.exp (α * Real.Gamma (-β) * ((r + p) ^ β - r ^ β)) *
          tsPlusDensity α β (r + p) y := by
    have hrp : 0 < r + p := by linarith
    let c : ℝ := Real.exp (-(α * Real.Gamma (-β) * ((r + p) ^ β - r ^ β)))
    let f (z : ℝ) : ℝ := c * (Real.exp (-(p * z)) * tsPlusDensity α β r z)
    have hf_cont : Continuous f :=
      continuous_const.mul ((by fun_prop : Continuous fun z ↦ Real.exp (-(p * z))).mul
        (continuous_tsPlusDensity hα hβ0 hβ1 hr))
    have hf_nn : ∀ z, 0 ≤ f z := fun z ↦
      mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) (tsPlusDensity_nonneg hα hβ0.le hβ1 hr z))
    have hf_int : Integrable f := by
      refine ((integrable_tsPlusDensity hα hβ0.le hβ1 hr).const_mul c).mono'
        hf_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hf_nn z)]
      by_cases hz : 0 < z
      · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (tsPlusDensity_nonneg hα hβ0.le hβ1 hr z) (Real.exp_le_one_iff.mpr (by nlinarith)))
          (Real.exp_nonneg _)
      · simp [f, tsPlusDensity_eq_zero_of_nonpos hα hβ0 hβ1 hr (not_lt.mp hz)]
    let ν : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (f z)
    have : IsFiniteMeasure ν :=
      isFiniteMeasure_withDensity_ofReal hf_int.hasFiniteIntegral
    have : IsProbabilityMeasure (tsPlusMeasure α β (r + p)) :=
      isProbabilityMeasure_tsPlusMeasure hα hβ0.le hβ1 hrp
    have hν_eq : ν = tsPlusMeasure α β (r + p) := by
      refine Measure.ext_of_charFun <| funext fun u ↦ ?_
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
          hf_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        show (∫ z : ℝ, (ENNReal.ofReal (f z)).toReal • Complex.exp ((u : ℂ) * z * Complex.I)) =
          (c : ℂ) * complexMGF id (tsPlusMeasure α β r) (-(p : ℂ) + Complex.I * u) by
          rw [complexMGF, tsPlusMeasure_eq_withDensity hα hβ0.le hβ1 hr,
            integral_withDensity_eq_integral_toReal_smul
              (measurable_tsPlusDensity α β r).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [id_eq]
          rw [ENNReal.toReal_ofReal (hf_nn z),
            ENNReal.toReal_ofReal (tsPlusDensity_nonneg hα hβ0.le hβ1 hr z),
            Complex.real_smul, Complex.real_smul,
            show (f z : ℂ) = (c : ℂ) * (Complex.exp (-((p : ℂ) * z)) *
                (tsPlusDensity α β r z : ℂ)) by
              dsimp only [f]; push_cast; rfl]
          have hexp : Complex.exp (-((p : ℂ) * z)) * Complex.exp ((u : ℂ) * z * Complex.I) =
              Complex.exp ((-(p : ℂ) + Complex.I * u) * z) := by
            rw [← Complex.exp_add]; congr 1; ring
          linear_combination (c : ℂ) * (tsPlusDensity α β r z : ℂ) * hexp,
        complexMGF_tsPlusMeasure hα hβ0 hβ1 hr (by simpa using hp),
        charFun_tsPlusMeasure hα hβ0 hβ1 hrp u]
      dsimp [c]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.ofReal_neg, Complex.Gamma_ofReal,
        show (r : ℂ) - (-(p : ℂ) + Complex.I * u) = ((r + p : ℝ) : ℂ) - Complex.I * u by
          push_cast; ring,
        ← Complex.ofReal_cpow hrp.le, ← Complex.ofReal_cpow hr.le]
      congr 1; push_cast; ring
    have hpt : f y = tsPlusDensity α β (r + p) y :=
      congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hf_cont
        (continuous_tsPlusDensity hα hβ0 hβ1 hrp) hf_nn (tsPlusDensity_nonneg hα hβ0.le hβ1 hrp)
        (hν_eq.trans (tsPlusMeasure_eq_withDensity hα hβ0.le hβ1 hrp))) y
    dsimp only [f] at hpt
    have hcexp : Real.exp (α * Real.Gamma (-β) * ((r + p) ^ β - r ^ β)) * c = 1 := by
      dsimp [c]; rw [← Real.exp_add]; simp
    linear_combination Real.exp (α * Real.Gamma (-β) * ((r + p) ^ β - r ^ β)) * hpt -
      (Real.exp (-(p * y)) * tsPlusDensity α β r y) * hcexp
  rcases le_or_gt 0 q with hq0 | hq0
  · exact htilt hlam hq0 x
  · have hrev := htilt hlamq (show 0 ≤ -q by linarith) x
    simp only [add_neg_cancel_right] at hrev
    have hexp_inv : Real.exp (-(q * x)) * Real.exp (-(-q * x)) = 1 := by
      rw [← Real.exp_add]; simp
    have hconst : Real.exp (α * Real.Gamma (-β) * ((lam + q) ^ β - lam ^ β)) *
        Real.exp (α * Real.Gamma (-β) * (lam ^ β - (lam + q) ^ β)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination -Real.exp (-(q * x)) *
      Real.exp (α * Real.Gamma (-β) * ((lam + q) ^ β - lam ^ β)) * hrev +
      tsPlusDensity α β (lam + q) x *
        Real.exp (α * Real.Gamma (-β) * ((lam + q) ^ β - lam ^ β)) * hexp_inv -
      Real.exp (-(q * x)) * tsPlusDensity α β lam x * hconst

/-- Laplace transform $\int_0^\infty e^{-q x} f_{\mathrm{TS}_+}(x; \alpha, \beta, \lambda)\,dx =
\exp(\alpha \Gamma(-\beta)((\lambda + q)^\beta - \lambda^\beta))$ for $0 < \beta < 1$ and
$-\lambda < q$. -/
theorem integral_Ioi_exp_neg_mul_tsPlusDensity {α β lam q : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hq : -lam < q) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(q * x)) * tsPlusDensity α β lam x =
      Real.exp (α * Real.Gamma (-β) * ((lam + q) ^ β - lam ^ β)) := by
  have hlamq : 0 < lam + q := by linarith
  have : IsProbabilityMeasure (tsPlusMeasure α β (lam + q)) :=
    isProbabilityMeasure_tsPlusMeasure hα hβ0.le hβ1 hlamq
  have hint_one : ∫ x in Set.Ioi (0 : ℝ), tsPlusDensity α β (lam + q) x = 1 := by
    have hfull : ∫ x, tsPlusDensity α β (lam + q) x = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae
          (.of_forall (tsPlusDensity_nonneg hα hβ0.le hβ1 hlamq))
          (measurable_tsPlusDensity α β (lam + q)).aestronglyMeasurable,
        ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
        ← tsPlusMeasure_eq_withDensity hα hβ0.le hβ1 hlamq, measure_univ, ENNReal.toReal_one]
    rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) fun x hx ↦
      tsPlusDensity_eq_zero_of_nonpos hα hβ0 hβ1 hlamq (not_lt.mp hx)] at hfull
  simp_rw [exp_neg_mul_tsPlusDensity_eq hα hβ0 hβ1 hlam hq, integral_const_mul, hint_one, mul_one]

/-! ### Part 4: One-sided negative tempered stable distributions -/

/-- Lévy density $\alpha e^{-\lambda \lvert x\rvert} / \lvert x\rvert^{1+\beta}\,
\mathbf{1}_{(-\infty,0)}(x)$ of the one-sided negative tempered stable distribution
(`\label{eq:levy-measure-ts-}`, `sections/2_ts_distributions.tex`, lines 80–84). -/
def tsMinusLevyDensity (α β lam x : ℝ) : ℝ := tsPlusLevyDensity α β lam (-x)

theorem tsMinusLevyDensity_def (α β lam x : ℝ) :
    tsMinusLevyDensity α β lam x = tsPlusLevyDensity α β lam (-x) := by rfl

@[simp, grind =] theorem tsMinusLevyDensity_of_neg {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hx : x < 0) :
    tsMinusLevyDensity α β lam x = α * Real.exp (-(lam * |x|)) / |x| ^ (1 + β) := by
  rw [tsMinusLevyDensity_def, tsPlusLevyDensity_of_pos hα hβ0 hβ1 hlam (neg_pos.mpr hx),
    abs_of_neg hx]

@[simp, grind =] theorem tsMinusLevyDensity_of_nonneg {α β lam x : ℝ} (hx : 0 ≤ x) :
    tsMinusLevyDensity α β lam x = 0 :=
  tsPlusLevyDensity_of_nonpos (neg_nonpos.mpr hx)

theorem tsMinusLevyDensity_nonneg (α β lam x : ℝ) : 0 ≤ tsMinusLevyDensity α β lam x :=
  tsPlusLevyDensity_nonneg α β lam (-x)

@[fun_prop] theorem measurable_tsMinusLevyDensity (α β lam : ℝ) :
    Measurable (tsMinusLevyDensity α β lam) :=
  (measurable_tsPlusLevyDensity α β lam).comp measurable_neg

/-- Lévy measure of the one-sided negative tempered stable distribution on $\mathbb{R}$
(`\label{eq:levy-measure-ts-}`, `sections/2_ts_distributions.tex`, lines 80–84). -/
def tsMinusLevyMeasure (α β lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (tsMinusLevyDensity α β lam x)

theorem tsMinusLevyMeasure_def (α β lam : ℝ) :
    tsMinusLevyMeasure α β lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (tsMinusLevyDensity α β lam x) := by rfl

/-- `tsMinusLevyMeasure` is the pushforward of `tsPlusLevyMeasure` under negation. -/
theorem tsMinusLevyMeasure_eq_map_neg (α β lam : ℝ) :
    tsMinusLevyMeasure α β lam = (tsPlusLevyMeasure α β lam).map Neg.neg :=
  (withDensity_map_neg (measurable_tsPlusLevyDensity α β lam).ennreal_ofReal).symm

/-- One-sided negative tempered stable probability distribution $\mathrm{TS}_-(\alpha, \beta,
\lambda)$ on $\mathbb{R}$, defined as the pushforward of `tsPlusMeasure α β lam` under negation. -/
def tsMinusMeasure (α β lam : ℝ) : Measure ℝ := (tsPlusMeasure α β lam).map Neg.neg

theorem tsMinusMeasure_def (α β lam : ℝ) :
    tsMinusMeasure α β lam = (tsPlusMeasure α β lam).map Neg.neg := by rfl

/-- For $\alpha > 0$, $0 \le \beta < 1$, and $\lambda > 0$, `tsMinusMeasure α β lam` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_tsMinusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) : IsProbabilityMeasure (tsMinusMeasure α β lam) := by
  have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
    isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

/-- Support of `tsMinusMeasure α β lam` on $(-\infty, 0]$: the positive half-line $(0, \infty)$
has measure zero. -/
theorem tsMinusMeasure_Ioi_zero {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) : tsMinusMeasure α β lam (Set.Ioi 0) = 0 := by
  rw [tsMinusMeasure_def, Measure.map_apply measurable_neg measurableSet_Ioi,
    show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp]
  exact tsPlusMeasure_Iio_zero hα hβ0 hβ1 hlam

/-- Lévy–Khintchine representation of the characteristic function of `tsMinusMeasure α β lam`,
**Eq. `\eqref{eq:chf-levy-measure-ts-}`** (`\label{eq:chf-levy-measure-ts-}`,
`sections/2_ts_distributions.tex`, lines 72–78). -/
theorem charFun_tsMinusMeasure_eq_levyKhintchine {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) (u : ℝ) :
    charFun (tsMinusMeasure α β lam) u =
      Complex.exp (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂tsMinusLevyMeasure α β lam) := by
  rw [tsMinusMeasure_def, charFun_map_neg,
    charFun_tsPlusMeasure_eq_levyKhintchine hα hβ0 hβ1 hlam (-u), tsMinusLevyMeasure_eq_map_neg,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring_nf)

/-- Closed-form characteristic function of `tsMinusMeasure α β lam` for $0 < \beta < 1$
(`\label{char_TS-}`, `sections/2_ts_distributions.tex`, lines 87–93). -/
theorem charFun_tsMinusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (u : ℝ) :
    charFun (tsMinusMeasure α β lam) u =
      Complex.exp ((α : ℂ) * Complex.Gamma (-(β : ℂ)) *
        (((lam : ℂ) + Complex.I * u) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))) := by
  rw [tsMinusMeasure_def, charFun_map_neg, charFun_tsPlusMeasure hα hβ0 hβ1 hlam (-u)]
  congr 3; push_cast; ring

/-- Characteristic function of `tsMinusMeasure α 0 lam` in the reflected gamma case $\beta = 0$. -/
theorem charFun_tsMinusMeasure_zero_beta {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (u : ℝ) :
    charFun (tsMinusMeasure α 0 lam) u =
      ((lam : ℂ) / ((lam : ℂ) + Complex.I * u)) ^ (α : ℂ) := by
  rw [tsMinusMeasure_def, charFun_map_neg, charFun_tsPlusMeasure_zero_beta hα hlam (-u)]
  congr 2; push_cast; ring

/-- Probability density function $f_{\mathrm{TS}_-}(x; \alpha, \beta, \lambda) =
f_{\mathrm{TS}_+}(-x; \alpha, \beta, \lambda)$ of `tsMinusMeasure α β lam`. -/
def tsMinusDensity (α β lam x : ℝ) : ℝ := tsPlusDensity α β lam (-x)

theorem tsMinusDensity_def (α β lam : ℝ) :
    tsMinusDensity α β lam = fun x ↦ tsPlusDensity α β lam (-x) := by rfl

/-- Reflection identity $f_{\mathrm{TS}_-}(x; \alpha, \beta, \lambda) =
f_{\mathrm{TS}_+}(-x; \alpha, \beta, \lambda)$. -/
@[simp, grind =] theorem tsMinusDensity_eq_tsPlusDensity_neg (α β lam x : ℝ) :
    tsMinusDensity α β lam x = tsPlusDensity α β lam (-x) := by rfl

/-- Vanishing of `tsMinusDensity α β lam` on $(0, \infty)$ for all $0 \le \beta < 1$. -/
theorem tsMinusDensity_eq_zero_of_pos {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hx : 0 < x) : tsMinusDensity α β lam x = 0 := by
  rw [tsMinusDensity_eq_tsPlusDensity_neg]
  exact tsPlusDensity_eq_zero_of_neg hα hβ0 hβ1 hlam (neg_lt_zero.mpr hx)

/-- `tsMinusMeasure α β lam` has Lebesgue density `tsMinusDensity α β lam`. -/
theorem tsMinusMeasure_eq_withDensity {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    tsMinusMeasure α β lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (tsMinusDensity α β lam x) := by
  rw [tsMinusMeasure_def, tsPlusMeasure_eq_withDensity hα hβ0 hβ1 hlam,
    withDensity_map_neg (measurable_tsPlusDensity α β lam).ennreal_ofReal]; rfl

/-- Sign duality: $X$ has law `tsMinusMeasure α β lam` iff $-X$ has law `tsPlusMeasure α β lam`. -/
theorem hasLaw_tsMinusMeasure_iff_neg_hasLaw_tsPlusMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (α β lam : ℝ) :
    HasLaw X (tsMinusMeasure α β lam) P ↔
      HasLaw (fun ω ↦ -X ω) (tsPlusMeasure α β lam) P := by
  constructor
  · intro hX
    have hcomp := (hasLaw_map (X := Neg.neg) (P := tsMinusMeasure α β lam)
      measurable_neg.aemeasurable).fun_comp hX
    rwa [tsMinusMeasure_def, Measure.map_map measurable_neg measurable_neg,
      show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id by ext; simp, Measure.map_id] at hcomp
  · intro hneg
    have hcomp := (hasLaw_map (X := Neg.neg) (P := tsPlusMeasure α β lam)
      measurable_neg.aemeasurable).fun_comp hneg
    simpa [tsMinusMeasure_def] using hcomp

end Papers.arxiv_2510_01211
