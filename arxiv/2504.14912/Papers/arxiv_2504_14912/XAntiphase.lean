module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar
   Sar, Dibakar Ghosh, "Dynamics of pulsating swarmalators on a ring", arXiv:2504.14912 (v1),
   https://arxiv.org/abs/2504.14912v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2504_14912.ContinuumStates
import Papers.arxiv_2504_14912.Model
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Limit: $x$-Antiphase Sync State

Formalizes Section III.B.4 of Ghosh, O'Keeffe, Sar, and Ghosh on the continuum $x$-antiphase
sync state (Eq. (47)), under standard Lean axioms.

## Main declarations

- `continuumVelocityXMeasure`, `continuumVelocityThetaMeasure`: measure-theoretic continuum
  spatial and phase velocity functionals $(v_x[\mu], v_\theta[\mu])$ (Eq. (30) / line 435).
- `xAntiphaseMeasure`, `xAntiphaseVelocityTheta`: two-cluster spatial Dirac measure
  $\rho(x, \theta) = p\,\delta_0(x) P_p(\theta) + q\,\delta_\pi(x) P_q(\theta)$ on
  $\{0\} \times [\pi, 2\pi] \cup \{\pi\} \times [0, \pi]$ and the explicit phase velocity
  functional (lines 437–444).
- `xAntiphaseMomentP`, `xAntiphaseMomentQ`: phase dipole moments
  $I_p = \int_\pi^{2\pi} \cos\theta'\,P_p(\theta')\,d\theta'$ and
  $I_q = \int_0^\pi \cos\theta'\,P_q(\theta')\,d\theta'$.
- `continuumVelocityThetaMeasure_xAntiphase`, `continuumVelocityThetaMeasure_one_xAntiphase`,
  `continuumVelocityXMeasure_xAntiphase_zero`, `continuumVelocityXMeasure_xAntiphase_pi`,
  `xAntiphase_equilibrium_iff`: exact phase velocity formula
  $v_\theta(x, \theta) = -K \sin\theta \cos x [p(1 + I_p) - q(1 + I_q)]$, stationarity of the
  two spatial clusters $x \in \{0, \pi\}$ for all $J$, and the equilibrium characterization
  $p(1 + I_p) - q(1 + I_q) = 0$ (Eq. (47), line 448).
- `continuumOrderXMeasure`, `continuumOrder2XMeasure`, `continuumOrder2XMeasure_xAntiphase`,
  `continuumOrderXMeasure_xAntiphase`: continuum spatial order parameters $R_{2x} = 1$
  ($r_{2x} = 1$) and $R_x = p - q$ (line 142).
- `symmetricAntiphaseDensityP`, `symmetricAntiphaseDensityQ`,
  `symmetricAntiphase_equilibrium`, `asymmetricAntiphaseDensityP`,
  `asymmetricAntiphaseDensityQ`, `asymmetricAntiphase_equilibrium`,
  `xAntiphase_prose_moment_ne_asymmetric`: explicit symmetric
  ($p = q = 1/2$) and asymmetric ($p = 3/5 \ne 2/5 = q$) solutions of Eq. (47) demonstrating
  non-uniqueness of continuum $x$-antiphase equilibria (line 461), together with a
  counterexample to the line-446 prose typo $I_{p,q} = \int P_{p,q}(\theta)\,d\theta$.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.A
  (line 142, $x$-antiphase order parameters) and Section III.B.4
  (`x (antiphase) sync state`, lines 418–473, Eq. (47)).

## Source clarificatory notes

- Line 446 omits the factor $\cos\theta'$ when restating $I_{p,q}$ in prose
  ($I_{p,q} = \int P_{p,q}(\theta)\,d\theta$), whereas line 439 expands
  $\int (1 + \cos\theta') P_{p,q}(\theta')\,d\theta' = 1 + I_{p,q}$ for normalized densities
  $P_{p,q}$; accordingly `xAntiphaseMomentP` and `xAntiphaseMomentQ` define
  $I_p = \int_\pi^{2\pi} \cos\theta'\,P_p(\theta')\,d\theta'$ and
  $I_q = \int_0^\pi \cos\theta'\,P_q(\theta')\,d\theta'$.
- Line 435 sets $K = 1$ when writing $v_\theta$; `continuumVelocityThetaMeasure` retains the
  general coupling $K$ from Eq. (30) and specializes to line 435 at $K = 1$.
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Measure-Valued Continuum Velocities and Order Parameters -/

/-- Measure-theoretic continuum spatial velocity functional $v_x[\mu](x, \theta)$
(Eq. (30)). -/
noncomputable def continuumVelocityXMeasure (J : ℝ) (μ : Measure (ℝ × ℝ)) (x θ : ℝ) : ℝ :=
  J * ∫ z : ℝ × ℝ, Real.sin (z.1 - x) * Real.cos (z.2 - θ) ∂μ

@[simp]
lemma continuumVelocityXMeasure_apply (J : ℝ) (μ : Measure (ℝ × ℝ)) (x θ : ℝ) :
    continuumVelocityXMeasure J μ x θ =
      J * ∫ z : ℝ × ℝ, Real.sin (z.1 - x) * Real.cos (z.2 - θ) ∂μ := by
  rfl

/-- Measure-theoretic continuum phase velocity functional $v_\theta[\mu](x, \theta)$
(Eq. (30) / line 435 with $R(\theta) = -\sin\theta$ and $P(\theta') = 1 + \cos\theta'$). -/
noncomputable def continuumVelocityThetaMeasure (K : ℝ) (μ : Measure (ℝ × ℝ))
    (x θ : ℝ) : ℝ :=
  K * ∫ z : ℝ × ℝ,
    winfreeResponse θ * winfreePulse z.2 * Real.cos (z.1 - x) ∂μ

@[simp]
lemma continuumVelocityThetaMeasure_apply (K : ℝ) (μ : Measure (ℝ × ℝ)) (x θ : ℝ) :
    continuumVelocityThetaMeasure K μ x θ =
      -K * ∫ z : ℝ × ℝ,
        Real.sin θ * (1 + Real.cos z.2) * Real.cos (z.1 - x) ∂μ := by
  simp only [continuumVelocityThetaMeasure, winfreeResponse_apply, winfreePulse_apply, neg_mul,
    integral_neg, mul_neg]

/-- Measure-theoretic continuum spatial order parameter
$R_x[\mu] = \int e^{i x'}\,d\mu(x', \theta')$. -/
noncomputable def continuumOrderXMeasure (μ : Measure (ℝ × ℝ)) : ℂ :=
  ∫ z : ℝ × ℝ, Complex.exp (Complex.I * (z.1 : ℂ)) ∂μ

/-- Measure-theoretic continuum second-harmonic spatial order parameter
$R_{2x}[\mu] = \int e^{2 i x'}\,d\mu(x', \theta')$. -/
noncomputable def continuumOrder2XMeasure (μ : Measure (ℝ × ℝ)) : ℂ :=
  ∫ z : ℝ × ℝ, Complex.exp (Complex.I * ((2 * z.1 : ℝ) : ℂ)) ∂μ

/-! ### Two-Cluster $x$-Antiphase Measure, Dipole Moments, and Velocity Formula -/

/-- Two-cluster spatial Dirac measure for the continuum $x$-antiphase state (line 437):
$\rho(x, \theta) = p\,\delta_0(x) P_p(\theta) + q\,\delta_\pi(x) P_q(\theta)$ supported on
$\{0\} \times (\pi, 2\pi] \cup \{\pi\} \times (0, \pi]$. -/
noncomputable def xAntiphaseMeasure (p q : ℝ) (P_p P_q : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal p •
      ((Measure.dirac (0 : ℝ)).prod
        ((volume.restrict (Set.Ioc Real.pi (2 * Real.pi))).withDensity
          (fun θ => ENNReal.ofReal (P_p θ)))) +
    ENNReal.ofReal q •
      ((Measure.dirac Real.pi).prod
        ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).withDensity
          (fun θ => ENNReal.ofReal (P_q θ))))

/-- Explicit density-integral phase velocity functional for the two-cluster $x$-antiphase
distribution (lines 439–440). -/
noncomputable def xAntiphaseVelocityTheta (K p q : ℝ) (P_p P_q : ℝ → ℝ) (x θ : ℝ) : ℝ :=
  -K * Real.sin θ *
    (p * Real.cos x * (∫ θ' in Real.pi..(2 * Real.pi), (1 + Real.cos θ') * P_p θ') +
      q * Real.cos (Real.pi - x) * (∫ θ' in (0 : ℝ)..Real.pi, (1 + Real.cos θ') * P_q θ'))

@[simp]
lemma xAntiphaseVelocityTheta_apply (K p q : ℝ) (P_p P_q : ℝ → ℝ) (x θ : ℝ) :
    xAntiphaseVelocityTheta K p q P_p P_q x θ =
      -K * Real.sin θ *
        (p * Real.cos x * (∫ θ' in Real.pi..(2 * Real.pi), (1 + Real.cos θ') * P_p θ') +
          q * Real.cos (Real.pi - x) * (∫ θ' in (0 : ℝ)..Real.pi, (1 + Real.cos θ') * P_q θ')) := by
  rfl

/-- Phase dipole moment $I_p = \int_\pi^{2\pi} \cos\theta'\,P_p(\theta')\,d\theta'$ of the
$x = 0$ cluster (line 439 / line 444). -/
noncomputable def xAntiphaseMomentP (P_p : ℝ → ℝ) : ℝ :=
  ∫ θ' in Real.pi..(2 * Real.pi), Real.cos θ' * P_p θ'

/-- Phase dipole moment $I_q = \int_0^\pi \cos\theta'\,P_q(\theta')\,d\theta'$ of the
$x = \pi$ cluster (line 440 / line 444). -/
noncomputable def xAntiphaseMomentQ (P_q : ℝ → ℝ) : ℝ :=
  ∫ θ' in (0 : ℝ)..Real.pi, Real.cos θ' * P_q θ'

private lemma isFiniteMeasure_withDensity_Ioc {u v : ℝ} {P : ℝ → ℝ}
    (hP_nonneg : ∀ θ, 0 ≤ P θ)
    (hP_int : IntervalIntegrable P volume u v) :
    IsFiniteMeasure ((volume.restrict (Set.Ioc u v)).withDensity
      (fun θ => ENNReal.ofReal (P θ))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hP_intOn : IntegrableOn P (Set.Ioc u v) volume := hP_int.1
  have hfin : (∫⁻ θ in Set.Ioc u v, ‖P θ‖ₑ) < ⊤ := hP_intOn.2
  have heq : (fun θ : ℝ => ENNReal.ofReal (P θ)) = fun θ : ℝ => ‖P θ‖ₑ := by
    ext θ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hP_nonneg θ)]
  rw [heq]
  exact hfin

private lemma integrable_dirac_prod_withDensity_Ioc {E : Type*} [NormedAddCommGroup E]
    (a u v : ℝ) {P : ℝ → ℝ}
    (hP_meas : Measurable P) (hP_nonneg : ∀ θ, 0 ≤ P θ)
    (hP_int : IntervalIntegrable P volume u v) {f : ℝ × ℝ → E} (hf : Continuous f) :
    Integrable f ((Measure.dirac a).prod
      ((volume.restrict (Set.Ioc u v)).withDensity (fun θ => ENNReal.ofReal (P θ)))) := by
  let ν := (volume.restrict (Set.Ioc u v)).withDensity (fun θ => ENNReal.ofReal (P θ))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_Ioc hP_nonneg hP_int
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hf.eNorm.aemeasurable, lintegral_dirac]
  have hdens_meas : Measurable (fun θ : ℝ => ENNReal.ofReal (P θ)) :=
    ENNReal.measurable_ofReal.comp hP_meas
  have hf_sec : Measurable (fun y : ℝ => ‖f (a, y)‖ₑ) :=
    (hf.comp (Continuous.prodMk_right a)).eNorm.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf_sec]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn
    (hf.comp (Continuous.prodMk_right a)).norm.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hP_intOn : IntegrableOn P (Set.Ioc u v) volume := hP_int.1
  have hP_lint : (∫⁻ θ in Set.Ioc u v, ENNReal.ofReal (P θ)) < ⊤ := by
    have heq : (fun θ : ℝ => ENNReal.ofReal (P θ)) = fun θ : ℝ => ‖P θ‖ₑ := by
      ext θ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hP_nonneg θ)]
    rw [heq]
    exact hP_intOn.2
  calc (∫⁻ θ in Set.Ioc u v, ENNReal.ofReal (P θ) * ‖f (a, θ)‖ₑ)
      ≤ ∫⁻ θ in Set.Ioc u v, ENNReal.ofReal (P θ) * ENNReal.ofReal M₀ := by
        refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ?_
        gcongr
        have hθcc : θ ∈ Set.Icc u v := Set.Ioc_subset_Icc_self hθ
        have hbound : ‖f (a, θ)‖ ≤ M₀ := by
          have hb := hM θ hθcc
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
          exact hb.trans (le_max_left M 0)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hbound
    _ = (∫⁻ θ in Set.Ioc u v, ENNReal.ofReal (P θ)) * ENNReal.ofReal M₀ :=
        lintegral_mul_const _ hdens_meas
    _ < ⊤ := ENNReal.mul_lt_top hP_lint ENNReal.ofReal_lt_top

private lemma integral_dirac_prod_withDensity_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a u v : ℝ} (huv : u ≤ v) {P : ℝ → ℝ}
    (hP_meas : Measurable P) (hP_nonneg : ∀ θ, 0 ≤ P θ)
    (hP_int : IntervalIntegrable P volume u v) {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ z : ℝ × ℝ, f z ∂((Measure.dirac a).prod
      ((volume.restrict (Set.Ioc u v)).withDensity (fun θ => ENNReal.ofReal (P θ))))) =
      ∫ θ' in u..v, P θ' • f (a, θ') := by
  let ν := (volume.restrict (Set.Ioc u v)).withDensity (fun θ => ENNReal.ofReal (P θ))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_Ioc hP_nonneg hP_int
  have hint := integrable_dirac_prod_withDensity_Ioc a u v hP_meas hP_nonneg hP_int hf
  rw [MeasureTheory.integral_prod f hint, MeasureTheory.integral_dirac]
  let Pnn : ℝ → NNReal := fun θ => ⟨P θ, hP_nonneg θ⟩
  have hPnn_meas : Measurable Pnn := Measurable.subtype_mk hP_meas
  have hdens : (fun θ : ℝ => ENNReal.ofReal (P θ)) = fun θ : ℝ => (Pnn θ : ℝ≥0∞) := by
    ext θ
    apply ENNReal.coe_inj.mpr
    exact Real.toNNReal_of_nonneg (hP_nonneg θ)
  rw [hdens, _root_.integral_withDensity_eq_integral_smul hPnn_meas]
  have hsmul : (fun θ : ℝ => Pnn θ • f (a, θ)) = fun θ : ℝ => P θ • f (a, θ) := by
    ext θ
    rfl
  rw [hsmul, ← intervalIntegral.integral_of_le huv]

private lemma integral_xAntiphaseMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {P_p P_q : ℝ → ℝ}
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ z : ℝ × ℝ, f z ∂(xAntiphaseMeasure p q P_p P_q)) =
      p • (∫ θ' in Real.pi..(2 * Real.pi), P_p θ' • f (0, θ')) +
        q • (∫ θ' in (0 : ℝ)..Real.pi, P_q θ' • f (Real.pi, θ')) := by
  have hpi1 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
  have hint1 := integrable_dirac_prod_withDensity_Ioc 0 Real.pi (2 * Real.pi)
    hPp_meas hPp_nonneg hPp_int hf
  have hint2 := integrable_dirac_prod_withDensity_Ioc Real.pi 0 Real.pi
    hPq_meas hPq_nonneg hPq_int hf
  rw [xAntiphaseMeasure,
    MeasureTheory.integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
      (hint2.smul_measure ENNReal.ofReal_ne_top),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    integral_dirac_prod_withDensity_Ioc hpi1 hPp_meas hPp_nonneg hPp_int hf,
    integral_dirac_prod_withDensity_Ioc hpi0 hPq_meas hPq_nonneg hPq_int hf]

/-- Equivalence of the measure-theoretic phase velocity $v_\theta[\rho]$ and the explicit
two-cluster density formula `xAntiphaseVelocityTheta` (lines 439–440). -/
theorem continuumVelocityThetaMeasure_xAntiphase_eq_explicit (K p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi) (x θ : ℝ) :
    continuumVelocityThetaMeasure K (xAntiphaseMeasure p q P_p P_q) x θ =
      xAntiphaseVelocityTheta K p q P_p P_q x θ := by
  have hf : Continuous (fun z : ℝ × ℝ =>
      Real.sin θ * (1 + Real.cos z.2) * Real.cos (z.1 - x)) :=
    (continuous_const.mul (continuous_const.add
      (Real.continuous_cos.comp continuous_snd))).mul
      (Real.continuous_cos.comp (continuous_fst.sub continuous_const))
  rw [continuumVelocityThetaMeasure_apply, xAntiphaseVelocityTheta_apply,
    integral_xAntiphaseMeasure hp hq hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int hf]
  simp only [smul_eq_mul, zero_sub, Real.cos_neg]
  have h1 : (∫ θ' in Real.pi..(2 * Real.pi),
      P_p θ' * (Real.sin θ * (1 + Real.cos θ') * Real.cos x)) =
      (Real.sin θ * Real.cos x) *
        ∫ θ' in Real.pi..(2 * Real.pi), (1 + Real.cos θ') * P_p θ' := by
    have hpull : (fun θ' : ℝ => P_p θ' * (Real.sin θ * (1 + Real.cos θ') * Real.cos x)) =
        fun θ' : ℝ => (Real.sin θ * Real.cos x) * ((1 + Real.cos θ') * P_p θ') := by
      ext θ'
      ring
    rw [hpull, intervalIntegral.integral_const_mul]
  have h2 : (∫ θ' in (0 : ℝ)..Real.pi,
      P_q θ' * (Real.sin θ * (1 + Real.cos θ') * Real.cos (Real.pi - x))) =
      (Real.sin θ * Real.cos (Real.pi - x)) *
        ∫ θ' in (0 : ℝ)..Real.pi, (1 + Real.cos θ') * P_q θ' := by
    have hpull : (fun θ' : ℝ =>
        P_q θ' * (Real.sin θ * (1 + Real.cos θ') * Real.cos (Real.pi - x))) =
        fun θ' : ℝ => (Real.sin θ * Real.cos (Real.pi - x)) * ((1 + Real.cos θ') * P_q θ') := by
      ext θ'
      ring
    rw [hpull, intervalIntegral.integral_const_mul]
  rw [h1, h2]
  ring

private lemma integral_one_add_cos_mul {u v : ℝ} {P : ℝ → ℝ}
    (hP_int : IntervalIntegrable P volume u v)
    (hP_norm : (∫ θ' in u..v, P θ') = 1) :
    (∫ θ' in u..v, (1 + Real.cos θ') * P θ') = 1 + ∫ θ' in u..v, Real.cos θ' * P θ' := by
  have hcos_int : IntervalIntegrable (fun θ' : ℝ => Real.cos θ' * P θ') volume u v :=
    hP_int.continuousOn_mul Real.continuous_cos.continuousOn
  have hfun : (fun θ' : ℝ => (1 + Real.cos θ') * P θ') =
      fun θ' : ℝ => P θ' + Real.cos θ' * P θ' := by
    ext θ'
    ring
  rw [hfun, intervalIntegral.integral_add hP_int hcos_int, hP_norm]

/-- Exact phase velocity formula for the continuum $x$-antiphase state (lines 439–445):
$v_\theta(x, \theta) = -K \sin\theta \cos x \big[p(1 + I_p) - q(1 + I_q)\big]$. -/
theorem continuumVelocityThetaMeasure_xAntiphase (K p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), P_p θ') = 1)
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    (hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, P_q θ') = 1) (x θ : ℝ) :
    continuumVelocityThetaMeasure K (xAntiphaseMeasure p q P_p P_q) x θ =
      -K * Real.sin θ * Real.cos x *
        (p * (1 + xAntiphaseMomentP P_p) - q * (1 + xAntiphaseMomentQ P_q)) := by
  rw [continuumVelocityThetaMeasure_xAntiphase_eq_explicit K p q hp hq P_p P_q
      hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int,
    xAntiphaseVelocityTheta_apply,
    integral_one_add_cos_mul hPp_int hPp_norm,
    integral_one_add_cos_mul hPq_int hPq_norm,
    Real.cos_pi_sub]
  dsimp [xAntiphaseMomentP, xAntiphaseMomentQ]
  ring

/-- Unit-coupling specialization ($K = 1$) of the $x$-antiphase phase velocity (line 444):
$v_\theta(x, \theta) = -\sin\theta \cos x \big[p(1 + I_p) - q(1 + I_q)\big]$. -/
theorem continuumVelocityThetaMeasure_one_xAntiphase (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), P_p θ') = 1)
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    (hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, P_q θ') = 1) (x θ : ℝ) :
    continuumVelocityThetaMeasure 1 (xAntiphaseMeasure p q P_p P_q) x θ =
      -Real.sin θ * Real.cos x *
        (p * (1 + xAntiphaseMomentP P_p) - q * (1 + xAntiphaseMomentQ P_q)) := by
  rw [continuumVelocityThetaMeasure_xAntiphase 1 p q hp hq P_p P_q
    hPp_meas hPp_nonneg hPp_int hPp_norm hPq_meas hPq_nonneg hPq_int hPq_norm]
  ring

/-- Stationarity of the $x = 0$ spatial cluster for all $J$ (line 431):
$v_x(0, \theta) = 0$. -/
theorem continuumVelocityXMeasure_xAntiphase_zero (J p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi) (θ : ℝ) :
    continuumVelocityXMeasure J (xAntiphaseMeasure p q P_p P_q) 0 θ = 0 := by
  have hf : Continuous (fun z : ℝ × ℝ => Real.sin (z.1 - 0) * Real.cos (z.2 - θ)) :=
    (Real.continuous_sin.comp (continuous_fst.sub continuous_const)).mul
      (Real.continuous_cos.comp (continuous_snd.sub continuous_const))
  rw [continuumVelocityXMeasure_apply,
    integral_xAntiphaseMeasure hp hq hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int hf]
  simp

/-- Stationarity of the $x = \pi$ spatial cluster for all $J$ (line 431):
$v_x(\pi, \theta) = 0$. -/
theorem continuumVelocityXMeasure_xAntiphase_pi (J p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi) (θ : ℝ) :
    continuumVelocityXMeasure J (xAntiphaseMeasure p q P_p P_q) Real.pi θ = 0 := by
  have hf : Continuous (fun z : ℝ × ℝ => Real.sin (z.1 - Real.pi) * Real.cos (z.2 - θ)) :=
    (Real.continuous_sin.comp (continuous_fst.sub continuous_const)).mul
      (Real.continuous_cos.comp (continuous_snd.sub continuous_const))
  rw [continuumVelocityXMeasure_apply,
    integral_xAntiphaseMeasure hp hq hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int hf]
  simp

/-- Exact equilibrium characterization for the continuum $x$-antiphase sync state (Eq. (47),
line 448): for $K \ne 0$, the phase velocity $v_\theta$ vanishes everywhere on the two spatial
clusters $x \in \{0, \pi\}$ iff $p(1 + I_p) - q(1 + I_q) = 0$. -/
theorem xAntiphase_equilibrium_iff (K p q : ℝ) (hK : K ≠ 0) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), P_p θ') = 1)
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    (hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, P_q θ') = 1) :
    (∀ x ∈ ({0, Real.pi} : Set ℝ), ∀ θ : ℝ,
      continuumVelocityThetaMeasure K (xAntiphaseMeasure p q P_p P_q) x θ = 0) ↔
    p * (1 + xAntiphaseMomentP P_p) - q * (1 + xAntiphaseMomentQ P_q) = 0 := by
  constructor
  · intro hvel
    have h0 := hvel 0 (by simp) (Real.pi / 2)
    rw [continuumVelocityThetaMeasure_xAntiphase K p q hp hq P_p P_q
      hPp_meas hPp_nonneg hPp_int hPp_norm hPq_meas hPq_nonneg hPq_int hPq_norm] at h0
    simp only [Real.sin_pi_div_two, mul_one, Real.cos_zero, mul_eq_zero, neg_eq_zero] at h0
    exact h0.resolve_left hK
  · intro hbal x _ θ
    rw [continuumVelocityThetaMeasure_xAntiphase K p q hp hq P_p P_q
      hPp_meas hPp_nonneg hPp_int hPp_norm hPq_meas hPq_nonneg hPq_int hPq_norm, hbal, mul_zero]

/-! ### Continuum Spatial Order Parameters in the $x$-Antiphase State -/

/-- Second-harmonic spatial order parameter $R_{2x} = p + q$ (hence $R_{2x} = 1$ when
$p + q = 1$, line 142). -/
theorem continuumOrder2XMeasure_xAntiphase (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), P_p θ') = 1)
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    (hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, P_q θ') = 1) :
    continuumOrder2XMeasure (xAntiphaseMeasure p q P_p P_q) = ((p + q : ℝ) : ℂ) := by
  have hf : Continuous (fun z : ℝ × ℝ => Complex.exp (Complex.I * ((2 * z.1 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))
  rw [continuumOrder2XMeasure,
    integral_xAntiphaseMeasure hp hq hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int hf]
  have hexp_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_ofReal, hPp_norm, Complex.ofReal_one, hexp_pi, hPq_norm,
    Complex.real_smul, Complex.ofReal_add]

/-- Modulus $r_{2x} = \|R_{2x}\| = 1$ in the normalized $x$-antiphase state $p + q = 1$
(line 142). -/
theorem norm_continuumOrder2XMeasure_xAntiphase (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), P_p θ') = 1)
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    (hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, P_q θ') = 1) :
    ‖continuumOrder2XMeasure (xAntiphaseMeasure p q P_p P_q)‖ = 1 := by
  rw [continuumOrder2XMeasure_xAntiphase p q hp hq P_p P_q
    hPp_meas hPp_nonneg hPp_int hPp_norm hPq_meas hPq_nonneg hPq_int hPq_norm, hpq]
  simp

/-- First-harmonic spatial order parameter $R_x = p - q$ in the $x$-antiphase state. -/
theorem continuumOrderXMeasure_xAntiphase (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (P_p P_q : ℝ → ℝ)
    (hPp_meas : Measurable P_p) (hPp_nonneg : ∀ θ, 0 ≤ P_p θ)
    (hPp_int : IntervalIntegrable P_p volume Real.pi (2 * Real.pi))
    (hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), P_p θ') = 1)
    (hPq_meas : Measurable P_q) (hPq_nonneg : ∀ θ, 0 ≤ P_q θ)
    (hPq_int : IntervalIntegrable P_q volume 0 Real.pi)
    (hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, P_q θ') = 1) :
    continuumOrderXMeasure (xAntiphaseMeasure p q P_p P_q) = ((p - q : ℝ) : ℂ) := by
  have hf : Continuous (fun z : ℝ × ℝ => Complex.exp (Complex.I * (z.1 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
  rw [continuumOrderXMeasure,
    integral_xAntiphaseMeasure hp hq hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int hf]
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_neg, intervalIntegral.integral_ofReal, hPp_norm,
    Complex.ofReal_one, hexp_pi, mul_neg_one, hPq_norm, Complex.real_smul, Complex.ofReal_sub]
  ring

/-! ### Non-Uniqueness: Symmetric and Asymmetric Constructive Equilibria -/

/-- Uniform phase density $P_p(\theta) = \frac{1}{\pi}$ on $[\pi, 2\pi]$ for the symmetric
$x$-antiphase solution (line 461). -/
noncomputable def symmetricAntiphaseDensityP : ℝ → ℝ := fun _ => 1 / Real.pi

/-- Uniform phase density $P_q(\theta) = \frac{1}{\pi}$ on $[0, \pi]$ for the symmetric
$x$-antiphase solution (line 461). -/
noncomputable def symmetricAntiphaseDensityQ : ℝ → ℝ := fun _ => 1 / Real.pi

/-- Constructive symmetric $x$-antiphase equilibrium ($p = q = 1/2$, uniform densities):
$p(1 + I_p) - q(1 + I_q) = 0$ and both spatial and phase velocities vanish on
$\{0, \pi\} \times \mathbb{R}$ for all $J, K \in \mathbb{R}$ (line 461). -/
theorem symmetricAntiphase_equilibrium (J K : ℝ) :
    (1 / 2 : ℝ) * (1 + xAntiphaseMomentP symmetricAntiphaseDensityP) -
      (1 / 2 : ℝ) * (1 + xAntiphaseMomentQ symmetricAntiphaseDensityQ) = 0 ∧
    ∀ x ∈ ({0, Real.pi} : Set ℝ), ∀ θ : ℝ,
      continuumVelocityXMeasure J
        (xAntiphaseMeasure (1 / 2) (1 / 2)
          symmetricAntiphaseDensityP symmetricAntiphaseDensityQ) x θ = 0 ∧
      continuumVelocityThetaMeasure K
        (xAntiphaseMeasure (1 / 2) (1 / 2)
          symmetricAntiphaseDensityP symmetricAntiphaseDensityQ) x θ = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hPp_meas : Measurable symmetricAntiphaseDensityP := measurable_const
  have hPq_meas : Measurable symmetricAntiphaseDensityQ := measurable_const
  have hPp_nonneg : ∀ θ, 0 ≤ symmetricAntiphaseDensityP θ := fun _ => by
    unfold symmetricAntiphaseDensityP
    positivity
  have hPq_nonneg : ∀ θ, 0 ≤ symmetricAntiphaseDensityQ θ := fun _ => by
    unfold symmetricAntiphaseDensityQ
    positivity
  have hPp_int : IntervalIntegrable symmetricAntiphaseDensityP volume Real.pi (2 * Real.pi) :=
    intervalIntegrable_const
  have hPq_int : IntervalIntegrable symmetricAntiphaseDensityQ volume 0 Real.pi :=
    intervalIntegrable_const
  have hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), symmetricAntiphaseDensityP θ') = 1 := by
    dsimp only [symmetricAntiphaseDensityP]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hlen]
    field_simp
  have hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, symmetricAntiphaseDensityQ θ') = 1 := by
    dsimp only [symmetricAntiphaseDensityQ]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hIp : xAntiphaseMomentP symmetricAntiphaseDensityP = 0 := by
    dsimp [xAntiphaseMomentP, symmetricAntiphaseDensityP]
    have hfun : (fun θ' : ℝ => Real.cos θ' * (1 / Real.pi)) =
        fun θ' : ℝ => (1 / Real.pi) * Real.cos θ' := by
      ext θ'
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_pi]
    ring
  have hIq : xAntiphaseMomentQ symmetricAntiphaseDensityQ = 0 := by
    dsimp [xAntiphaseMomentQ, symmetricAntiphaseDensityQ]
    have hfun : (fun θ' : ℝ => Real.cos θ' * (1 / Real.pi)) =
        fun θ' : ℝ => (1 / Real.pi) * Real.cos θ' := by
      ext θ'
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_zero]
    ring
  have hbal : (1 / 2 : ℝ) * (1 + xAntiphaseMomentP symmetricAntiphaseDensityP) -
      (1 / 2 : ℝ) * (1 + xAntiphaseMomentQ symmetricAntiphaseDensityQ) = 0 := by
    rw [hIp, hIq]
    ring
  refine ⟨hbal, fun x hx θ => ⟨?_, ?_⟩⟩
  · rcases hx with rfl | hx
    · exact continuumVelocityXMeasure_xAntiphase_zero J (1 / 2) (1 / 2) (by norm_num)
        (by norm_num) _ _ hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int θ
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact continuumVelocityXMeasure_xAntiphase_pi J (1 / 2) (1 / 2) (by norm_num)
        (by norm_num) _ _ hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int θ
  · rw [continuumVelocityThetaMeasure_xAntiphase K (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      _ _ hPp_meas hPp_nonneg hPp_int hPp_norm hPq_meas hPq_nonneg hPq_int hPq_norm, hbal, mul_zero]

/-- Cosine-tilted phase density $P_p(\theta) = \frac{1}{\pi}\left(1 - \frac{2}{3}\cos\theta\right)$
on $[\pi, 2\pi]$ for an asymmetric ($p = 3/5 \ne 2/5 = q$) $x$-antiphase solution (line 461). -/
noncomputable def asymmetricAntiphaseDensityP (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (1 - (2 / 3) * Real.cos θ)

/-- Uniform phase density $P_q(\theta) = \frac{1}{\pi}$ on $[0, \pi]$ paired with
`asymmetricAntiphaseDensityP` for an asymmetric ($p = 3/5 \ne 2/5 = q$) $x$-antiphase
solution (line 461). -/
noncomputable def asymmetricAntiphaseDensityQ : ℝ → ℝ := fun _ => 1 / Real.pi

private lemma integral_cos_sq_pi_two_pi :
    (∫ θ' in Real.pi..(2 * Real.pi), Real.cos θ' ^ 2) = Real.pi / 2 := by
  have hfun : (fun θ' : ℝ => Real.cos θ' ^ 2) =
      fun θ' : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * θ') := by
    ext θ'
    rw [Real.cos_sq]
    ring
  have hcos2 : (∫ θ' in Real.pi..(2 * Real.pi), Real.cos (2 * θ')) = 0 := by
    have hcomp := intervalIntegral.integral_comp_mul_left Real.cos (two_ne_zero (α := ℝ))
      (a := Real.pi) (b := 2 * Real.pi)
    rw [hcomp, integral_cos]
    have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show (2 : ℝ) * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    have h2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    rw [h4, h2]
    ring
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, hcos2, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Constructive asymmetric $x$-antiphase equilibrium ($p = 3/5, q = 2/5$ with $p \ne q$ and
$p + q = 1$): $I_p = -1/3$, $I_q = 0$, $p(1 + I_p) - q(1 + I_q) = 0$, and both spatial and
phase velocities vanish on $\{0, \pi\} \times \mathbb{R}$ for all $J, K \in \mathbb{R}$
(line 461). -/
theorem asymmetricAntiphase_equilibrium (J K : ℝ) :
    (3 / 5 : ℝ) ≠ (2 / 5 : ℝ) ∧
    (3 / 5 : ℝ) + (2 / 5 : ℝ) = 1 ∧
    (3 / 5 : ℝ) * (1 + xAntiphaseMomentP asymmetricAntiphaseDensityP) -
      (2 / 5 : ℝ) * (1 + xAntiphaseMomentQ asymmetricAntiphaseDensityQ) = 0 ∧
    ∀ x ∈ ({0, Real.pi} : Set ℝ), ∀ θ : ℝ,
      continuumVelocityXMeasure J
        (xAntiphaseMeasure (3 / 5) (2 / 5)
          asymmetricAntiphaseDensityP asymmetricAntiphaseDensityQ) x θ = 0 ∧
      continuumVelocityThetaMeasure K
        (xAntiphaseMeasure (3 / 5) (2 / 5)
          asymmetricAntiphaseDensityP asymmetricAntiphaseDensityQ) x θ = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hPp_meas : Measurable asymmetricAntiphaseDensityP := by
    unfold asymmetricAntiphaseDensityP
    fun_prop
  have hPq_meas : Measurable asymmetricAntiphaseDensityQ := measurable_const
  have hPp_nonneg : ∀ θ, 0 ≤ asymmetricAntiphaseDensityP θ := by
    intro θ
    unfold asymmetricAntiphaseDensityP
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hpos : 0 < 1 / Real.pi := by positivity
    nlinarith
  have hPq_nonneg : ∀ θ, 0 ≤ asymmetricAntiphaseDensityQ θ := fun _ => by
    unfold asymmetricAntiphaseDensityQ
    positivity
  have hPp_int : IntervalIntegrable asymmetricAntiphaseDensityP volume Real.pi (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold asymmetricAntiphaseDensityP; fun_prop) _ _
  have hPq_int : IntervalIntegrable asymmetricAntiphaseDensityQ volume 0 Real.pi :=
    intervalIntegrable_const
  have hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), asymmetricAntiphaseDensityP θ') = 1 := by
    unfold asymmetricAntiphaseDensityP
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    have hlen : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hlen]
    field_simp
    ring
  have hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, asymmetricAntiphaseDensityQ θ') = 1 := by
    dsimp only [asymmetricAntiphaseDensityQ]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hIp : xAntiphaseMomentP asymmetricAntiphaseDensityP = -(1 / 3) := by
    dsimp [xAntiphaseMomentP, asymmetricAntiphaseDensityP]
    have hfun : (fun θ' : ℝ => Real.cos θ' * ((1 / Real.pi) * (1 - (2 / 3) * Real.cos θ'))) =
        fun θ' : ℝ => (1 / Real.pi) * (Real.cos θ' - (2 / 3) * Real.cos θ' ^ 2) := by
      ext θ'
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_pi,
      integral_cos_sq_pi_two_pi]
    field_simp
    ring
  have hIq : xAntiphaseMomentQ asymmetricAntiphaseDensityQ = 0 := by
    dsimp [xAntiphaseMomentQ, asymmetricAntiphaseDensityQ]
    have hfun : (fun θ' : ℝ => Real.cos θ' * (1 / Real.pi)) =
        fun θ' : ℝ => (1 / Real.pi) * Real.cos θ' := by
      ext θ'
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_zero]
    ring
  have hbal : (3 / 5 : ℝ) * (1 + xAntiphaseMomentP asymmetricAntiphaseDensityP) -
      (2 / 5 : ℝ) * (1 + xAntiphaseMomentQ asymmetricAntiphaseDensityQ) = 0 := by
    rw [hIp, hIq]
    ring
  refine ⟨by norm_num, by norm_num, hbal, fun x hx θ => ⟨?_, ?_⟩⟩
  · rcases hx with rfl | hx
    · exact continuumVelocityXMeasure_xAntiphase_zero J (3 / 5) (2 / 5) (by norm_num)
        (by norm_num) _ _ hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int θ
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact continuumVelocityXMeasure_xAntiphase_pi J (3 / 5) (2 / 5) (by norm_num)
        (by norm_num) _ _ hPp_meas hPp_nonneg hPp_int hPq_meas hPq_nonneg hPq_int θ
  · rw [continuumVelocityThetaMeasure_xAntiphase K (3 / 5) (2 / 5) (by norm_num) (by norm_num)
      _ _ hPp_meas hPp_nonneg hPp_int hPp_norm hPq_meas hPq_nonneg hPq_int hPq_norm, hbal, mul_zero]

/-- Counterexample to the line-446 prose restatement $I_{p,q} = \int P_{p,q}(\theta)\,d\theta$:
for normalized densities ($\int P_p = \int P_q = 1$), substituting $I_p = \int P_p = 1$ and
$I_q = \int P_q = 1$ into Eq. (47) forces $p = q$, ruling out asymmetric equilibria such as
`asymmetricAntiphaseDensityP`/`asymmetricAntiphaseDensityQ` ($p = 3/5 \ne 2/5 = q$), whereas
the cosine dipole moment satisfies `xAntiphaseMomentP asymmetricAntiphaseDensityP = -1/3 ≠ 1`. -/
theorem xAntiphase_prose_moment_ne_asymmetric :
    (∫ θ' in Real.pi..(2 * Real.pi), asymmetricAntiphaseDensityP θ') = 1 ∧
    xAntiphaseMomentP asymmetricAntiphaseDensityP = -(1 / 3) ∧
    xAntiphaseMomentP asymmetricAntiphaseDensityP ≠
      ∫ θ' in Real.pi..(2 * Real.pi), asymmetricAntiphaseDensityP θ' ∧
    ∀ p q : ℝ,
      p * (1 + ∫ θ' in Real.pi..(2 * Real.pi), asymmetricAntiphaseDensityP θ') -
        q * (1 + ∫ θ' in (0 : ℝ)..Real.pi, asymmetricAntiphaseDensityQ θ') = 0 →
      p = q := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hPp_norm : (∫ θ' in Real.pi..(2 * Real.pi), asymmetricAntiphaseDensityP θ') = 1 := by
    unfold asymmetricAntiphaseDensityP
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    have hlen : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hlen]
    field_simp
    ring
  have hPq_norm : (∫ θ' in (0 : ℝ)..Real.pi, asymmetricAntiphaseDensityQ θ') = 1 := by
    dsimp only [asymmetricAntiphaseDensityQ]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hIp : xAntiphaseMomentP asymmetricAntiphaseDensityP = -(1 / 3) := by
    dsimp [xAntiphaseMomentP, asymmetricAntiphaseDensityP]
    have hfun : (fun θ' : ℝ => Real.cos θ' * ((1 / Real.pi) * (1 - (2 / 3) * Real.cos θ'))) =
        fun θ' : ℝ => (1 / Real.pi) * (Real.cos θ' - (2 / 3) * Real.cos θ' ^ 2) := by
      ext θ'
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_pi,
      integral_cos_sq_pi_two_pi]
    field_simp
    ring
  refine ⟨hPp_norm, hIp, ?_, ?_⟩
  · rw [hIp, hPp_norm]
    norm_num
  · intro p q hbal
    rw [hPp_norm, hPq_norm] at hbal
    linarith

end Papers.arxiv_2504_14912
