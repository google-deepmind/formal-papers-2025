module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
public import Papers.arxiv_2505_08518.PosteriorAndEM

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Space-Power Prior Sparse Bayesian Learning (SPP-SBL): Measure-Theoretic EM Theory

Formalizes the general measure-theoretic EM evidence lower bound (ELBO), KL decomposition,
tangency, and monotonicity theorems on arbitrary measure spaces `(X, ν)` and unconstrained
parameter spaces `Θ`, bridges `emElbo` to the canonical `InformationTheory.variationalELBO` and
`InformationTheory.klDiv` carriers, instantiates EM monotonicity on the continuous SPP-SBL model
over `EuclideanSpace ℝ (Fin n)` with Lebesgue measure (`volume`) including the exact
noise-precision M-step update `gammaUpdateTrue`, and provides both continuous Gaussian and
discrete counterexamples to the intermediate conditional-factorization claim in `\eqref{Q1}`
(`SPP_SBL.tex:483-495`).

## Main declarations
* `Papers.arxiv_2505_08518.emElbo`, `emQSurrogate`, `emElbo_eq_variationalELBO`,
  `emElbo_eq_neg_densityRelEntropy`, `log_marginal_eq_klDiv_add_emElbo`,
  `emElbo_decomposition`, `emElbo_le_log_marginal`, `emElbo_self_eq_log_marginal`,
  `em_monotonicity`: general measure-theoretic EM ELBO, canonical variational-ELBO / KL-divergence
  bridges, KL gap, lower bound, tangency, and monotonicity.
* `Papers.arxiv_2505_08518.spp_em_monotonicity`, `spp_em_monotonicity_gamma_step`: continuous
  SPP-SBL EM monotonicity on `EuclideanSpace ℝ (Fin n)` showing that increasing
  `qAlphaBeta + qGammaTrue` (and in particular applying the exact `gammaUpdateTrue` M-step) cannot
  decrease the log marginal density `log (∫ x, sppCompleteJointPDFReal ... x)`.
* `Papers.arxiv_2505_08518.erratum_eq_Q1_continuous_counterexample`,
  `erratum_eq_Q1_counterexample`: continuous Gaussian and discrete 2-state counterexamples to
  `\eqref{Q1}`.

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  Section IV (L475–495, eq. `\eqref{Q1}` and EM monotonicity).

## Formalization notes
Formalizes genuine-carrier counterexamples to the Section IV `\eqref{Q1}` discrepancy documented
in `Papers/arxiv_2505_08518/README.md` (`## Formalization Notes`):
`erratum_eq_Q1_continuous_counterexample` on `ℝ × ℝ` with Lebesgue measure, together with the
companion discrete witness `erratum_eq_Q1_counterexample` on `Bool × Bool` with counting measure.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_08518

open Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

/-! ### Section IV: General Measure-Theoretic EM ELBO & Monotonicity -/

/-- Evidence lower bound (ELBO) on a general measure space `(X, ν)`:
`L(θ | θ') = ∫ x, q_{θ'}(x) * log (p(θ, x) / q_{θ'}(x)) ∂ν`, where
`q_{θ'}(x) = pJoint θ' x / ∫ z, pJoint θ' z ∂ν`. -/
noncomputable def emElbo {Θ X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pJoint : Θ → X → ℝ) (θ θ' : Θ) : ℝ :=
  let m' := ∫ z, pJoint θ' z ∂ν
  ∫ x, (pJoint θ' x / m') * Real.log (pJoint θ x / (pJoint θ' x / m')) ∂ν

/-- Definitional unfolding of `emElbo`. -/
theorem emElbo_def {Θ X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pJoint : Θ → X → ℝ) (θ θ' : Θ) :
    emElbo ν pJoint θ θ' =
      ∫ x, (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
        Real.log (pJoint θ x / (pJoint θ' x / ∫ z, pJoint θ' z ∂ν)) ∂ν := by rfl

/-- Bridge identifying `emElbo` with the canonical variational evidence lower bound
`InformationTheory.variationalELBO` evaluated at the normalized posterior density
`q_{θ'}(x) = pJoint θ' x / ∫ z, pJoint θ' z ∂ν`. -/
theorem emElbo_eq_variationalELBO {Θ X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pJoint : Θ → X → ℝ) (θ θ' : Θ) :
    emElbo ν pJoint θ θ' =
      InformationTheory.variationalELBO ν (pJoint θ)
        (fun x ↦ pJoint θ' x / ∫ z, pJoint θ' z ∂ν) := by
  rw [emElbo_def, InformationTheory.variationalELBO_def]

/-- Bridge identifying `emElbo` with the negated density relative entropy
`-InformationTheory.densityRelEntropy`. -/
theorem emElbo_eq_neg_densityRelEntropy {Θ X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pJoint : Θ → X → ℝ) (θ θ' : Θ) :
    emElbo ν pJoint θ θ' =
      -InformationTheory.densityRelEntropy ν
        (fun x ↦ pJoint θ' x / ∫ z, pJoint θ' z ∂ν) (pJoint θ) := by
  rw [emElbo_eq_variationalELBO, InformationTheory.variationalELBO_eq_neg_densityRelEntropy]

/-- Exact measure-theoretic KL–ELBO decomposition bridging `emElbo` to the canonical
`InformationTheory.klDiv` divergence on `σ`-finite measure spaces `(X, ν)`. -/
theorem log_marginal_eq_klDiv_add_emElbo {Θ X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SigmaFinite ν] {pJoint : Θ → X → ℝ} {θ θ' : Θ}
    (hpθ : ∀ x, 0 < pJoint θ x) (hpθ' : ∀ x, 0 < pJoint θ' x)
    (hintθ : Integrable (pJoint θ) ν)
    (hm : 0 < ∫ z, pJoint θ z ∂ν) (hm' : 0 < ∫ z, pJoint θ' z ∂ν)
    (hq_log_q : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ' x / ∫ z, pJoint θ' z ∂ν)) ν)
    (hq_log_p : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ x)) ν) :
    Real.log (∫ x, pJoint θ x ∂ν) =
      (InformationTheory.klDiv
        (ν.withDensity fun x ↦ ENNReal.ofReal (pJoint θ' x / ∫ z, pJoint θ' z ∂ν))
        (ν.withDensity fun x ↦
          ENNReal.ofReal (pJoint θ x / ∫ z, pJoint θ z ∂ν))).toReal +
      emElbo ν pJoint θ θ' := by
  rw [emElbo_eq_variationalELBO]
  exact InformationTheory.log_marginal_eq_klDiv_add_variationalELBO ν (pJoint θ)
    (fun x ↦ pJoint θ' x / ∫ z, pJoint θ' z ∂ν)
    (fun x ↦ (hpθ x).le) hintθ hm
    (fun x ↦ div_nonneg (hpθ' x).le hm'.le)
    (by rw [integral_div, div_self hm'.ne'])
    (Filter.Eventually.of_forall fun x _ ↦ (hpθ x).ne')
    hq_log_q hq_log_p

/-- Expected log-posterior surrogate on a general measure space `(X, ν)` with positive
`θ`-independent reference density `pRef : X → ℝ` (representing `p(x | y)`):
`Q(θ | θ') = ∫ x, q_{θ'}(x) * log (p(θ, x) / pRef x) ∂ν`. -/
noncomputable def emQSurrogate {Θ X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pJoint : Θ → X → ℝ) (pRef : X → ℝ) (θ θ' : Θ) : ℝ :=
  let m' := ∫ z, pJoint θ' z ∂ν
  ∫ x, (pJoint θ' x / m') * Real.log (pJoint θ x / pRef x) ∂ν

/-- Definitional unfolding of `emQSurrogate`. -/
theorem emQSurrogate_def {Θ X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pJoint : Θ → X → ℝ) (pRef : X → ℝ) (θ θ' : Θ) :
    emQSurrogate ν pJoint pRef θ θ' =
      ∫ x, (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
        Real.log (pJoint θ x / pRef x) ∂ν := by rfl

/-- Exact measure-theoretic EM ELBO-KL decomposition on an arbitrary measure space `(X, ν)`
and unconstrained parameter space `Θ`:
`log (∫ x, p(θ, x) ∂ν) - L(θ | θ') = ∫ x, q_{θ'}(x) log (q_{θ'}(x) / p(x | θ)) ∂ν ≥ 0`. -/
theorem emElbo_decomposition {Θ X : Type*} [MeasurableSpace X] {ν : Measure X}
    {pJoint : Θ → X → ℝ} {θ θ' : Θ}
    (hpθ : ∀ x, 0 < pJoint θ x) (hpθ' : ∀ x, 0 < pJoint θ' x)
    (hintθ : Integrable (pJoint θ) ν) (hintθ' : Integrable (pJoint θ') ν)
    (hm : 0 < ∫ z, pJoint θ z ∂ν) (hm' : 0 < ∫ z, pJoint θ' z ∂ν)
    (hlog : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ x / (pJoint θ' x / ∫ z, pJoint θ' z ∂ν))) ν) :
    Real.log (∫ x, pJoint θ x ∂ν) - emElbo ν pJoint θ θ' =
        ∫ x, (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
          Real.log ((pJoint θ' x / ∫ z, pJoint θ' z ∂ν) /
            (pJoint θ x / ∫ z, pJoint θ z ∂ν)) ∂ν ∧
      0 ≤ Real.log (∫ x, pJoint θ x ∂ν) - emElbo ν pJoint θ θ' := by
  set m := ∫ z, pJoint θ z ∂ν
  set m' := ∫ z, pJoint θ' z ∂ν
  have hq_int : Integrable (fun x ↦ pJoint θ' x / m') ν := hintθ'.div_const m'
  have hp_int : Integrable (fun x ↦ pJoint θ x / m) ν := hintθ.div_const m
  have hint_q : ∫ x, pJoint θ' x / m' ∂ν = 1 := by
    rw [integral_div, div_self hm'.ne']
  have hint_p : ∫ x, pJoint θ x / m ∂ν = 1 := by
    rw [integral_div, div_self hm.ne']
  have hconst_int : Integrable (fun x ↦ (pJoint θ' x / m') * Real.log m) ν :=
    hq_int.mul_const (Real.log m)
  have hpt_decomp : ∀ x,
      (pJoint θ' x / m') * Real.log m -
          (pJoint θ' x / m') * Real.log (pJoint θ x / (pJoint θ' x / m')) =
        (pJoint θ' x / m') * Real.log ((pJoint θ' x / m') / (pJoint θ x / m)) := fun x ↦ by
    have hq_pos : 0 < pJoint θ' x / m' := div_pos (hpθ' x) hm'
    rw [← mul_sub, ← Real.log_div hm.ne' (div_pos (hpθ x) hq_pos).ne']
    congr 2; field_simp [hm.ne', hm'.ne', (hpθ x).ne', (hpθ' x).ne']
  have hkl_int : Integrable (fun x ↦
      (pJoint θ' x / m') * Real.log ((pJoint θ' x / m') / (pJoint θ x / m))) ν := by
    rw [show (fun x ↦ (pJoint θ' x / m') * Real.log ((pJoint θ' x / m') / (pJoint θ x / m))) =
        fun x ↦ (pJoint θ' x / m') * Real.log m -
          (pJoint θ' x / m') * Real.log (pJoint θ x / (pJoint θ' x / m')) from
      funext fun x ↦ (hpt_decomp x).symm]
    exact hconst_int.sub hlog
  have hdecomp : Real.log m - emElbo ν pJoint θ θ' =
      ∫ x, (pJoint θ' x / m') * Real.log ((pJoint θ' x / m') / (pJoint θ x / m)) ∂ν := by
    rw [emElbo_def, show Real.log m = ∫ x, (pJoint θ' x / m') * Real.log m ∂ν by
      rw [integral_mul_const, hint_q, one_mul], ← integral_sub hconst_int hlog]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt_decomp)
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp]
  have hterm : ∀ x,
      pJoint θ' x / m' - pJoint θ x / m ≤
        (pJoint θ' x / m') * Real.log ((pJoint θ' x / m') / (pJoint θ x / m)) := fun x ↦ by
    have hq_pos : 0 < pJoint θ' x / m' := div_pos (hpθ' x) hm'
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos (div_pos (hpθ x) hm) hq_pos)
    have hneg : -Real.log ((pJoint θ x / m) / (pJoint θ' x / m')) =
        Real.log ((pJoint θ' x / m') / (pJoint θ x / m)) := by rw [← Real.log_inv, inv_div]
    have hmul : (pJoint θ' x / m') * (1 - (pJoint θ x / m) / (pJoint θ' x / m')) =
        pJoint θ' x / m' - pJoint θ x / m := by field_simp [hm.ne', hm'.ne', (hpθ' x).ne']
    rw [← hmul, ← hneg]; nlinarith
  have hmono : ∫ x, (pJoint θ' x / m' - pJoint θ x / m) ∂ν ≤
      ∫ x, (pJoint θ' x / m') * Real.log ((pJoint θ' x / m') / (pJoint θ x / m)) ∂ν :=
    integral_mono (hq_int.sub hp_int) hkl_int hterm
  rw [integral_sub hq_int hp_int, hint_q, hint_p, sub_self] at hmono
  exact hmono

/-- Lower-bound property of the general measure-theoretic EM ELBO:
`L(θ | θ') ≤ log (∫ x, p(θ, x) ∂ν)`. -/
theorem emElbo_le_log_marginal {Θ X : Type*} [MeasurableSpace X] {ν : Measure X}
    {pJoint : Θ → X → ℝ} {θ θ' : Θ}
    (hpθ : ∀ x, 0 < pJoint θ x) (hpθ' : ∀ x, 0 < pJoint θ' x)
    (hintθ : Integrable (pJoint θ) ν) (hintθ' : Integrable (pJoint θ') ν)
    (hm : 0 < ∫ z, pJoint θ z ∂ν) (hm' : 0 < ∫ z, pJoint θ' z ∂ν)
    (hlog : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ x / (pJoint θ' x / ∫ z, pJoint θ' z ∂ν))) ν) :
    emElbo ν pJoint θ θ' ≤ Real.log (∫ x, pJoint θ x ∂ν) := by
  have h := (emElbo_decomposition hpθ hpθ' hintθ hintθ' hm hm' hlog).2; linarith

/-- Tangency property of the general measure-theoretic EM ELBO:
`L(θ' | θ') = log (∫ x, p(θ', x) ∂ν)`. -/
theorem emElbo_self_eq_log_marginal {Θ X : Type*} [MeasurableSpace X] {ν : Measure X}
    {pJoint : Θ → X → ℝ} {θ' : Θ}
    (hpθ' : ∀ x, 0 < pJoint θ' x) (hm' : 0 < ∫ z, pJoint θ' z ∂ν) :
    emElbo ν pJoint θ' θ' = Real.log (∫ x, pJoint θ' x ∂ν) := by
  set m' := ∫ z, pJoint θ' z ∂ν
  have hpt : ∀ x, (pJoint θ' x / m') * Real.log (pJoint θ' x / (pJoint θ' x / m')) =
      (pJoint θ' x / m') * Real.log m' := fun x ↦ by
    have hdiv : pJoint θ' x / (pJoint θ' x / m') = m' := by field_simp [(hpθ' x).ne', hm'.ne']
    rw [hdiv]
  rw [emElbo_def, integral_congr_ae (Filter.Eventually.of_forall hpt), integral_mul_const,
    integral_div, div_self hm'.ne', one_mul]

/-- General measure-theoretic EM monotonicity theorem on an arbitrary measure space `(X, ν)`
and unconstrained parameter space `Θ`: if an update `θ' ↦ θ` does not decrease the surrogate
`Q(θ | θ')` (relative to any positive `θ`-independent reference density `pRef`), then the
log-marginal `log (∫ x, p(θ, x) ∂ν)` cannot decrease. -/
theorem em_monotonicity {Θ X : Type*} [MeasurableSpace X] {ν : Measure X}
    {pJoint : Θ → X → ℝ} {pRef : X → ℝ} {θ θ' : Θ}
    (hpθ : ∀ x, 0 < pJoint θ x) (hpθ' : ∀ x, 0 < pJoint θ' x) (hpRef : ∀ x, 0 < pRef x)
    (hintθ : Integrable (pJoint θ) ν) (hintθ' : Integrable (pJoint θ') ν)
    (hm : 0 < ∫ z, pJoint θ z ∂ν) (hm' : 0 < ∫ z, pJoint θ' z ∂ν)
    (hlogθ : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ x / (pJoint θ' x / ∫ z, pJoint θ' z ∂ν))) ν)
    (hQθ : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ x / pRef x)) ν)
    (hQθ' : Integrable (fun x ↦ (pJoint θ' x / ∫ z, pJoint θ' z ∂ν) *
      Real.log (pJoint θ' x / pRef x)) ν)
    (hQ : emQSurrogate ν pJoint pRef θ' θ' ≤ emQSurrogate ν pJoint pRef θ θ') :
    Real.log (∫ x, pJoint θ' x ∂ν) ≤ Real.log (∫ x, pJoint θ x ∂ν) := by
  set m' := ∫ z, pJoint θ' z ∂ν
  have hlogθ' : Integrable (fun x ↦ (pJoint θ' x / m') *
      Real.log (pJoint θ' x / (pJoint θ' x / m'))) ν := by
    have hpt : (fun x ↦ (pJoint θ' x / m') * Real.log (pJoint θ' x / (pJoint θ' x / m'))) =
        fun x ↦ (pJoint θ' x / m') * Real.log m' := funext fun x ↦ by
      have hdiv : pJoint θ' x / (pJoint θ' x / m') = m' := by field_simp [(hpθ' x).ne', hm'.ne']
      rw [hdiv]
    rw [hpt]
    exact (hintθ'.div_const m').mul_const _
  have hdiff : emElbo ν pJoint θ θ' - emElbo ν pJoint θ' θ' =
      emQSurrogate ν pJoint pRef θ θ' - emQSurrogate ν pJoint pRef θ' θ' := by
    rw [emElbo_def, emElbo_def, emQSurrogate_def, emQSurrogate_def,
      ← integral_sub hlogθ hlogθ', ← integral_sub hQθ hQθ']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hq_pos : 0 < pJoint θ' x / m' := div_pos (hpθ' x) hm'
    rw [← mul_sub, ← mul_sub,
      Real.log_div (hpθ x).ne' hq_pos.ne', Real.log_div (hpθ' x).ne' hq_pos.ne',
      Real.log_div (hpθ x).ne' (hpRef x).ne', Real.log_div (hpθ' x).ne' (hpRef x).ne']
    ring
  calc Real.log (∫ x, pJoint θ' x ∂ν)
      = emElbo ν pJoint θ' θ' := (emElbo_self_eq_log_marginal hpθ' hm').symm
    _ ≤ emElbo ν pJoint θ θ' := by linarith
    _ ≤ Real.log (∫ x, pJoint θ x ∂ν) :=
        emElbo_le_log_marginal hpθ hpθ' hintθ hintθ' hm hm' hlogθ

/-! ### Section IV: Continuous SPP-SBL EM Monotonicity Instantiation -/

/-- Continuous SPP-SBL EM monotonicity: instantiating `em_monotonicity` on the continuous
latent space `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume` and complete-data joint
density `sppCompleteJointPDFReal`, any hyperparameter update `(α', β', γ') ↦ (α, β, γ)` that
increases the decoupled E-step objective `qAlphaBeta + qGammaTrue` (evaluated at the posterior
moments of `(α', β', γ')`) cannot decrease the log marginal density
`log (∫ x, p(y, x, α, β, γ) dx)`. -/
theorem spp_em_monotonicity {m n : ℕ} {a b c d g h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hh : 0 < h)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α α' : Fin n → ℝ} {β β' : Fin (n - 1) → ℝ} {γ γ' : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : 0 < γ)
    (hα' : ∀ i, 0 < α' i) (hβ' : ∀ j, 0 < β' j) (hγ' : 0 < γ')
    (hQ : let μ' := posteriorMean Φ y α' β' γ'
          let S' := posteriorCov Φ α' β' γ'
          let s' := fun i ↦ (μ' i) ^ 2 + S' i i
          let r' := ‖y - Φ.toEuclideanLin μ'‖ ^ 2 + (S' * (Φᵀ * Φ)).trace
          qAlphaBeta a b c d s' α' β' + qGammaTrue m g h r' γ' ≤
            qAlphaBeta a b c d s' α β + qGammaTrue m g h r' γ) :
    Real.log (∫ x : EuclideanSpace ℝ (Fin n),
        sppCompleteJointPDFReal a b c d g h Φ y (α', β', γ') x) ≤
      Real.log (∫ x : EuclideanSpace ℝ (Fin n),
        sppCompleteJointPDFReal a b c d g h Φ y (α, β, γ) x) := by
  set pJ := sppCompleteJointPDFReal a b c d g h Φ y
  set θ := (α, β, γ)
  set θ' := (α', β', γ')
  set μ' := posteriorMean Φ y α' β' γ'
  set S' := posteriorCov Φ α' β' γ'
  have hS' : S'.PosDef := posteriorCov_posDef Φ hα' (fun j ↦ (hβ' j).le) hγ'
  have hgauss_int : ∀ (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ),
      (∀ i, 0 < α₀ i) → (∀ j, 0 < β₀ j) → 0 < γ₀ →
      ∃ Z > 0, (∀ x, pJ (α₀, β₀, γ₀) x =
        Z * multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
          (posteriorCov Φ α₀ β₀ γ₀) x) ∧
        Integrable (pJ (α₀, β₀, γ₀)) volume ∧
        ∫ x : EuclideanSpace ℝ (Fin n), pJ (α₀, β₀, γ₀) x = Z := by
    intro α₀ β₀ γ₀ hα₀ hβ₀ hγ₀
    obtain ⟨Z₀, hZ₀, hprop⟩ := posterior_density_proportional Φ y hα₀ (fun j ↦ (hβ₀ j).le) hγ₀
    have hαp : 0 < alphaPriorPDFReal a b α₀ := by
      rw [alphaPriorPDFReal_def]; exact Finset.prod_pos fun i _ ↦ gammaPDFReal_pos ha hb (hα₀ i)
    have hβp : 0 < betaPriorPDFReal c d β₀ := by
      rw [betaPriorPDFReal_def]; exact Finset.prod_pos fun j _ ↦ gammaPDFReal_pos hc hd (hβ₀ j)
    have hγp : 0 < gammaPriorPDFReal g h γ₀ := by
      rw [gammaPriorPDFReal_def]; exact gammaPDFReal_pos hg hh hγ₀
    set Z := Z₀ * alphaPriorPDFReal a b α₀ * betaPriorPDFReal c d β₀ * gammaPriorPDFReal g h γ₀
    have hZ : 0 < Z := by positivity
    have hfac : ∀ x, pJ (α₀, β₀, γ₀) x =
        Z * multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
          (posteriorCov Φ α₀ β₀ γ₀) x := fun x ↦ by
      dsimp only [pJ, Z]
      rw [sppCompleteJointPDFReal_def, hprop x]; ring
    have hS₀ : (posteriorCov Φ α₀ β₀ γ₀).PosDef :=
      posteriorCov_posDef Φ hα₀ (fun j ↦ (hβ₀ j).le) hγ₀
    have hpdf_int_one :
        ∫ x : EuclideanSpace ℝ (Fin n),
          multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
            (posteriorCov Φ α₀ β₀ γ₀) x = 1 ∧
        Integrable (multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
          (posteriorCov Φ α₀ β₀ γ₀)) volume := by
      have hmeas : AEStronglyMeasurable (multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
          (posteriorCov Φ α₀ β₀ γ₀)) volume :=
        (measurable_multivariateGaussianPDFReal
          (posteriorMean Φ y α₀ β₀ γ₀) (posteriorCov Φ α₀ β₀ γ₀)).aestronglyMeasurable
      have hnn : ∀ x, 0 ≤ multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
          (posteriorCov Φ α₀ β₀ γ₀) x :=
        multivariateGaussianPDFReal_nonneg _ _
      have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
            (posteriorCov Φ α₀ β₀ γ₀) x) = 1 := by
        have h1 : (multivariateGaussian (posteriorMean Φ y α₀ β₀ γ₀)
            (posteriorCov Φ α₀ β₀ γ₀)) Set.univ = 1 := measure_univ
        rw [multivariateGaussian_eq_withDensity hS₀, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
        simpa [multivariateGaussianPDF_def] using h1
      have hint_pdf : Integrable (multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
          (posteriorCov Φ α₀ β₀ γ₀)) volume := by
        refine ⟨hmeas, ?_⟩
        rw [HasFiniteIntegral]
        have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin n),
            ‖multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
              (posteriorCov Φ α₀ β₀ γ₀) x‖ₑ =
            ∫⁻ x : EuclideanSpace ℝ (Fin n),
              ENNReal.ofReal (multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
                (posteriorCov Φ α₀ β₀ γ₀) x) := by
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal (hnn x)]
        rw [h1, hlint]; exact ENNReal.one_lt_top
      have hval : ∫ x : EuclideanSpace ℝ (Fin n),
          multivariateGaussianPDFReal (posteriorMean Φ y α₀ β₀ γ₀)
            (posteriorCov Φ α₀ β₀ γ₀) x = 1 := by
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hmeas, hlint]
        simp
      exact ⟨hval, hint_pdf⟩
    refine ⟨Z, hZ, hfac, ?_, ?_⟩
    · rw [show pJ (α₀, β₀, γ₀) = fun x ↦ Z * multivariateGaussianPDFReal
          (posteriorMean Φ y α₀ β₀ γ₀) (posteriorCov Φ α₀ β₀ γ₀) x from funext hfac]
      exact hpdf_int_one.2.const_mul Z
    · rw [integral_congr_ae (Filter.Eventually.of_forall hfac), integral_const_mul,
        hpdf_int_one.1, mul_one]
  obtain ⟨Z, hZ, hfac, hintθ, hmargθ⟩ := hgauss_int α β γ hα hβ hγ
  obtain ⟨Z', hZ', hfac', hintθ', hmargθ'⟩ := hgauss_int α' β' γ' hα' hβ' hγ'
  have hq_eq : ∀ x, pJ θ' x / ∫ z, pJ θ' z = multivariateGaussianPDFReal μ' S' x := fun x ↦ by
    rw [hmargθ', hfac' x, mul_div_cancel_left₀ _ hZ'.ne']
  have hpos_all : ∀ (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ),
      (∀ i, 0 < α₀ i) → (∀ j, 0 < β₀ j) → 0 < γ₀ → ∀ x, 0 < pJ (α₀, β₀, γ₀) x := by
    intro α₀ β₀ γ₀ hα₀ hβ₀ hγ₀ x
    obtain ⟨Z₀, hZ₀, hfac₀, _, _⟩ := hgauss_int α₀ β₀ γ₀ hα₀ hβ₀ hγ₀
    rw [hfac₀ x]
    exact mul_pos hZ₀ (multivariateGaussianPDFReal_pos
      (posteriorCov_posDef Φ hα₀ (fun j ↦ (hβ₀ j).le) hγ₀).det_pos _ _)
  have hpθ : ∀ x, 0 < pJ θ x := hpos_all α β γ hα hβ hγ
  have hpθ' : ∀ x, 0 < pJ θ' x := hpos_all α' β' γ' hα' hβ' hγ'
  have hbridge : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (Integrable (fun x ↦ multivariateGaussianPDFReal μ' S' x * f x) volume ↔
        Integrable f (multivariateGaussian μ' S')) ∧
      ∫ x, multivariateGaussianPDFReal μ' S' x * f x =
        ∫ x, f x ∂multivariateGaussian μ' S' := by
    intro f
    have hd_meas : Measurable (multivariateGaussianPDF μ' S') :=
      measurable_multivariateGaussianPDF μ' S'
    have hd_lt : ∀ᵐ x ∂volume, multivariateGaussianPDF μ' S' x < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ multivariateGaussianPDF_lt_top _ _ _
    rw [multivariateGaussian_eq_withDensity hS' μ']
    constructor
    · rw [integrable_withDensity_iff_integrable_smul' (g := f) hd_meas hd_lt]
      simp_rw [toReal_multivariateGaussianPDF, smul_eq_mul]
    · rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
      simp_rw [toReal_multivariateGaussianPDF, smul_eq_mul]
  have hint_log_pJ : ∀ (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ),
      (∀ i, 0 < α₀ i) → (∀ j, 0 < β₀ j) → 0 < γ₀ →
      Integrable (fun x ↦ Real.log (pJ (α₀, β₀, γ₀) x)) (multivariateGaussian μ' S') := by
    intro α₀ β₀ γ₀ hα₀ hβ₀ hγ₀
    have hdec : (fun x ↦ Real.log (pJ (α₀, β₀, γ₀) x)) =
        fun x ↦ (Real.log (sppPriorPDFReal α₀ β₀ x) + Real.log (alphaPriorPDFReal a b α₀) +
            Real.log (betaPriorPDFReal c d β₀)) +
          (Real.log (gammaPriorPDFReal g h γ₀) + Real.log (obsLikelihoodPDFReal Φ γ₀ x y)) :=
      funext fun x ↦ log_sppCompleteJointPDFReal_decouple ha hb hc hd hg hh Φ y hα₀ hβ₀ hγ₀ x
    rw [hdec]
    exact (((integrable_log_sppPriorPDFReal μ' S' hα₀ (fun j ↦ (hβ₀ j).le)).add
      (integrable_const _)).add (integrable_const _)).add
      ((integrable_const _).add (integrable_log_obsLikelihoodPDFReal Φ y μ' S' hγ₀))
  have hint_log_q : Integrable (fun x ↦ Real.log (multivariateGaussianPDFReal μ' S' x))
      (multivariateGaussian μ' S') := by
    have hpt : (fun x ↦ Real.log (multivariateGaussianPDFReal μ' S' x)) =
        fun x ↦ Real.log (pJ θ' x) - Real.log Z' := funext fun x ↦ by
      rw [hfac' x, Real.log_mul hZ'.ne' (multivariateGaussianPDFReal_pos hS'.det_pos _ _).ne']
      ring
    rw [hpt]
    exact (hint_log_pJ α' β' γ' hα' hβ' hγ').sub (integrable_const _)
  have hlogθ : Integrable (fun x ↦ (pJ θ' x / ∫ z, pJ θ' z) *
      Real.log (pJ θ x / (pJ θ' x / ∫ z, pJ θ' z))) volume := by
    have hpt : (fun x ↦ (pJ θ' x / ∫ z, pJ θ' z) *
        Real.log (pJ θ x / (pJ θ' x / ∫ z, pJ θ' z))) =
        fun x ↦ multivariateGaussianPDFReal μ' S' x *
          (Real.log (pJ θ x) - Real.log (multivariateGaussianPDFReal μ' S' x)) := funext fun x ↦ by
      rw [hq_eq x, Real.log_div (hpθ x).ne' (multivariateGaussianPDFReal_pos hS'.det_pos _ _).ne']
    rw [hpt]
    exact (hbridge _).1.mpr ((hint_log_pJ α β γ hα hβ hγ).sub hint_log_q)
  have hQ_int : ∀ (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ),
      (∀ i, 0 < α₀ i) → (∀ j, 0 < β₀ j) → 0 < γ₀ →
      Integrable (fun x ↦ (pJ θ' x / ∫ z, pJ θ' z) *
        Real.log (pJ (α₀, β₀, γ₀) x / 1)) volume := by
    intro α₀ β₀ γ₀ hα₀ hβ₀ hγ₀
    have hpt : (fun x ↦ (pJ θ' x / ∫ z, pJ θ' z) * Real.log (pJ (α₀, β₀, γ₀) x / 1)) =
        fun x ↦ multivariateGaussianPDFReal μ' S' x * Real.log (pJ (α₀, β₀, γ₀) x) :=
      funext fun x ↦ by rw [hq_eq x, div_one]
    rw [hpt]
    exact (hbridge _).1.mpr (hint_log_pJ α₀ β₀ γ₀ hα₀ hβ₀ hγ₀)
  have hQ_eval : ∀ (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ),
      (∀ i, 0 < α₀ i) → (∀ j, 0 < β₀ j) → 0 < γ₀ →
      emQSurrogate volume pJ (fun _ ↦ 1) (α₀, β₀, γ₀) θ' =
        qAlphaBeta a b c d (fun i ↦ (μ' i) ^ 2 + S' i i) α₀ β₀ +
          qGammaTrue m g h (‖y - Φ.toEuclideanLin μ'‖ ^ 2 + (S' * (Φᵀ * Φ)).trace) γ₀ +
          (((n : ℝ) * (a * Real.log b - Real.log (Real.Gamma a)) +
            ((n - 1 : ℕ) : ℝ) * (c * Real.log d - Real.log (Real.Gamma c)) -
            ((n : ℝ) / 2) * Real.log (2 * Real.pi)) +
          (g * Real.log h - Real.log (Real.Gamma g) -
            ((m : ℝ) / 2) * Real.log (2 * Real.pi))) := by
    intro α₀ β₀ γ₀ hα₀ hβ₀ hγ₀
    rw [emQSurrogate_def]
    have hpt : ∀ x, (pJ θ' x / ∫ z, pJ θ' z) * Real.log (pJ (α₀, β₀, γ₀) x / 1) =
        multivariateGaussianPDFReal μ' S' x * Real.log (pJ (α₀, β₀, γ₀) x) := fun x ↦ by
      rw [hq_eq x, div_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), (hbridge _).2]
    have hdec : ∀ x, Real.log (pJ (α₀, β₀, γ₀) x) =
        (Real.log (sppPriorPDFReal α₀ β₀ x) + Real.log (alphaPriorPDFReal a b α₀) +
          Real.log (betaPriorPDFReal c d β₀)) +
        (Real.log (gammaPriorPDFReal g h γ₀) + Real.log (obsLikelihoodPDFReal Φ γ₀ x y)) :=
      log_sppCompleteJointPDFReal_decouple ha hb hc hd hg hh Φ y hα₀ hβ₀ hγ₀
    have hintA : Integrable (fun x ↦ Real.log (sppPriorPDFReal α₀ β₀ x) +
        Real.log (alphaPriorPDFReal a b α₀) + Real.log (betaPriorPDFReal c d β₀))
        (multivariateGaussian μ' S') :=
      ((integrable_log_sppPriorPDFReal μ' S' hα₀ (fun j ↦ (hβ₀ j).le)).add
        (integrable_const _)).add (integrable_const _)
    have hintG : Integrable (fun x ↦ Real.log (gammaPriorPDFReal g h γ₀) +
        Real.log (obsLikelihoodPDFReal Φ γ₀ x y)) (multivariateGaussian μ' S') :=
      (integrable_const _).add (integrable_log_obsLikelihoodPDFReal Φ y μ' S' hγ₀)
    rw [integral_congr_ae (Filter.Eventually.of_forall hdec), integral_add hintA hintG,
      integral_log_sppPrior_add_alphaBetaPrior μ' hS'.posSemidef ha hb hc hd hα₀ hβ₀,
      integral_log_gammaPrior_add_obsLikelihood Φ y μ' hS'.posSemidef hg hh hγ₀]
    ring
  have hQ_sur : emQSurrogate volume pJ (fun _ ↦ 1) θ' θ' ≤
      emQSurrogate volume pJ (fun _ ↦ 1) θ θ' := by
    rw [hQ_eval α' β' γ' hα' hβ' hγ', hQ_eval α β γ hα hβ hγ]
    dsimp only at hQ
    linarith
  exact em_monotonicity hpθ hpθ' (fun _ ↦ one_pos) hintθ hintθ'
    (by rw [hmargθ]; exact hZ) (by rw [hmargθ']; exact hZ')
    hlogθ (hQ_int α β γ hα hβ hγ) (hQ_int α' β' γ' hα' hβ' hγ') hQ_sur

/-- Coordinate EM monotonicity for the exact noise-precision M-step: holding `(α', β')` fixed and
updating `γ'` to `gammaUpdateTrue m g h r'` (with `r' = ‖y - Φ μ'‖² + tr(S' Φᵀ Φ)`) cannot
decrease the log marginal density `log (∫ x, p(y, x, α', β', γ) dx)`. -/
theorem spp_em_monotonicity_gamma_step {m n : ℕ} {a b c d g h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hh : 0 < h)
    (hnum : 0 < (m : ℝ) + 2 * (g - 1))
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α' : Fin n → ℝ} {β' : Fin (n - 1) → ℝ} {γ' : ℝ}
    (hα' : ∀ i, 0 < α' i) (hβ' : ∀ j, 0 < β' j) (hγ' : 0 < γ') :
    let μ' := posteriorMean Φ y α' β' γ'
    let S' := posteriorCov Φ α' β' γ'
    let r' := ‖y - Φ.toEuclideanLin μ'‖ ^ 2 + (S' * (Φᵀ * Φ)).trace
    Real.log (∫ x : EuclideanSpace ℝ (Fin n),
        sppCompleteJointPDFReal a b c d g h Φ y (α', β', γ') x) ≤
      Real.log (∫ x : EuclideanSpace ℝ (Fin n),
        sppCompleteJointPDFReal a b c d g h Φ y
          (α', β', gammaUpdateTrue m g h r') x) := by
  dsimp only
  set μ' := posteriorMean Φ y α' β' γ'
  set S' := posteriorCov Φ α' β' γ'
  set r' := ‖y - Φ.toEuclideanLin μ'‖ ^ 2 + (S' * (Φᵀ * Φ)).trace
  have hS' : S'.PosSemidef := (posteriorCov_posDef Φ hα' (fun j ↦ (hβ' j).le) hγ').posSemidef
  have hr'_nn : 0 ≤ r' := by
    rw [show r' = ∫ x : EuclideanSpace ℝ (Fin n), ‖y - Φ.toEuclideanLin x‖ ^ 2
        ∂multivariateGaussian μ' S' from
      (integral_norm_sq_sub_mulVec_multivariateGaussian Φ y μ' hS').symm]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hden : 0 < r' + 2 * h := by linarith
  have hγ_new : 0 < gammaUpdateTrue m g h r' := by
    rw [gammaUpdateTrue_def]
    exact div_pos hnum hden
  refine spp_em_monotonicity ha hb hc hd hg hh Φ y hα' hβ' hγ_new hα' hβ' hγ' ?_
  dsimp only
  have hopt := qGammaTrue_le_at_gammaUpdateTrue m hnum hden hγ'
  linarith

/-! ### Section IV: Counterexamples to `\eqref{Q1}` (`SPP_SBL.tex:488-494`) -/

/-- Continuous Gaussian integral counterexample to the intermediate conditional-factorization
and lower-bound claims in `\eqref{Q1}` (`SPP_SBL.tex:488-494`): on the continuous bivariate
Gaussian density `p(θ, x) = φ(θ) φ(x - θ)` on `ℝ × ℝ` with Lebesgue measure (`volume`),
marginal `p(θ) = φ(θ) = (2π)^{-1/2} exp(-θ²/2)`, latent marginal `p_X(x) = N(0, 2)(x)`,
conditional `p(x | θ = 0) = φ(x)`, and posterior `p(θ = 0 | x) = N(x/2, 1/2)(0)`:
(1) `∫ x, p(0 | x) p(x | 0) = √(2 / (3π)) ≠ 1 / √(2π) = p(0)` (disproving line 1 of `\eqref{Q1}`),
and (2) `Q(0 | 0) = -(1/2) log π - 1/4 > -(1/2) log(2π) = log p(0)` (disproving the lower-bound
and tangency claims for `Q`). -/
theorem erratum_eq_Q1_continuous_counterexample :
    let pJoint : ℝ → ℝ → ℝ := fun θ x ↦
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-θ ^ 2 / 2) *
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - θ) ^ 2 / 2))
    let pX : ℝ → ℝ := fun x ↦
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4)
    (∀ θ x, 0 < pJoint θ x) ∧
      (∀ x, 0 < pX x) ∧
      (∀ x : ℝ, (∫ θ : ℝ, pJoint θ x) = pX x) ∧
      (∫ θ : ℝ, ∫ x : ℝ, pJoint θ x) = 1 ∧
      (∫ x : ℝ, pJoint 0 x) = (2 * Real.pi) ^ (-(1 : ℝ) / 2) ∧
      (∫ x : ℝ, (pJoint 0 x / pX x) * (pJoint 0 x / ∫ z : ℝ, pJoint 0 z)) =
        (3 * Real.pi / 2) ^ (-(1 : ℝ) / 2) ∧
      (∫ x : ℝ, (pJoint 0 x / pX x) * (pJoint 0 x / ∫ z : ℝ, pJoint 0 z)) ≠
        ∫ x : ℝ, pJoint 0 x ∧
      Real.log (∫ x : ℝ, pJoint 0 x) < emQSurrogate volume pJoint pX 0 0 := by
  dsimp only
  set pJoint : ℝ → ℝ → ℝ := fun θ x ↦
    (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-θ ^ 2 / 2) *
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - θ) ^ 2 / 2))
  set pX : ℝ → ℝ := fun x ↦
    (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hposJ : ∀ θ x, 0 < pJoint θ x := fun θ x ↦ by dsimp only [pJoint]; positivity
  have hposX : ∀ x, 0 < pX x := fun x ↦ by dsimp only [pX]; positivity
  have hgauss_half : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = √(2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1; ring
  have hmarg_X : ∀ x : ℝ, (∫ θ : ℝ, pJoint θ x) = pX x := fun x ↦ by
    have hpt : ∀ θ : ℝ, pJoint θ x =
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          Real.exp (-x ^ 2 / 4)) * Real.exp (-(θ - x / 2) ^ 2) := fun θ ↦ by
      dsimp only [pJoint]
      have hexp : Real.exp (-θ ^ 2 / 2) * Real.exp (-(x - θ) ^ 2 / 2) =
          Real.exp (-x ^ 2 / 4) * Real.exp (-(θ - x / 2) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-θ ^ 2 / 2) *
            ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - θ) ^ 2 / 2))
          = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (Real.exp (-θ ^ 2 / 2) * Real.exp (-(x - θ) ^ 2 / 2)) := by ring
        _ = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              Real.exp (-x ^ 2 / 4)) * Real.exp (-(θ - x / 2) ^ 2) := by
            rw [hexp]; ring
    have hshift : ∫ θ : ℝ, Real.exp (-(θ - x / 2) ^ 2) = √Real.pi := by
      change ∫ θ : ℝ, (fun t : ℝ ↦ Real.exp (-t ^ 2)) (θ - x / 2) = √Real.pi
      rw [MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun t : ℝ ↦ Real.exp (-t ^ 2)) (x / 2),
        show (fun t : ℝ ↦ Real.exp (-t ^ 2)) = fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2) by
          ext t; ring_nf,
        integral_gaussian (1 : ℝ), div_one]
    have hcoeff : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √Real.pi =
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      have h2pi_sq : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_neg_one]
      have h4pi_sq : ((4 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (4 * Real.pi)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_neg_one]
      have hsq : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √Real.pi) ^ 2 =
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, h2pi_sq, h4pi_sq, Real.sq_sqrt hpi.le]
        field_simp [hpi.ne']; ring
      have hL : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √Real.pi := by positivity
      have hR : 0 ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
      nlinarith
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hshift]
    dsimp only [pX]
    calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          Real.exp (-x ^ 2 / 4) * √Real.pi
        = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √Real.pi) *
            Real.exp (-x ^ 2 / 4) := by ring
      _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4) := by rw [hcoeff]
  have hnormJ : (∫ θ : ℝ, ∫ x : ℝ, pJoint θ x) = 1 := by
    have hprod1' : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √(2 * Real.pi) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
    have hinner : ∀ θ : ℝ, ∫ x : ℝ, pJoint θ x =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * θ ^ 2) := fun θ ↦ by
      have hpt : ∀ x : ℝ, pJoint θ x =
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * θ ^ 2)) *
            ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * (x - θ) ^ 2)) := fun x ↦ by
        dsimp only [pJoint]
        rw [show -θ ^ 2 / 2 = -(1 / 2 : ℝ) * θ ^ 2 by ring,
          show -(x - θ) ^ 2 / 2 = -(1 / 2 : ℝ) * (x - θ) ^ 2 by ring]
      have hshift : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * (x - θ) ^ 2) = √(2 * Real.pi) := by
        change ∫ x : ℝ, (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (x - θ) = √(2 * Real.pi)
        rw [MeasureTheory.integral_sub_right_eq_self (μ := volume)
            (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) θ, hgauss_half]
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_const_mul, hshift, hprod1', mul_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_const_mul,
      hgauss_half, hprod1']
  have hgauss_three_quarters :
      ∫ x : ℝ, Real.exp (-(3 / 4 : ℝ) * x ^ 2) = √(4 * Real.pi / 3) := by
    rw [integral_gaussian (3 / 4 : ℝ)]
    congr 1; ring
  have hmarg : ∫ x : ℝ, pJoint 0 x = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    have hpt : ∀ x : ℝ, pJoint 0 x =
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2) := fun x ↦ by
      dsimp only [pJoint]
      have h0 : -((0 : ℝ) ^ 2) / 2 = 0 := by ring
      rw [h0, Real.exp_zero, mul_one, sub_zero,
        show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hgauss_half,
      Real.sqrt_eq_rpow]
    have hmul : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          (2 * Real.pi) ^ ((1 : ℝ) / 2)
        = (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2)) := by ring
      _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by rw [hmul, mul_one]
  have hwrong :
      (∫ x : ℝ, (pJoint 0 x / pX x) * (pJoint 0 x / ∫ z : ℝ, pJoint 0 z)) =
        (3 * Real.pi / 2) ^ (-(1 : ℝ) / 2) := by
    rw [hmarg]
    have hpt : ∀ x : ℝ,
        (pJoint 0 x / pX x) * (pJoint 0 x / (2 * Real.pi) ^ (-(1 : ℝ) / 2)) =
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.pi) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-(3 / 4 : ℝ) * x ^ 2) := fun x ↦ by
      dsimp only [pJoint, pX]
      have h0 : -((0 : ℝ) ^ 2) / 2 = 0 := by ring
      rw [h0, Real.exp_zero, mul_one, sub_zero]
      have h4 : (4 * Real.pi) ^ (-(1 : ℝ) / 2) =
          (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
        rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
          Real.mul_rpow (by positivity) (by positivity)]
      have h2pi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) =
          (2 : ℝ) ^ (-(1 : ℝ) / 2) * (Real.pi) ^ (-(1 : ℝ) / 2) :=
        Real.mul_rpow (by positivity) hpi.le
      have hexp : Real.exp (-x ^ 2 / 2) / Real.exp (-x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) =
          Real.exp (-(3 / 4 : ℝ) * x ^ 2) := by
        rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
      have hc : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hc2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      calc ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              Real.exp (-x ^ 2 / 2)) /
            ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4))) *
            ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              Real.exp (-x ^ 2 / 2)) / (2 * Real.pi) ^ (-(1 : ℝ) / 2))
          = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) /
              (4 * Real.pi) ^ (-(1 : ℝ) / 2)) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (Real.exp (-x ^ 2 / 2) / Real.exp (-x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) := by
            field_simp [hc, (Real.exp_pos _).ne', (Real.rpow_pos_of_pos (by positivity) _).ne']
        _ = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.pi) ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(3 / 4 : ℝ) * x ^ 2) := by
            rw [hexp, h4, h2pi]; field_simp [hc2]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      hgauss_three_quarters, Real.sqrt_eq_rpow]
    have hpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.pi) ^ (-(1 : ℝ) / 2) *
        (4 * Real.pi / 3) ^ ((1 : ℝ) / 2) = (3 * Real.pi / 2) ^ (-(1 : ℝ) / 2) := by
      have hsq : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.pi) ^ (-(1 : ℝ) / 2) *
          (4 * Real.pi / 3) ^ ((1 : ℝ) / 2)) ^ 2 = ((3 * Real.pi / 2) ^ (-(1 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul hpi.le,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
        field_simp [hpi.ne']; ring
      have hL : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.pi) ^ (-(1 : ℝ) / 2) *
          (4 * Real.pi / 3) ^ ((1 : ℝ) / 2) := by positivity
      have hR : 0 ≤ (3 * Real.pi / 2) ^ (-(1 : ℝ) / 2) := by positivity
      nlinarith
    exact hpow
  have hneq : (3 * Real.pi / 2) ^ (-(1 : ℝ) / 2) ≠ (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hsq
    norm_num at hsq
    rw [Real.rpow_neg_one, Real.rpow_neg_one, _root_.inv_inj] at hsq
    linarith
  have hQ_val : emQSurrogate volume pJoint pX 0 0 =
      -(1 / 2 : ℝ) * Real.log Real.pi - 1 / 4 := by
    rw [emQSurrogate_def, hmarg]
    have hlog_ratio : ∀ x : ℝ, Real.log (pJoint 0 x / pX x) =
        -(1 / 2 : ℝ) * Real.log Real.pi - (1 / 4 : ℝ) * x ^ 2 := fun x ↦ by
      dsimp only [pJoint, pX]
      have h0 : -((0 : ℝ) ^ 2) / 2 = 0 := by ring
      rw [h0, Real.exp_zero, mul_one, sub_zero]
      have hr : (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2)) /
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4)) =
          Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        have h4 : (4 * Real.pi) ^ (-(1 : ℝ) / 2) =
            (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
          rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
            Real.mul_rpow (by positivity) (by positivity)]
        have h2pi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) =
            (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hpi.le
        have hexp : Real.exp (-x ^ 2 / 2) / Real.exp (-x ^ 2 / 4) =
            Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [← Real.exp_sub]; congr 1; ring
        have hc : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hc2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2)) /
              ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4))
            = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) /
                (4 * Real.pi) ^ (-(1 : ℝ) / 2)) *
                (Real.exp (-x ^ 2 / 2) / Real.exp (-x ^ 2 / 4)) := by
              field_simp [hc, (Real.exp_pos _).ne', (Real.rpow_pos_of_pos (by positivity) _).ne']
          _ = Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
              rw [hexp, h4, h2pi]; field_simp [hc2]
      rw [hr, Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hpi, Real.log_exp]
      ring
    have hq_eq : ∀ x : ℝ, pJoint 0 x / (2 * Real.pi) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := fun x ↦ by
      dsimp only [pJoint]
      have h0 : -((0 : ℝ) ^ 2) / 2 = 0 := by ring
      rw [h0, Real.exp_zero, mul_one, sub_zero,
        show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
      have hc : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [hc]
    have hpt : ∀ x : ℝ,
        (pJoint 0 x / (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * Real.log (pJoint 0 x / pX x) =
          (-(1 / 2 : ℝ) * Real.log Real.pi) *
            ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) -
          (1 / 4 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := fun x ↦ by
      rw [hq_eq x, hlog_ratio x]; ring
    have hint1 : Integrable (fun x : ℝ ↦
        (-(1 / 2 : ℝ) * Real.log Real.pi) *
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).const_mul _
    have hint2 : Integrable (fun x : ℝ ↦
        (1 / 4 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) volume := by
      have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
        simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 2)
      exact hsq_int.const_mul _
    have hmoment : ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = √(2 * Real.pi) := by
      have h1 := integral_sq_gaussianReal 0 (1 : NNReal)
      rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : NNReal) ≠ 0)] at h1
      have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ 2) =
          fun x ↦ (√(2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
        funext fun x ↦ by
          rw [congr_fun (gaussianPDFReal_def 0 (1 : NNReal)) x]
          simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
          rw [show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
          ring
      rw [hrew, integral_const_mul] at h1
      have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      simp only [NNReal.coe_one, zero_pow two_ne_zero, add_zero] at h1
      have hmul := congrArg (fun t : ℝ ↦ √(2 * Real.pi) * t) h1
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, mul_one] at hmul
      exact hmul
    have hprod1 : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √(2 * Real.pi) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul, hgauss_half, hmoment]
    calc -(1 / 2 : ℝ) * Real.log Real.pi * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * √(2 * Real.pi)) -
          1 / 4 * (2 * Real.pi) ^ (-(1 : ℝ) / 2) * √(2 * Real.pi)
        = -(1 / 2 : ℝ) * Real.log Real.pi * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * √(2 * Real.pi)) -
          1 / 4 * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * √(2 * Real.pi)) := by ring
      _ = -(1 / 2 : ℝ) * Real.log Real.pi - 1 / 4 := by rw [hprod1]; ring
  have hlt : Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) <
      -(1 / 2 : ℝ) * Real.log Real.pi - 1 / 4 := by
    rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hpi.ne']
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 := Real.log_lt_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h1
      linarith
    linarith
  refine ⟨hposJ, hposX, hmarg_X, hnormJ, hmarg, hwrong, ?_, ?_⟩
  · rw [hwrong, hmarg]; exact hneq
  · rw [hmarg, hQ_val]; exact hlt

/-- Discrete 2-state companion counterexample to `\eqref{Q1}` on `Bool × Bool` with counting
measure `Measure.count`: `P(Θ = b, X = b) = 3/8`, `P(Θ = b, X = !b) = 1/8`. -/
theorem erratum_eq_Q1_counterexample :
    let pJoint : Bool → Bool → ℝ := fun θ x ↦ if θ = x then 3 / 8 else 1 / 8
    let pX : Bool → ℝ := fun x ↦ ∑ η : Bool, pJoint η x
    (∀ θ x, 0 < pJoint θ x) ∧
      (∑ θ : Bool, ∑ x : Bool, pJoint θ x = 1) ∧
      (∑ x : Bool, (pJoint false x / pX x) *
          (pJoint false x / ∑ z : Bool, pJoint false z)) = 5 / 8 ∧
      (∑ x : Bool, pJoint false x) = 1 / 2 ∧
      (∑ x : Bool, (pJoint false x / pX x) *
          (pJoint false x / ∑ z : Bool, pJoint false z)) ≠
        ∑ x : Bool, pJoint false x ∧
      Real.log (∑ x : Bool, pJoint false x) < emQSurrogate Measure.count pJoint pX false false := by
  dsimp only
  set pJoint : Bool → Bool → ℝ := fun θ x ↦ if θ = x then 3 / 8 else 1 / 8
  set pX : Bool → ℝ := fun x ↦ ∑ η : Bool, pJoint η x
  have hpos : ∀ θ x, 0 < pJoint θ x := fun θ x ↦ by cases θ <;> cases x <;> norm_num [pJoint]
  have hsum1 : ∑ θ : Bool, ∑ x : Bool, pJoint θ x = 1 := by simp [pJoint]; norm_num
  have hwrong : (∑ x : Bool, (pJoint false x / pX x) *
      (pJoint false x / ∑ z : Bool, pJoint false z)) = 5 / 8 := by simp [pJoint, pX]; norm_num
  have hmarg : ∑ x : Bool, pJoint false x = 1 / 2 := by simp [pJoint]; norm_num
  have hQ_val : emQSurrogate Measure.count pJoint pX false false =
      (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) := by
    rw [emQSurrogate_def, integral_count, integral_count]
    simp only [Fintype.sum_bool, pJoint, pX, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    norm_num; ring
  have hlt : Real.log (1 / 2 : ℝ) <
      (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) := by
    have h1 := Real.log_lt_sub_one_of_pos (x := 2 / 3) (by norm_num) (by norm_num)
    have h2 := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    have ha : Real.log (2 / 3 : ℝ) = Real.log (1 / 2) - Real.log (3 / 4) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hb : Real.log (2 : ℝ) = Real.log (1 / 2) - Real.log (1 / 4) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  refine ⟨hpos, hsum1, hwrong, hmarg, ?_, ?_⟩
  · rw [hwrong, hmarg]; norm_num
  · rw [hmarg, hQ_val]; exact hlt

end Papers.arxiv_2505_08518
