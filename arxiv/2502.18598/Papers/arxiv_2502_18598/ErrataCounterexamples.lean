module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Bolun Xu, "Locational Energy
   Storage Bid Bounds for Facilitating Social Welfare Convergence", arXiv:2502.18598 (v3),
   https://arxiv.org/abs/2502.18598, DOI: https://doi.org/10.1109/TEMPR.2025.3579671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18598.BidSensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_18598.DispatchOptimality
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Density

/-!
# Counterexamples and Repaired Statements

This module formalizes genuine intended-domain counterexamples to three typographical or indexing
discrepancies in Ning Qi and Bolun Xu, *Locational Energy Storage Bid Bounds for Facilitating
Social Welfare Convergence* (`arXiv:2502.18598v3`), together with the repaired upper bound (see
`DispatchOptimality` for `counterexample_appendix1_kkt_eq9` and
`counterexample_appendix1_kkt_eq9_ramp`):

1. **Counterexample to Appendix A, eq. (14) (`counterexample_appendix1_eq15`, `CCOP.tex:930`)**:
   on a 2-bus, 1-line, 1-generator, 1-storage, 1-period DC-OPF power network (`PowerNetwork`) with
   non-trivial PTDF (`1/2` and `-1/2`), strictly convex quadratic generation cost
   $C(g) = g^2 + 10 g$, continuous symmetric unimodal uniform shock law
   $\xi \sim \mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$ with exact zero mean and unit variance, nodal
   netload $d_{1,0}(\omega) = 3 + \omega$ ($\mu = 3, \sigma = 1$), risk tolerance
   $\epsilon = 1/5 \in (1/6, 1/2]$, and exact $(1 - \epsilon)$-quantile
   $q = F^{-1}(1 - \epsilon) = \frac{3}{5}\sqrt{3}$ attaining
   $\mathbb{P}(d_{1,0} \le \mu + q\sigma) = 4/5 = 1 - \epsilon$, both the CED schedule/duals and
   every supported OED realization are primal-feasible, KKT-stationary, and globally optimal with
   nonnegative duals, yet $\mathbb{P}(\mathrm{LMP}_{m,t} \ge \widehat{\mathrm{LMP}}_{m,t}) = 1/5 <
   4/5 = 1 - \epsilon$.
2. **Repaired inequality (`repaired_appendix1_eq15`, `witness_repaired_appendix1_eq15`)**: with the
   inequality direction reversed to $\mathrm{LMP}_{m,t} \le \widehat{\mathrm{LMP}}_{m,t}$,
   convexity of marginal generator cost and $(1 - \epsilon)$-quantile netload dominance imply
   $\mathbb{P}(\mathrm{LMP}_{m,t} \le \widehat{\mathrm{LMP}}_{m,t}) \ge 1 - \epsilon$, which holds
   sharply with equality ($4/5 = 1 - \epsilon$) on the exact same continuous uniform network.
3. **Counterexample to multi-period Theorem 1, eqs. (6a)–(6b)
   (`counterexample_theorem_1_charge_eq6`, `CCOP.tex:426-434`)**: on a 2-bus, 1-line,
   1-generator, 1-storage, 4-period `PowerNetwork` driven by the same continuous symmetric unimodal
   shock law where storage is cleared to charge in both periods `0` and `2` ($T_{\mathrm{ch}} =
   \{0, 2\}$ with interior charge and SoC duals vanishing), an intervening binding lower SoC
   discharge period at `t = 1` strictly lowers $\hat{\theta}_{0,2} < \hat{\theta}_{0,0}$, so at the
   non-minimizing cleared charging period `t = 0`,
   $\mathbb{P}(B_{0,0}(\omega) \le (\min_{\tau \in T_{\mathrm{ch}}} \hat{\theta}_{0,\tau})\eta_0 -
   M_0) = 0 < 4/5 = 1 - \epsilon$.
4. **Counterexample to Appendix B.3, eq. (18) sign (`counterexample_appendix2_eq18`,
   `CCOP.tex:959`)**: for strictly convex quadratic cost $C(g) = g^2 + 10 g$, $\sigma = 1 > 0$,
   and the Table 1 symmetric unimodal quantile at $\epsilon = 1/5 \in (1/6, 1/2)$, the literal
   double-minus expression $-C''(g)\,\partial(F^{-1}(1 - \epsilon)\sigma)/\partial \epsilon$ equals
   $4\sqrt{3} > 0$, contradicting $\le 0$, whereas the true derivative
   $\partial \widehat{\mathrm{LMP}}/\partial \epsilon$ equals $-4\sqrt{3} < 0$.

## Main declarations

- `counterexample_appendix1_eq15`: disproof of the reversed probabilistic LMP inequality under all
  standing network, convexity, moment, quantile-coverage, primal-feasibility, and KKT conditions.
- `repaired_appendix1_eq15`: sharp repaired probabilistic LMP upper bound from convex marginal
  cost and quantile netload dominance.
- `witness_repaired_appendix1_eq15`: sharp verification of the repaired inequality with exact
  probability $1 - \epsilon = 4/5$ on the continuous symmetric unimodal witness network.
- `counterexample_theorem_1_charge_eq6`: disproof of the literal multi-period charge bid bound
  at a non-minimizing cleared charging period (`CCOP.tex:426-434`).
- `counterexample_appendix2_eq18`: disproof of the literal double-minus sign in Appendix B.3,
  eq. (18) (`CCOP.tex:959`).

## Source correspondence

- `CCOP.tex` (`arXiv:2502.18598v3`, Section IV-A, Theorem 1, eqs. (6a)–(6b), `CCOP.tex:426-434`).
- `CCOP.tex` (`arXiv:2502.18598v3`, Appendix A, eq. (14), `CCOP.tex:930`).
- `CCOP.tex` (`arXiv:2502.18598v3`, Appendix B.3, eq. (18), `CCOP.tex:959`).
-/

public section

namespace Papers.arxiv_2502_18598

open MeasureTheory ProbabilityTheory Set

/-- Concrete 2-bus, 1-line, 1-generator, 1-storage DC-OPF power network with strictly convex
quadratic generator cost $C(g) = g^2 + 10 g$ and non-trivial PTDF (`1/2` and `-1/2`). -/
private noncomputable def errataNetwork : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) where
  cost _ g := g ^ 2 + 10 * g
  genNode _ := 0
  gMin _ := 0
  gMax _ := 10
  rampDown _ := 10
  rampUp _ := 10
  gInit _ := 3
  reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 1 / 2 else -(1 / 2)
  fMax _ := 10
  storageNode _ := 0
  degCost _ := 1
  pMax _ := 2
  eMin _ := 0
  eMax _ := 10
  η _ := 1 / 2
  eInit _ := 0

/-- Continuous symmetric unimodal uniform density on $[-\sqrt{3}, \sqrt{3}]$ with mean $0$ and
exact variance $1$. -/
private noncomputable def errataDensity : ℝ → ℝ :=
  (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator fun _ ↦ 1 / (2 * Real.sqrt 3)

private noncomputable def errataMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (errataDensity x)

private lemma errataDensity_nonneg (x : ℝ) : 0 ≤ errataDensity x :=
  indicator_nonneg (fun _ _ ↦ by positivity) x

private lemma errataDensity_measurable : Measurable errataDensity :=
  measurable_const.indicator measurableSet_Icc

private lemma errataDensity_integrable : Integrable errataDensity volume :=
  (integrableOn_const (C := 1 / (2 * Real.sqrt 3)) (by simp)).integrable_indicator
    measurableSet_Icc

private lemma errataDensity_integral_eq_one : ∫ x, errataDensity x = 1 := by
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [errataDensity, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [ha.ne']
  norm_num

private instance instIsProbabilityMeasureErrataMeasure :
    IsProbabilityMeasure errataMeasure where
  measure_univ := by
    rw [errataMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable
        (Filter.Eventually.of_forall errataDensity_nonneg),
      errataDensity_integral_eq_one, ENNReal.ofReal_one]

private lemma errataDensity_isUnimodalAt_zero :
    PaperLib.ProbabilityTheory.IsUnimodalAt errataDensity 0 := by
  rw [PaperLib.ProbabilityTheory.isUnimodalAt_iff]
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · by_cases hx_mem : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · have hy_mem : y ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        ⟨hx_mem.1.trans hxy, (mem_Iic.mp hy).trans ha.le⟩
      simp [errataDensity, hx_mem, hy_mem]
    · have hx0 : errataDensity x = 0 := by simp [errataDensity, hx_mem]
      rw [hx0]
      exact errataDensity_nonneg y
  · by_cases hy_mem : y ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · have hx_mem : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        ⟨(neg_nonpos.mpr ha.le).trans (mem_Ici.mp hx), hxy.trans hy_mem.2⟩
      simp [errataDensity, hx_mem, hy_mem]
    · have hy0 : errataDensity y = 0 := by simp [errataDensity, hy_mem]
      rw [hy0]
      exact errataDensity_nonneg x

private lemma errataDensity_even : Function.Even errataDensity := by
  intro x
  have hmem : -x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ↔ x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
  · simp [errataDensity, hx, hmem.mpr hx]
  · have hnx : -x ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) := fun h ↦ hx (hmem.mp h)
    simp [errataDensity, hx, hnx]

private lemma errataMeasure_memLp_two : MemLp id 2 errataMeasure := by
  let a := Real.sqrt 3
  let c := 1 / (2 * a)
  have hsq_Ioc : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc (-a) a) volume :=
    ((continuous_pow 2).intervalIntegrable (-a) a).1
  have hsq_int : Integrable (fun x ↦ x ^ 2 * errataDensity x) volume := by
    have heq : (fun x ↦ x ^ 2 * errataDensity x) =
        (Icc (-a) a).indicator (fun x ↦ x ^ 2 * c) := by
      ext x; by_cases hx : x ∈ Icc (-a) a <;> simp [errataDensity, a, c, hx]
    rw [heq]
    have hsq_Icc : IntegrableOn (fun x ↦ x ^ 2 * c) (Icc (-a) a) volume :=
      (hsq_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm).mul_const c
    exact hsq_Icc.integrable_indicator measurableSet_Icc
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, errataMeasure,
    TauCeti.Probability.integrable_withDensity_ofReal_iff errataDensity_measurable.aemeasurable
      (Filter.Eventually.of_forall errataDensity_nonneg)]
  simpa only [id_eq, smul_eq_mul, mul_comm] using hsq_int

private lemma errataMeasure_mean_zero : ∫ x, x ∂errataMeasure = 0 := by
  rw [errataMeasure, TauCeti.Probability.integral_withDensity_ofReal
    errataDensity_measurable.aemeasurable (Filter.Eventually.of_forall errataDensity_nonneg)]
  exact MeasureTheory.integral_eq_zero_of_odd fun x ↦ by
    simp only [smul_eq_mul, errataDensity_even x]; ring

private lemma errataMeasure_variance_one : variance id errataMeasure = 1 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : a ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let c := 1 / (2 * a)
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, errataMeasure_mean_zero, sub_zero]
  rw [errataMeasure, TauCeti.Probability.integral_withDensity_ofReal
    errataDensity_measurable.aemeasurable (Filter.Eventually.of_forall errataDensity_nonneg)]
  have heq : (fun x ↦ errataDensity x • x ^ 2) =
      (Icc (-a) a).indicator (fun x ↦ x ^ 2 * c) := by
    ext x; by_cases hx : x ∈ Icc (-a) a <;> simp [errataDensity, a, c, hx, smul_eq_mul, mul_comm]
  have hIoc : ∫ x in Ioc (-a) a, x ^ 2 = (a ^ 3 - (-a) ^ 3) / 3 := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ x ∈ uIcc (-a) a, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
      simpa using (hasDerivAt_pow 3 x).div_const (3 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_pow 2).intervalIntegrable (-a) a)]
    ring
  rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    integral_mul_const, hIoc]
  have ha3 : a ^ 3 = 3 * a := by calc a ^ 3 = a ^ 2 * a := by ring
    _ = 3 * a := by rw [ha_sq]
  have hneg3 : (-a) ^ 3 = -(3 * a) := by linarith [show (-a) ^ 3 = -(a ^ 3) by ring]
  rw [ha3, hneg3]
  dsimp [c]
  field_simp [ha_pos.ne']
  norm_num

private def errataMean : Fin 2 → Fin 1 → ℝ := fun n _ ↦ if n = 0 then 0 else 3

private def errataStd : Fin 2 → Fin 1 → ℝ := fun n _ ↦ if n = 0 then 0 else 1

private def errataDemand (ω : ℝ) (n : Fin 2) (t : Fin 1) : ℝ :=
  errataMean n t + errataStd n t * ω

private noncomputable def errataEps : ℝ := 1 / 5

private noncomputable def errataInvCdf (u : ℝ) : ℝ :=
  symmetricUnimodalQuantileBound (1 - u)

private noncomputable def errataQuantile : ℝ := errataInvCdf (1 - errataEps)

private lemma errataQuantile_eq : errataQuantile = (3 / 5) * Real.sqrt 3 := by
  simp only [errataQuantile, errataInvCdf, sub_sub_cancel]
  rw [symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half
    (by norm_num [errataEps]) (by norm_num [errataEps])]
  norm_num [errataEps]
  ring

private lemma errataMeasure_real_support :
    errataMeasure.real (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 1 := by
  rw [errataMeasure, measureReal_def, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable.integrableOn
      (Filter.Eventually.of_forall errataDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg errataDensity_nonneg),
    ← integral_indicator measurableSet_Icc]
  have hInd : (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator errataDensity = errataDensity := by
    ext x; by_cases hx : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) <;> simp [errataDensity, hx]
  rw [hInd, errataDensity_integral_eq_one]

private lemma errataMeasure_real_Iic_quantile :
    errataMeasure.real (Iic errataQuantile) = 4 / 5 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hq : errataQuantile = (3 / 5) * a := errataQuantile_eq
  have hq_ge : -a ≤ errataQuantile := by rw [hq]; linarith
  have hq_le : errataQuantile ≤ a := by rw [hq]; linarith
  rw [errataMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable.integrableOn
      (Filter.Eventually.of_forall errataDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg errataDensity_nonneg),
    ← integral_indicator measurableSet_Iic]
  have hInd : (Iic errataQuantile).indicator errataDensity =
      (Icc (-a) errataQuantile).indicator (fun _ ↦ 1 / (2 * a)) := by
    ext x
    by_cases hxt : x ≤ errataQuantile
    · by_cases hxa : -a ≤ x
      · have h1 : x ∈ Icc (-a) a := ⟨hxa, hxt.trans hq_le⟩
        have h2 : x ∈ Icc (-a) errataQuantile := ⟨hxa, hxt⟩
        simp [errataDensity, a, hxt, h1, h2]
      · have h1 : x ∉ Icc (-a) a := fun h ↦ hxa h.1
        have h2 : x ∉ Icc (-a) errataQuantile := fun h ↦ hxa h.1
        simp [errataDensity, a, hxt, h1, h2]
    · have h2 : x ∉ Icc (-a) errataQuantile := fun h ↦ hxt h.2
      simp [hxt, h2]
  rw [hInd, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hq_ge, smul_eq_mul, hq]
  field_simp [ha_pos.ne']
  ring

private lemma errataMeasure_real_Ici_quantile :
    errataMeasure.real (Ici errataQuantile) = 1 / 5 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hq : errataQuantile = (3 / 5) * a := errataQuantile_eq
  have hq_ge : -a ≤ errataQuantile := by rw [hq]; linarith
  have hq_le : errataQuantile ≤ a := by rw [hq]; linarith
  rw [errataMeasure, measureReal_def, withDensity_apply _ measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal errataDensity_integrable.integrableOn
      (Filter.Eventually.of_forall errataDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg errataDensity_nonneg),
    ← integral_indicator measurableSet_Ici]
  have hInd : (Ici errataQuantile).indicator errataDensity =
      (Icc errataQuantile a).indicator (fun _ ↦ 1 / (2 * a)) := by
    ext x
    by_cases hxt : errataQuantile ≤ x
    · by_cases hxa : x ≤ a
      · have h1 : x ∈ Icc (-a) a := ⟨hq_ge.trans hxt, hxa⟩
        have h2 : x ∈ Icc errataQuantile a := ⟨hxt, hxa⟩
        simp [errataDensity, a, mem_Ici.mpr hxt, h1, h2]
      · have h1 : x ∉ Icc (-a) a := fun h ↦ hxa h.2
        have h2 : x ∉ Icc errataQuantile a := fun h ↦ hxa h.2
        simp [errataDensity, a, mem_Ici.mpr hxt, h1, h2]
    · have h1 : x ∉ Ici errataQuantile := hxt
      have h2 : x ∉ Icc errataQuantile a := fun h ↦ hxt h.1
      simp [h1, h2]
  rw [hInd, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hq_le, smul_eq_mul, hq]
  field_simp [ha_pos.ne']
  ring

private def errataScheduleOfDemand (dVal : ℝ) : OEDSchedule (Fin 1) (Fin 1) 1 where
  g _ _ := dVal
  r _ _ := 1
  p _ _ := 0
  b _ _ := 0
  e _ _ := 0

private noncomputable def errataDualsOfDemand (dVal : ℝ) :
    CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1 where
  lam _ := 2 * dVal + 10
  omegaUnder _ _ := 0
  omegaOver _ _ := 0
  nuUnder _ _ := 0
  nuOver _ _ := 0
  kappaUnder _ _ := 0
  kappaOver _ _ := 0
  alphaUnder _ _ := (6 * dVal + 35) / 4
  alphaOver _ _ := 0
  betaUnder _ _ := 0
  betaOver _ _ := 0
  iotaUnder _ _ := (2 * dVal + 9) / 2
  iotaOver _ _ := 0
  theta _ _ := (2 * dVal + 9) / 2

private lemma deriv_errataCost (g : ℝ) : deriv (errataNetwork.cost 0) g = 2 * g + 10 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * g) g := by simpa using hasDerivAt_pow 2 g
  have h2 : HasDerivAt (fun x : ℝ ↦ 10 * x) 10 g := by
    simpa using (hasDerivAt_id g).const_mul (10 : ℝ)
  exact (h1.add h2).deriv

private lemma errataCost_diff : Differentiable ℝ (errataNetwork.cost 0) := by
  have hFun : errataNetwork.cost 0 = fun x : ℝ ↦ x ^ 2 + 10 * x := by
    ext x; simp [errataNetwork]
  rw [hFun]; fun_prop

private lemma errataCost_convex : ConvexOn ℝ univ (errataNetwork.cost 0) := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ errataCost_diff x) fun x y hxy ↦ ?_
  rw [deriv_errataCost, deriv_errataCost]; linarith

private lemma errataDuals_isNonneg {dVal : ℝ} (hd : 0 ≤ dVal) :
    (errataDualsOfDemand dVal).IsDualNonneg where
  lam_nonneg _ := by dsimp [errataDualsOfDemand]; linarith
  omegaUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  omegaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  nuUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  nuOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  kappaUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  kappaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  alphaUnder_nonneg _ _ := by dsimp [errataDualsOfDemand]; linarith
  alphaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  betaUnder_nonneg _ _ := by norm_num [errataDualsOfDemand]
  betaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]
  iotaUnder_nonneg _ _ := by dsimp [errataDualsOfDemand]; linarith
  iotaOver_nonneg _ _ := by norm_num [errataDualsOfDemand]

private lemma errataDuals_isKKTStationary (dVal : ℝ) :
    IsKKTStationary errataNetwork (errataScheduleOfDemand dVal) (errataDualsOfDemand dVal) where
  genDifferentiable _ t := errataCost_diff ((errataScheduleOfDemand dVal).g 0 t)
  genStationarity i t := by
    fin_cases i; fin_cases t
    simp only [Fin.zero_eta]
    rw [deriv_errataCost]
    simp [errataNetwork, errataScheduleOfDemand, errataDualsOfDemand,
      nextKappaUnder_def, nextKappaOver_def]
  chargeStationarity s t := by
    fin_cases s; fin_cases t
    simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataDualsOfDemand]
    ring
  dischargeStationarity s t := by
    fin_cases s; fin_cases t
    simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataDualsOfDemand]
    ring
  socStationarity s t := by
    fin_cases s; fin_cases t
    simp [nextTheta_def, errataDualsOfDemand]

private lemma errataSchedule_isOEDFeasible {ω : ℝ}
    (hω : ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)) :
    IsOEDFeasible errataNetwork (errataDemand ω) (errataScheduleOfDemand (3 + ω)) := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3lo : -2 ≤ -Real.sqrt 3 := by linarith
  have hlo : 1 ≤ 3 + ω := by linarith [hω.1]
  have hhi : 3 + ω ≤ 5 := by linarith [hω.2]
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ ?_,
    fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · fin_cases t
    simp only [isPowerBalancedAt_iff, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    dsimp [errataDemand, errataMean, errataStd, errataScheduleOfDemand]
    ring
  · fin_cases l; fin_cases t
    simp only [isLineFlowFeasibleAt_iff, nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
    dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
    constructor <;> linarith
  · fin_cases i; fin_cases t
    simp only [isGenWithinBoundsAt_iff]
    dsimp [errataNetwork, errataScheduleOfDemand]
    constructor <;> linarith
  · fin_cases t
    simp only [isReserveAdequateAt_iff, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
    linarith
  · fin_cases i; fin_cases t
    simp only [isGenRampFeasibleAt_iff, prevGen_def]
    dsimp [errataNetwork, errataScheduleOfDemand]
    constructor <;> linarith
  · fin_cases s; fin_cases t
    simp [isStoragePowerFeasibleAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isComplementaryAt_iff, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCWithinBoundsAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCBalancedAt_iff, prevSoC_def, errataNetwork, errataScheduleOfDemand]

private lemma errataScheduleCED_isReformulatedFeasible :
    IsCEDReformulatedFeasible errataNetwork errataMean errataStd errataInvCdf errataEps
      (errataScheduleOfDemand (3 + errataQuantile)) := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ errataInvCdf (1 - errataEps) := by
    change 0 ≤ errataQuantile; rw [errataQuantile_eq]; positivity
  have hq2 : errataInvCdf (1 - errataEps) ≤ 2 := by
    change errataQuantile ≤ 2; rw [errataQuantile_eq]; linarith
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ ?_,
    fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · fin_cases t
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    linarith
  · fin_cases l; fin_cases t
    simp only [nodalInjection_apply, Set.indicator, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    constructor <;> linarith
  · fin_cases i; fin_cases t
    simp only [isGenWithinBoundsAt_iff]
    dsimp [errataNetwork, errataScheduleOfDemand, errataQuantile]
    constructor <;> linarith
  · fin_cases t
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [errataNetwork, errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    linarith
  · fin_cases i; fin_cases t
    simp only [isGenRampFeasibleAt_iff, prevGen_def]
    dsimp [errataNetwork, errataScheduleOfDemand, errataQuantile]
    constructor <;> linarith
  · fin_cases s; fin_cases t
    simp [isStoragePowerFeasibleAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isComplementaryAt_iff, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCWithinBoundsAt_iff, errataNetwork, errataScheduleOfDemand]
  · fin_cases s; fin_cases t
    simp [isSoCBalancedAt_iff, prevSoC_def, errataNetwork, errataScheduleOfDemand]

private lemma errataScheduleCED_isCEDFeasible :
    IsCEDFeasible errataMeasure errataNetwork errataDemand errataEps
      (errataScheduleOfDemand (3 + errataQuantile)) := by
  have hRef := errataScheduleCED_isReformulatedFeasible
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ errataQuantile := by
    rw [errataQuantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)
  have hq2 : errataQuantile ≤ 2 := by rw [errataQuantile_eq]; linarith
  have hEps : (1 : ℝ) - errataEps = 4 / 5 := by norm_num [errataEps]
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, hRef.genBounds, fun t ↦ ?_, hRef.genRamp,
    hRef.storagePower, hRef.complementarity, hRef.socBounds, hRef.socDynamics⟩
  · fin_cases t
    rw [isChancePowerBalancedAt_iff, hEps]
    have hSub : Iic errataQuantile ⊆ {ω : ℝ | ∑ n : Fin 2, errataDemand ω n 0 ≤
        (∑ i : Fin 1, (errataScheduleOfDemand (3 + errataQuantile)).g i 0) +
          ∑ s : Fin 1, ((errataScheduleOfDemand (3 + errataQuantile)).p s 0 -
            (errataScheduleOfDemand (3 + errataQuantile)).b s 0)} := by
      intro ω hω
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      dsimp [errataDemand, errataMean, errataStd, errataScheduleOfDemand]
      linarith [mem_Iic.mp hω]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rwa [errataMeasure_real_Iic_quantile] at hGe
  · fin_cases l; fin_cases t
    rw [isChanceLineFlowFeasibleAt_iff, hEps]
    have hSub : Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {ω : ℝ |
        |∑ n : Fin 2, errataNetwork.ptdf 0 n *
          nodalInjection errataNetwork (errataDemand ω)
            (errataScheduleOfDemand (3 + errataQuantile)).g
            (errataScheduleOfDemand (3 + errataQuantile)).p
            (errataScheduleOfDemand (3 + errataQuantile)).b n 0| ≤
        errataNetwork.fMax 0} := by
      intro ω hω
      simp only [mem_ofPred_eq, nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
      dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
      constructor <;> linarith [hω.1, hω.2]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rw [errataMeasure_real_support] at hGe
    exact (by norm_num : (4 : ℝ) / 5 ≤ 1).trans hGe
  · fin_cases t
    rw [isChanceReserveAdequateAt_iff, hEps]
    have hSub : Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {ω : ℝ |
        errataNetwork.reserveRatio * ∑ n : Fin 2, errataDemand ω n 0 ≤
          ∑ i : Fin 1, (errataScheduleOfDemand (3 + errataQuantile)).r i 0} := by
      intro ω hω
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      dsimp [errataNetwork, errataDemand, errataMean, errataStd, errataScheduleOfDemand]
      linarith [hω.2]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rw [errataMeasure_real_support] at hGe
    exact (by norm_num : (4 : ℝ) / 5 ≤ 1).trans hGe

private lemma errataDuals_isOEDCS (dVal : ℝ) :
    IsOEDComplementarySlackness errataNetwork (fun n _ ↦ if n = 1 then dVal else 0)
      (errataScheduleOfDemand dVal) (errataDualsOfDemand dVal) where
  omegaUnder_cs _ _ := by simp [errataDualsOfDemand]
  omegaOver_cs _ _ := by simp [errataDualsOfDemand]
  nuUnder_cs _ _ := by simp [errataDualsOfDemand]
  nuOver_cs _ _ := by simp [errataDualsOfDemand]
  kappaUnder_cs _ _ := by simp [errataDualsOfDemand]
  kappaOver_cs _ _ := by simp [errataDualsOfDemand]
  alphaUnder_cs _ _ := by simp [errataScheduleOfDemand]
  alphaOver_cs _ _ := by simp [errataDualsOfDemand]
  betaUnder_cs _ _ := by simp [errataDualsOfDemand]
  betaOver_cs _ _ := by simp [errataDualsOfDemand]
  iotaUnder_cs _ _ := by simp [errataNetwork, errataScheduleOfDemand]
  iotaOver_cs _ _ := by simp [errataDualsOfDemand]

private lemma errataDuals_isCEDCS :
    IsCEDRefComplementarySlackness errataNetwork errataMean errataStd errataInvCdf errataEps
      (errataScheduleOfDemand (3 + errataQuantile))
      (errataDualsOfDemand (3 + errataQuantile)) where
  lam_cs t := by
    fin_cases t
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      errataMean, errataStd, errataScheduleOfDemand, errataQuantile]
    rw [show errataInvCdf (1 - errataEps) = errataQuantile from rfl]
    simp
  omegaUnder_cs _ _ := by simp [errataDualsOfDemand]
  omegaOver_cs _ _ := by simp [errataDualsOfDemand]
  nuUnder_cs i t := (errataDuals_isOEDCS _).nuUnder_cs i t
  nuOver_cs i t := (errataDuals_isOEDCS _).nuOver_cs i t
  kappaUnder_cs i t := (errataDuals_isOEDCS _).kappaUnder_cs i t
  kappaOver_cs i t := (errataDuals_isOEDCS _).kappaOver_cs i t
  alphaUnder_cs s t := (errataDuals_isOEDCS _).alphaUnder_cs s t
  alphaOver_cs s t := (errataDuals_isOEDCS _).alphaOver_cs s t
  betaUnder_cs s t := (errataDuals_isOEDCS _).betaUnder_cs s t
  betaOver_cs s t := (errataDuals_isOEDCS _).betaOver_cs s t
  iotaUnder_cs s t := (errataDuals_isOEDCS _).iotaUnder_cs s t
  iotaOver_cs s t := (errataDuals_isOEDCS _).iotaOver_cs s t

private lemma errata_riskAwareLmp_eq (dVal : ℝ) :
    riskAwareLmp errataNetwork (errataDualsOfDemand dVal) 0 0 = 2 * dVal + 10 := by
  simp [riskAwareLmp_apply, errataDualsOfDemand]

private lemma errata_lmp_eq (dVal : ℝ) :
    lmp errataNetwork (errataDualsOfDemand dVal).toOEDDuals 0 0 = 2 * dVal + 10 := by
  rw [lmp_toOEDDuals, errata_riskAwareLmp_eq]

/-- **Counterexample refuting Appendix A, eq. (14)**: on a 2-bus, 1-line,
1-generator, 1-storage, 1-period DC-OPF network (`PowerNetwork`) with non-trivial PTDF, strictly
convex quadratic cost $C(g) = g^2 + 10 g$, continuous symmetric unimodal shock density $g$ on
`ℝ` ($\mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$) with exact mean $0$ and exact variance $1$,
uncertain netload $d_{1,0}(\omega) = 3 + \omega$ ($\mu_{1,0} = 3$, $\sigma_{1,0} = 1$), risk
tolerance $\epsilon = 1/5 \in (0, 1)$, and exact $(1 - \epsilon)$-quantile
$q = \mathrm{symmetricUnimodalQuantileBound}(\epsilon) = \frac{3}{5}\sqrt{3}$ attaining
$\mathbb{P}(d_{1,0} \le \mu_{1,0} + q \sigma_{1,0}) = 4/5 = 1 - \epsilon$, both the CED solution
and every supported OED realization are primal-feasible, KKT-stationary, and complementary-slack
with nonnegative duals, yet $\mathbb{P}(\mathrm{LMP}_{m,t} \ge \widehat{\mathrm{LMP}}_{m,t}) =
1/5 < 4/5 = 1 - \epsilon$. -/
theorem counterexample_appendix1_eq15 :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (g : ℝ → ℝ)
      (d : ℝ → Fin 2 → Fin 1 → ℝ)
      (μ σ : Fin 2 → Fin 1 → ℝ)
      (invCdf : ℝ → ℝ)
      (ε : ℝ)
      (schedOED : ℝ → OEDSchedule (Fin 1) (Fin 1) 1)
      (dualsOED : ℝ → CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1)
      (schedCED : OEDSchedule (Fin 1) (Fin 1) 1)
      (dualsCED : CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1),
      let P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
      IsProbabilityMeasure P ∧
      PaperLib.ProbabilityTheory.IsUnimodalAt g 0 ∧
      Function.Even g ∧
      MemLp id 2 P ∧
      (∫ x, x ∂P = 0) ∧
      variance id P = 1 ∧
      0 < ε ∧ ε < 1 ∧
      net.ptdf 0 0 ≠ net.ptdf 0 1 ∧
      (∀ x y : ℝ, x ≠ y → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        net.cost 0 (α * x + β * y) < α * net.cost 0 x + β * net.cost 0 y) ∧
      (∀ ω n t, d ω n t = μ n t + σ n t * ω) ∧
      σ 1 0 = Real.sqrt (variance id P) ∧
      invCdf (1 - ε) = symmetricUnimodalQuantileBound ε ∧
      P.real {ω | d ω 1 0 ≤ μ 1 0 + invCdf (1 - ε) * σ 1 0} = 1 - ε ∧
      P.real (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 1 ∧
      (∀ ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3),
        IsOEDFeasible net (d ω) (schedOED ω) ∧
        (dualsOED ω).IsDualNonneg ∧
        IsKKTStationary net (schedOED ω) (dualsOED ω) ∧
        IsOEDComplementarySlackness net (d ω) (schedOED ω) (dualsOED ω) ∧
        (∀ sched', IsOEDFeasible net (d ω) sched' →
          oedObjective net (schedOED ω) ≤ oedObjective net sched')) ∧
      IsCEDReformulatedFeasible net μ σ invCdf ε schedCED ∧
      IsCEDFeasible P net d ε schedCED ∧
      dualsCED.IsDualNonneg ∧
      IsKKTStationary net schedCED dualsCED ∧
      IsCEDRefComplementarySlackness net μ σ invCdf ε schedCED dualsCED ∧
      (∀ sched', IsCEDReformulatedFeasible net μ σ invCdf ε sched' →
        oedObjective net schedCED ≤ oedObjective net sched') ∧
      P.real {ω | riskAwareLmp net dualsCED (net.storageNode 0) 0 ≤
        lmp net (dualsOED ω).toOEDDuals (net.storageNode 0) 0} < 1 - ε := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3lo : -2 ≤ -Real.sqrt 3 := by linarith
  have hq0 : 0 ≤ errataQuantile := by
    rw [errataQuantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)
  refine ⟨errataNetwork, errataDensity, errataDemand, errataMean, errataStd, errataInvCdf,
    errataEps, fun ω ↦ errataScheduleOfDemand (3 + ω), fun ω ↦ errataDualsOfDemand (3 + ω),
    errataScheduleOfDemand (3 + errataQuantile), errataDualsOfDemand (3 + errataQuantile),
    instIsProbabilityMeasureErrataMeasure, errataDensity_isUnimodalAt_zero, errataDensity_even,
    errataMeasure_memLp_two, errataMeasure_mean_zero, errataMeasure_variance_one,
    by norm_num [errataEps], by norm_num [errataEps], by norm_num [errataNetwork],
    ?_, fun _ _ _ ↦ rfl, ?_, ?_, ?_, errataMeasure_real_support, ?_,
    errataScheduleCED_isReformulatedFeasible, errataScheduleCED_isCEDFeasible,
    errataDuals_isNonneg (by linarith), errataDuals_isKKTStationary _, errataDuals_isCEDCS,
    ?_, ?_⟩
  · intro x y hxy α β hα hβ hSum
    have hSq : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    obtain rfl : β = 1 - α := by linarith
    dsimp [errataNetwork]
    have hId : α * (x ^ 2 + 10 * x) + (1 - α) * (y ^ 2 + 10 * y) -
        ((α * x + (1 - α) * y) ^ 2 + 10 * (α * x + (1 - α) * y)) =
        α * (1 - α) * (x - y) ^ 2 := by ring
    linarith
  · change errataStd 1 0 = Real.sqrt (variance id errataMeasure)
    rw [errataMeasure_variance_one, Real.sqrt_one]; rfl
  · simp [errataInvCdf]
  · have hSet : {ω : ℝ | errataDemand ω 1 0 ≤
        errataMean 1 0 + errataInvCdf (1 - errataEps) * errataStd 1 0} = Iic errataQuantile := by
      ext ω
      simp only [mem_ofPred_eq, mem_Iic]
      dsimp [errataDemand, errataMean, errataStd, errataQuantile]
      constructor <;> intro h <;> linarith
    change errataMeasure.real _ = 1 - errataEps
    rw [hSet, errataMeasure_real_Iic_quantile]
    norm_num [errataEps]
  · intro ω hω
    have hd : errataDemand ω = fun n _ ↦ if n = 1 then 3 + ω else 0 := by
      funext n _; fin_cases n <;> simp [errataDemand, errataMean, errataStd]
    have hOedCS : IsOEDComplementarySlackness errataNetwork (errataDemand ω)
        (errataScheduleOfDemand (3 + ω)) (errataDualsOfDemand (3 + ω)) := by
      rw [hd]; exact errataDuals_isOEDCS (3 + ω)
    refine ⟨errataSchedule_isOEDFeasible hω, errataDuals_isNonneg (by linarith [hω.1]),
      errataDuals_isKKTStationary (3 + ω), hOedCS, fun sched' hFeas' ↦
        (errataDuals_isKKTStationary (3 + ω)).oedObjective_le_of_isOEDFeasible
          (fun _ ↦ by norm_num [errataNetwork]) (fun i ↦ by fin_cases i; exact errataCost_convex)
          (fun i _ ↦ by fin_cases i; exact (errataCost_diff _))
          (errataSchedule_isOEDFeasible hω) (errataDuals_isNonneg (by linarith [hω.1])) hOedCS
          (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'⟩
  · intro sched' hFeas'
    have hKKT := errataDuals_isKKTStationary (3 + errataQuantile)
    exact hKKT.oedObjective_le_of_isCEDReformulatedFeasible
      (fun _ ↦ by norm_num [errataNetwork]) (fun i ↦ by fin_cases i; exact errataCost_convex)
      (fun i _ ↦ by fin_cases i; exact (errataCost_diff _))
      errataScheduleCED_isReformulatedFeasible (errataDuals_isNonneg (by linarith))
      errataDuals_isCEDCS (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'
  · have hSet : {ω : ℝ |
        riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile))
          (errataNetwork.storageNode 0) 0 ≤
        lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals
          (errataNetwork.storageNode 0) 0} = Ici errataQuantile := by
      ext ω
      change riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile)) 0 0 ≤
          lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals 0 0 ↔ errataQuantile ≤ ω
      rw [errata_riskAwareLmp_eq, errata_lmp_eq]
      constructor <;> intro h <;> linarith
    change errataMeasure.real _ < 1 - errataEps
    rw [hSet, errataMeasure_real_Ici_quantile]
    norm_num [errataEps]

/-- Sharp repaired probabilistic LMP bound (see also `prob_lmpOED_le_riskAwareLmp` on full
`PowerNetwork` KKT solutions): when a marginal generator's cost function $C$ is differentiable and
convex on `ℝ`, congestion differential satisfies $c_{\mathrm{OED}}(\omega) \le c_{\mathrm{CED}}$
whenever total realized netload is bounded by the quantile netload $D(\omega) \le D^+$, and
$\mathbb{P}(D(\omega) \le D^+) \ge 1 - \epsilon$, the realized LMP is bounded above by the
risk-aware LMP with probability at least $1 - \epsilon$:
$\mathbb{P}(\mathrm{LMP}(\omega) \le \widehat{\mathrm{LMP}}) \ge 1 - \epsilon$. -/
theorem repaired_appendix1_eq15 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    {C : ℝ → ℝ} (hConv : ConvexOn ℝ univ C) (hDiff : Differentiable ℝ C)
    {D : Ω → ℝ} {DPlus gOffset : ℝ} {cOED : Ω → ℝ} {cCED ε : ℝ}
    (hQuantile : 1 - ε ≤ P.real {ω | D ω ≤ DPlus})
    (hCong : ∀ ω, D ω ≤ DPlus → cOED ω ≤ cCED) :
    1 - ε ≤ P.real {ω | deriv C (gOffset + D ω) + cOED ω ≤ deriv C (gOffset + DPlus) + cCED} := by
  refine hQuantile.trans (measureReal_mono fun ω hω ↦ ?_)
  exact add_le_add (ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x)
    (mem_univ _) (mem_univ _) (add_le_add_right hω gOffset)) (hCong ω hω)

/-- Sharp verification of the repaired probabilistic LMP upper bound on the continuous symmetric
unimodal counterexample network: $\mathbb{P}(\mathrm{LMP}_{m,t}(\omega) \le
\widehat{\mathrm{LMP}}_{m,t}) = 4/5 = 1 - \epsilon$ holds with exact equality. -/
theorem witness_repaired_appendix1_eq15 :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (g : ℝ → ℝ)
      (dualsOED : ℝ → CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1)
      (dualsCED : CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 1)
      (ε : ℝ),
      let P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
      IsProbabilityMeasure P ∧ PaperLib.ProbabilityTheory.IsUnimodalAt g 0 ∧ Function.Even g ∧
      0 < ε ∧ ε < 1 ∧
      P.real {ω | lmp net (dualsOED ω).toOEDDuals (net.storageNode 0) 0 ≤
        riskAwareLmp net dualsCED (net.storageNode 0) 0} = 1 - ε ∧
      1 - ε ≤ P.real {ω | lmp net (dualsOED ω).toOEDDuals (net.storageNode 0) 0 ≤
        riskAwareLmp net dualsCED (net.storageNode 0) 0} := by
  refine ⟨errataNetwork, errataDensity, fun ω ↦ errataDualsOfDemand (3 + ω),
    errataDualsOfDemand (3 + errataQuantile), errataEps,
    instIsProbabilityMeasureErrataMeasure, errataDensity_isUnimodalAt_zero, errataDensity_even,
    by norm_num [errataEps], by norm_num [errataEps], ?_, ?_⟩
  · have hSet : {ω : ℝ |
        lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals
          (errataNetwork.storageNode 0) 0 ≤
        riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile))
          (errataNetwork.storageNode 0) 0} = Iic errataQuantile := by
      ext ω
      change lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals 0 0 ≤
          riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile)) 0 0 ↔
        ω ≤ errataQuantile
      rw [errata_lmp_eq, errata_riskAwareLmp_eq]
      constructor <;> intro h <;> linarith
    change errataMeasure.real _ = 1 - errataEps
    rw [hSet, errataMeasure_real_Iic_quantile]
    norm_num [errataEps]
  · have hSet : {ω : ℝ |
        lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals
          (errataNetwork.storageNode 0) 0 ≤
        riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile))
          (errataNetwork.storageNode 0) 0} = Iic errataQuantile := by
      ext ω
      change lmp errataNetwork (errataDualsOfDemand (3 + ω)).toOEDDuals 0 0 ≤
          riskAwareLmp errataNetwork (errataDualsOfDemand (3 + errataQuantile)) 0 0 ↔
        ω ≤ errataQuantile
      rw [errata_lmp_eq, errata_riskAwareLmp_eq]
      constructor <;> intro h <;> linarith
    change 1 - errataEps ≤ errataMeasure.real _
    rw [hSet, errataMeasure_real_Iic_quantile]
    norm_num [errataEps]

/-! ### Counterexample to Multi-Period Theorem 1 Charge Bid Bound (Eqs. (6a)–(6b)) -/

private noncomputable def chargeErrNet : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1) where
  cost _ g := g ^ 2
  genNode _ := 0
  gMin _ := 0
  gMax _ := 50
  rampDown _ := 50
  rampUp _ := 50
  gInit _ := 5
  reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 1 / 2 else -(1 / 2)
  fMax _ := 50
  storageNode _ := 0
  degCost _ := 1
  pMax _ := 10
  eMin _ := 0
  eMax _ := 10
  η _ := 1 / 2
  eInit _ := 0

private lemma deriv_chargeErrCost (g : ℝ) : deriv (chargeErrNet.cost 0) g = 2 * g := by
  simp [chargeErrNet]

private lemma chargeErrCost_diff : Differentiable ℝ (chargeErrNet.cost 0) := by
  have hFun : chargeErrNet.cost 0 = fun x : ℝ ↦ x ^ 2 := by ext x; simp [chargeErrNet]
  rw [hFun]; fun_prop

private lemma chargeErrCost_convex : ConvexOn ℝ univ (chargeErrNet.cost 0) := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ chargeErrCost_diff x) fun x y hxy ↦ ?_
  rw [deriv_chargeErrCost, deriv_chargeErrCost]; linarith

private noncomputable def chargeErrMean : Fin 2 → Fin 4 → ℝ
  | 0, _ => 0
  | 1, 0 => 3
  | 1, 1 => 23
  | 1, 2 => 1
  | 1, 3 => 15

private noncomputable def chargeErrStd : Fin 2 → Fin 4 → ℝ
  | 0, _ => 0
  | 1, 0 => 1 / 10
  | 1, 1 => 2 / 5
  | 1, 2 => 7 / 40
  | 1, 3 => 7 / 10

private noncomputable def chargeErrDemand (z : ℝ) (n : Fin 2) (t : Fin 4) : ℝ :=
  chargeErrMean n t + chargeErrStd n t * z

private noncomputable def chargeErrSched (z : ℝ) : OEDSchedule (Fin 1) (Fin 1) 4 where
  g _ t := match t with
    | 0 => 5 + (1 / 10) * z
    | 1 => 45 / 2 + (2 / 5) * z
    | 2 => 3 + (7 / 40) * z
    | 3 => 29 / 2 + (7 / 10) * z
  r _ _ := 4
  p _ t := if t = 1 ∨ t = 3 then 1 / 2 else 0
  b _ t := if t = 0 ∨ t = 2 then 2 else 0
  e _ t := if t = 0 ∨ t = 2 then 1 else 0

private noncomputable def chargeErrDuals (z : ℝ) :
    CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 4 where
  lam t := match t with
    | 0 => 10 + (1 / 5) * z
    | 1 => 45 + (4 / 5) * z
    | 2 => 6 + (7 / 20) * z
    | 3 => 29 + (7 / 5) * z
  omegaUnder _ _ := 0
  omegaOver _ _ := 0
  nuUnder _ _ := 0
  nuOver _ _ := 0
  kappaUnder _ _ := 0
  kappaOver _ _ := 0
  alphaUnder _ t := match t with
    | 0 => 0
    | 1 => 35 + (3 / 5) * z
    | 2 => 0
    | 3 => 23 + (21 / 20) * z
  alphaOver _ _ := 0
  betaUnder _ t := match t with
    | 0 => 35 + (3 / 5) * z
    | 1 => 0
    | 2 => 23 + (21 / 20) * z
    | 3 => 0
  betaOver _ _ := 0
  iotaUnder _ t := match t with
    | 0 => 0
    | 1 => 8 - (3 / 10) * z
    | 2 => 0
    | 3 => 14 + (7 / 10) * z
  iotaOver _ _ := 0
  theta _ t := if t = 0 ∨ t = 1 then 22 + (2 / 5) * z else 14 + (7 / 10) * z

private lemma chargeErrDuals_isNonneg {z : ℝ} (hzLo : -2 ≤ z) (hzHi : z ≤ 2) :
    (chargeErrDuals z).IsDualNonneg where
  lam_nonneg t := by fin_cases t <;> dsimp [chargeErrDuals] <;> linarith
  omegaUnder_nonneg _ _ := by norm_num [chargeErrDuals]
  omegaOver_nonneg _ _ := by norm_num [chargeErrDuals]
  nuUnder_nonneg _ _ := by norm_num [chargeErrDuals]
  nuOver_nonneg _ _ := by norm_num [chargeErrDuals]
  kappaUnder_nonneg _ _ := by norm_num [chargeErrDuals]
  kappaOver_nonneg _ _ := by norm_num [chargeErrDuals]
  alphaUnder_nonneg s t := by
    fin_cases s; fin_cases t <;> dsimp [chargeErrDuals] <;> linarith
  alphaOver_nonneg _ _ := by norm_num [chargeErrDuals]
  betaUnder_nonneg s t := by
    fin_cases s; fin_cases t <;> dsimp [chargeErrDuals] <;> linarith
  betaOver_nonneg _ _ := by norm_num [chargeErrDuals]
  iotaUnder_nonneg s t := by
    fin_cases s; fin_cases t <;> dsimp [chargeErrDuals] <;> linarith
  iotaOver_nonneg _ _ := by norm_num [chargeErrDuals]

private lemma chargeErrDuals_isKKTStationary (z : ℝ) :
    IsKKTStationary chargeErrNet (chargeErrSched z) (chargeErrDuals z) where
  genDifferentiable _ t := chargeErrCost_diff ((chargeErrSched z).g 0 t)
  genStationarity i t := by
    fin_cases i; fin_cases t <;>
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [deriv_chargeErrCost]
        dsimp [chargeErrNet, chargeErrSched, chargeErrDuals]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero,
          mul_zero, add_zero, nextKappaUnder_def, nextKappaOver_def]
        norm_num; ring
  chargeStationarity s t := by
    fin_cases s; fin_cases t <;>
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        dsimp [chargeErrNet, chargeErrDuals]
        norm_num; ring
  dischargeStationarity s t := by
    fin_cases s; fin_cases t <;>
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        dsimp [chargeErrNet, chargeErrDuals]
        norm_num; ring
  socStationarity s t := by
    fin_cases s; fin_cases t <;>
      · simp only [nextTheta_def]
        dsimp [chargeErrDuals]
        ring

private lemma chargeErrSched_isOEDFeasible {z : ℝ} (hzLo : -2 ≤ z) (hzHi : z ≤ 2) :
    IsOEDFeasible chargeErrNet (chargeErrDemand z) (chargeErrSched z) where
  powerBalance t := by
    fin_cases t <;>
      · simp only [isPowerBalancedAt_iff, Fin.sum_univ_two, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        dsimp [chargeErrDemand, chargeErrMean, chargeErrStd, chargeErrSched]
        norm_num; ring
  lineFlow l t := by
    fin_cases l; fin_cases t <;>
      · simp only [isLineFlowFeasibleAt_iff, nodalInjection_apply, Set.indicator,
          Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
        dsimp [chargeErrNet, chargeErrDemand, chargeErrMean, chargeErrStd, chargeErrSched]
        norm_num; constructor <;> linarith
  genBounds i t := by
    fin_cases i; fin_cases t <;>
      · simp only [isGenWithinBoundsAt_iff]
        dsimp [chargeErrNet, chargeErrSched]
        constructor <;> linarith
  reserve t := by
    fin_cases t <;>
      · simp only [isReserveAdequateAt_iff, Fin.sum_univ_two, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        dsimp [chargeErrNet, chargeErrDemand, chargeErrMean, chargeErrStd, chargeErrSched]
        norm_num; linarith
  genRamp i t := by
    fin_cases i; fin_cases t <;>
      · simp only [isGenRampFeasibleAt_iff, prevGen_def]
        dsimp [chargeErrNet, chargeErrSched]
        constructor <;> linarith
  storagePower s t := by
    fin_cases s; fin_cases t <;>
      · simp only [isStoragePowerFeasibleAt_iff]
        dsimp [chargeErrNet, chargeErrSched]
        norm_num
  complementarity s t := by
    fin_cases s; fin_cases t <;>
      · simp only [isComplementaryAt_iff]
        dsimp [chargeErrSched]
        norm_num
  socBounds s t := by
    fin_cases s; fin_cases t <;>
      · simp only [isSoCWithinBoundsAt_iff]
        dsimp [chargeErrNet, chargeErrSched]
        norm_num
  socDynamics s t := by
    fin_cases s; fin_cases t <;>
      · simp only [isSoCBalancedAt_iff, prevSoC_def]
        dsimp [chargeErrNet, chargeErrSched]
        norm_num

private lemma chargeErrSchedCED_isReformulatedFeasible :
    IsCEDReformulatedFeasible chargeErrNet chargeErrMean chargeErrStd errataInvCdf errataEps
      (chargeErrSched errataQuantile) := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ errataQuantile := by rw [errataQuantile_eq]; positivity
  have hq2 : errataQuantile ≤ 2 := by rw [errataQuantile_eq]; linarith
  have hq0' : 0 ≤ errataInvCdf (1 - errataEps) := hq0
  have hq2' : errataInvCdf (1 - errataEps) ≤ 2 := hq2
  have hOED := chargeErrSched_isOEDFeasible (z := errataQuantile) (by linarith) hq2
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, hOED.genBounds, fun t ↦ ?_, hOED.genRamp,
    hOED.storagePower, hOED.complementarity, hOED.socBounds, hOED.socDynamics⟩
  · fin_cases t <;>
      · simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        dsimp [chargeErrMean, chargeErrStd, chargeErrSched, errataQuantile]
        norm_num; linarith
  · fin_cases l; fin_cases t <;>
      · simp only [nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        dsimp [chargeErrNet, chargeErrMean, chargeErrStd, chargeErrSched, errataQuantile]
        norm_num; constructor <;> linarith
  · fin_cases t <;>
      · simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        dsimp [chargeErrNet, chargeErrMean, chargeErrStd, chargeErrSched, errataQuantile]
        norm_num; linarith

private lemma chargeErrSchedCED_isCEDFeasible :
    IsCEDFeasible errataMeasure chargeErrNet chargeErrDemand errataEps
      (chargeErrSched errataQuantile) := by
  have hRef := chargeErrSchedCED_isReformulatedFeasible
  have hEps : (1 : ℝ) - errataEps = 4 / 5 := by norm_num [errataEps]
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, hRef.genBounds, fun t ↦ ?_, hRef.genRamp,
    hRef.storagePower, hRef.complementarity, hRef.socBounds, hRef.socDynamics⟩
  · rw [isChancePowerBalancedAt_iff, hEps]
    have hSub : Iic errataQuantile ⊆ {ω : ℝ | ∑ n : Fin 2, chargeErrDemand ω n t ≤
        (∑ i : Fin 1, (chargeErrSched errataQuantile).g i t) +
          ∑ s : Fin 1, ((chargeErrSched errataQuantile).p s t -
            (chargeErrSched errataQuantile).b s t)} := by
      intro ω hω
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      fin_cases t <;>
        · dsimp [chargeErrDemand, chargeErrMean, chargeErrStd, chargeErrSched]
          norm_num; linarith [mem_Iic.mp hω]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rwa [errataMeasure_real_Iic_quantile] at hGe
  · fin_cases l
    rw [isChanceLineFlowFeasibleAt_iff, hEps]
    have hSub : Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {ω : ℝ |
        |∑ n : Fin 2, chargeErrNet.ptdf 0 n *
          nodalInjection chargeErrNet (chargeErrDemand ω)
            (chargeErrSched errataQuantile).g (chargeErrSched errataQuantile).p
            (chargeErrSched errataQuantile).b n t| ≤ chargeErrNet.fMax 0} := by
      intro ω hω
      have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hq : errataQuantile ≤ 2 := by rw [errataQuantile_eq]; linarith
      have hq0 : 0 ≤ errataQuantile := by
        rw [errataQuantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)
      simp only [mem_ofPred_eq, nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
      fin_cases t <;>
        · dsimp [chargeErrNet, chargeErrDemand, chargeErrMean, chargeErrStd, chargeErrSched]
          norm_num; constructor <;> linarith [hω.1, hω.2]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rw [errataMeasure_real_support] at hGe
    exact (by norm_num : (4 : ℝ) / 5 ≤ 1).trans hGe
  · rw [isChanceReserveAdequateAt_iff, hEps]
    have hSub : Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {ω : ℝ |
        chargeErrNet.reserveRatio * ∑ n : Fin 2, chargeErrDemand ω n t ≤
          ∑ i : Fin 1, (chargeErrSched errataQuantile).r i t} := by
      intro ω hω
      have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      fin_cases t <;>
        · dsimp [chargeErrNet, chargeErrDemand, chargeErrMean, chargeErrStd, chargeErrSched]
          norm_num; linarith [hω.2]
    have hGe := measureReal_mono hSub (measure_ne_top errataMeasure _)
    rw [errataMeasure_real_support] at hGe
    exact (by norm_num : (4 : ℝ) / 5 ≤ 1).trans hGe

private lemma chargeErrDuals_isOEDCS (z : ℝ) :
    IsOEDComplementarySlackness chargeErrNet (chargeErrDemand z)
      (chargeErrSched z) (chargeErrDuals z) where
  omegaUnder_cs _ _ := by simp [chargeErrDuals]
  omegaOver_cs _ _ := by simp [chargeErrDuals]
  nuUnder_cs _ _ := by simp [chargeErrDuals]
  nuOver_cs _ _ := by simp [chargeErrDuals]
  kappaUnder_cs _ _ := by simp [chargeErrDuals]
  kappaOver_cs _ _ := by simp [chargeErrDuals]
  alphaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [chargeErrSched, chargeErrDuals]
  alphaOver_cs _ _ := by simp [chargeErrDuals]
  betaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [chargeErrSched, chargeErrDuals]
  betaOver_cs _ _ := by simp [chargeErrDuals]
  iotaUnder_cs s t := by
    fin_cases s; fin_cases t <;> simp [chargeErrNet, chargeErrSched, chargeErrDuals]
  iotaOver_cs _ _ := by simp [chargeErrDuals]

private lemma chargeErrDuals_isCEDCS :
    IsCEDRefComplementarySlackness chargeErrNet chargeErrMean chargeErrStd errataInvCdf errataEps
      (chargeErrSched errataQuantile) (chargeErrDuals errataQuantile) where
  lam_cs t := by
    fin_cases t <;>
      · refine mul_eq_zero.mpr (Or.inr ?_)
        simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          chargeErrMean, chargeErrStd, chargeErrSched,
          show errataInvCdf (1 - errataEps) = errataQuantile from rfl]
        norm_num; ring
  omegaUnder_cs _ _ := by simp [chargeErrDuals]
  omegaOver_cs _ _ := by simp [chargeErrDuals]
  nuUnder_cs i t := (chargeErrDuals_isOEDCS _).nuUnder_cs i t
  nuOver_cs i t := (chargeErrDuals_isOEDCS _).nuOver_cs i t
  kappaUnder_cs i t := (chargeErrDuals_isOEDCS _).kappaUnder_cs i t
  kappaOver_cs i t := (chargeErrDuals_isOEDCS _).kappaOver_cs i t
  alphaUnder_cs s t := (chargeErrDuals_isOEDCS _).alphaUnder_cs s t
  alphaOver_cs s t := (chargeErrDuals_isOEDCS _).alphaOver_cs s t
  betaUnder_cs s t := (chargeErrDuals_isOEDCS _).betaUnder_cs s t
  betaOver_cs s t := (chargeErrDuals_isOEDCS _).betaOver_cs s t
  iotaUnder_cs s t := (chargeErrDuals_isOEDCS _).iotaUnder_cs s t
  iotaOver_cs s t := (chargeErrDuals_isOEDCS _).iotaOver_cs s t

/-- **Counterexample refuting the literal multi-period charge bound in Theorem 1, eqs. (6a)–(6b)
(`CCOP.tex:426-434`)**: on a 2-bus, 1-line, 1-generator, 1-storage, 4-period DC-OPF network with
strictly convex quadratic generation cost $C(g) = g^2$, non-trivial PTDF (`1/2` and `-1/2`),
continuous symmetric unimodal shock law $\xi \sim \mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$, and
risk tolerance $\epsilon = 1/5$, storage is cleared to charge with strictly positive charge energy
and vanishing charge/SoC multipliers at both `t = 0` and `t = 2` ($T_{\mathrm{ch}} = \{0, 2\}$),
both CED and all supported OED realizations are primal-feasible, KKT-stationary, and
complementary-slack with nonnegative duals, yet at the non-minimizing cleared charging period
`t = 0`, $\mathbb{P}\bigl(B_{0,0}(\omega) \le (\min_{\tau \in T_{\mathrm{ch}}}
\hat{\theta}_{0,\tau}) \eta_0 - M_0\bigr) = 0 < 4/5 = 1 - \epsilon$. -/
theorem counterexample_theorem_1_charge_eq6 :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 1))
      (g : ℝ → ℝ)
      (d : ℝ → Fin 2 → Fin 4 → ℝ)
      (μ σ : Fin 2 → Fin 4 → ℝ)
      (invCdf : ℝ → ℝ)
      (ε : ℝ)
      (schedOED : ℝ → OEDSchedule (Fin 1) (Fin 1) 4)
      (dualsOED : ℝ → CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 4)
      (schedCED : OEDSchedule (Fin 1) (Fin 1) 4)
      (dualsCED : CEDDuals (Fin 1) (Fin 1) (Fin 2) (Fin 1) 4)
      (T_ch : Finset (Fin 4)) (hT : T_ch.Nonempty),
      let P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
      IsProbabilityMeasure P ∧
      PaperLib.ProbabilityTheory.IsUnimodalAt g 0 ∧
      Function.Even g ∧
      0 < ε ∧ ε < 1 ∧
      net.ptdf 0 0 ≠ net.ptdf 0 1 ∧
      (∀ x y : ℝ, x ≠ y → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        net.cost 0 (α * x + β * y) < α * net.cost 0 x + β * net.cost 0 y) ∧
      (∀ ω n t, d ω n t = μ n t + σ n t * ω) ∧
      invCdf (1 - ε) = symmetricUnimodalQuantileBound ε ∧
      P.real (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 1 ∧
      (∀ ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3),
        IsOEDFeasible net (d ω) (schedOED ω) ∧
        (dualsOED ω).IsDualNonneg ∧
        IsKKTStationary net (schedOED ω) (dualsOED ω) ∧
        IsOEDComplementarySlackness net (d ω) (schedOED ω) (dualsOED ω) ∧
        (∀ sched', IsOEDFeasible net (d ω) sched' →
          oedObjective net (schedOED ω) ≤ oedObjective net sched')) ∧
      IsCEDReformulatedFeasible net μ σ invCdf ε schedCED ∧
      IsCEDFeasible P net d ε schedCED ∧
      dualsCED.IsDualNonneg ∧
      IsKKTStationary net schedCED dualsCED ∧
      IsCEDRefComplementarySlackness net μ σ invCdf ε schedCED dualsCED ∧
      (∀ sched', IsCEDReformulatedFeasible net μ σ invCdf ε sched' →
        oedObjective net schedCED ≤ oedObjective net sched') ∧
      ((0 : Fin 4) ∈ T_ch) ∧
      (∀ τ : Fin 4, τ ∈ T_ch ↔ 0 < schedCED.b 0 τ) ∧
      (∀ ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3), ∀ τ : Fin 4, τ ∈ T_ch ↔ 0 < (schedOED ω).b 0 τ) ∧
      (∀ τ ∈ T_ch, 0 < schedCED.b 0 τ ∧
        dualsCED.alphaUnder 0 τ = 0 ∧ dualsCED.alphaOver 0 τ = 0 ∧
        dualsCED.iotaUnder 0 τ = 0 ∧ dualsCED.iotaOver 0 τ = 0) ∧
      (∀ ω ∈ Icc (-Real.sqrt 3) (Real.sqrt 3), ∀ τ ∈ T_ch,
        0 < (schedOED ω).b 0 τ ∧
        (dualsOED ω).alphaUnder 0 τ = 0 ∧ (dualsOED ω).alphaOver 0 τ = 0 ∧
        (dualsOED ω).iotaUnder 0 τ = 0 ∧ (dualsOED ω).iotaOver 0 τ = 0) ∧
      P.real {ω |
        hindsightChargeCost (net.degCost 0) (net.η 0) ((dualsOED ω).theta 0 0) ≤
          chargeBidBound (net.degCost 0) (net.η 0)
            (T_ch.inf' hT (fun τ ↦ dualsCED.theta 0 τ))} < 1 - ε := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ errataQuantile := by
    rw [errataQuantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)
  have hq2 : errataQuantile ≤ 2 := by rw [errataQuantile_eq]; linarith
  let T_ch : Finset (Fin 4) := {0, 2}
  have hT : T_ch.Nonempty := ⟨0, by simp [T_ch]⟩
  refine ⟨chargeErrNet, errataDensity, chargeErrDemand, chargeErrMean, chargeErrStd, errataInvCdf,
    errataEps, chargeErrSched, chargeErrDuals, chargeErrSched errataQuantile,
    chargeErrDuals errataQuantile, T_ch, hT,
    instIsProbabilityMeasureErrataMeasure, errataDensity_isUnimodalAt_zero, errataDensity_even,
    by norm_num [errataEps], by norm_num [errataEps], by norm_num [chargeErrNet],
    ?_, fun _ _ _ ↦ rfl, by simp [errataInvCdf], errataMeasure_real_support, ?_,
    chargeErrSchedCED_isReformulatedFeasible, chargeErrSchedCED_isCEDFeasible,
    chargeErrDuals_isNonneg (by linarith) hq2, chargeErrDuals_isKKTStationary _,
    chargeErrDuals_isCEDCS, ?_, by simp [T_ch], ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy α β hα hβ hSum
    have hSq : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    obtain rfl : β = 1 - α := by linarith
    dsimp [chargeErrNet]
    have hId : α * x ^ 2 + (1 - α) * y ^ 2 - (α * x + (1 - α) * y) ^ 2 =
        α * (1 - α) * (x - y) ^ 2 := by ring
    linarith
  · intro ω hω
    exact ⟨chargeErrSched_isOEDFeasible (by linarith [hω.1]) (by linarith [hω.2]),
      chargeErrDuals_isNonneg (by linarith [hω.1]) (by linarith [hω.2]),
      chargeErrDuals_isKKTStationary ω, chargeErrDuals_isOEDCS ω, fun sched' hFeas' ↦
        (chargeErrDuals_isKKTStationary ω).oedObjective_le_of_isOEDFeasible
          (fun _ ↦ by norm_num [chargeErrNet]) (fun i ↦ by fin_cases i; exact chargeErrCost_convex)
          (fun i _ ↦ by fin_cases i; exact (chargeErrCost_diff _))
          (chargeErrSched_isOEDFeasible (by linarith [hω.1]) (by linarith [hω.2]))
          (chargeErrDuals_isNonneg (by linarith [hω.1]) (by linarith [hω.2]))
          (chargeErrDuals_isOEDCS ω) (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'⟩
  · intro sched' hFeas'
    have hKKT := chargeErrDuals_isKKTStationary errataQuantile
    exact hKKT.oedObjective_le_of_isCEDReformulatedFeasible
      (fun _ ↦ by norm_num [chargeErrNet]) (fun i ↦ by fin_cases i; exact chargeErrCost_convex)
      (fun i _ ↦ by fin_cases i; exact (chargeErrCost_diff _))
      chargeErrSchedCED_isReformulatedFeasible (chargeErrDuals_isNonneg (by linarith) hq2)
      chargeErrDuals_isCEDCS (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'
  · intro τ
    fin_cases τ <;> simp [T_ch, chargeErrSched]
  · intro ω _ τ
    fin_cases τ <;> simp [T_ch, chargeErrSched]
  · intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ2
    · norm_num [chargeErrSched, chargeErrDuals]
    · rw [Finset.mem_singleton.mp hτ2]; norm_num [chargeErrSched, chargeErrDuals]
  · intro ω _ τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ2
    · norm_num [chargeErrSched, chargeErrDuals]
    · rw [Finset.mem_singleton.mp hτ2]; norm_num [chargeErrSched, chargeErrDuals]
  · have hInf : T_ch.inf' hT (fun τ ↦ (chargeErrDuals errataQuantile).theta 0 τ) =
        14 + (7 / 10) * errataQuantile := by
      have h20 : (chargeErrDuals errataQuantile).theta 0 2 ≤
          (chargeErrDuals errataQuantile).theta 0 0 := by
        dsimp [chargeErrDuals]; norm_num; linarith
      have hLe : T_ch.inf' hT (fun τ ↦ (chargeErrDuals errataQuantile).theta 0 τ) ≤
          (chargeErrDuals errataQuantile).theta 0 2 :=
        Finset.inf'_le _ (by simp [T_ch])
      have hGe : (chargeErrDuals errataQuantile).theta 0 2 ≤
          T_ch.inf' hT (fun τ ↦ (chargeErrDuals errataQuantile).theta 0 τ) := by
        refine Finset.le_inf' hT _ fun τ hτ ↦ ?_
        rcases Finset.mem_insert.mp hτ with rfl | hτ2
        · exact h20
        · rw [Finset.mem_singleton.mp hτ2]
      have hEq : (chargeErrDuals errataQuantile).theta 0 2 = 14 + (7 / 10) * errataQuantile := by
        simp [chargeErrDuals]
      linarith
    have hDisjoint : {ω : ℝ |
        hindsightChargeCost (chargeErrNet.degCost 0) (chargeErrNet.η 0)
          ((chargeErrDuals ω).theta 0 0) ≤
        chargeBidBound (chargeErrNet.degCost 0) (chargeErrNet.η 0)
          (T_ch.inf' hT (fun τ ↦ (chargeErrDuals errataQuantile).theta 0 τ))} ⊆
        (Icc (-Real.sqrt 3) (Real.sqrt 3))ᶜ := by
      intro ω hω hSupp
      rw [hInf] at hω
      simp only [mem_ofPred_eq, hindsightChargeCost_apply, chargeBidBound_apply] at hω
      dsimp [chargeErrNet, chargeErrDuals] at hω
      norm_num at hω
      linarith [hSupp.1]
    have hUniv : errataMeasure.real univ = 1 := by simp [measureReal_def]
    have hComp : errataMeasure.real (Icc (-Real.sqrt 3) (Real.sqrt 3))ᶜ = 0 := by
      rw [measureReal_compl measurableSet_Icc, hUniv, errataMeasure_real_support, sub_self]
    have hZero : errataMeasure.real {ω : ℝ |
        hindsightChargeCost (chargeErrNet.degCost 0) (chargeErrNet.η 0)
          ((chargeErrDuals ω).theta 0 0) ≤
        chargeBidBound (chargeErrNet.degCost 0) (chargeErrNet.η 0)
          (T_ch.inf' hT (fun τ ↦ (chargeErrDuals errataQuantile).theta 0 τ))} ≤ 0 := by
      simpa only [hComp] using measureReal_mono hDisjoint (measure_ne_top errataMeasure _)
    change errataMeasure.real _ < 1 - errataEps
    have hPos : (0 : ℝ) < 1 - errataEps := by norm_num [errataEps]
    exact hZero.trans_lt hPos

/-! ### Counterexample to Literal Sign in Appendix B.3, Eq. (18) (`CCOP.tex:959`) -/

/-- **Counterexample refuting the literal double-minus sign in Appendix B.3, eq. (18)
(`CCOP.tex:959`)**: for strictly convex quadratic cost $C(g) = g^2 + 10 g$, $\sigma = 1 > 0$,
and the Table 1 symmetric unimodal quantile $F^{-1}(u) = \mathrm{symmetricUnimodalQuantileBound}
(1 - u)$ at $\epsilon = 1/5 \in (1/6, 1/2)$, the literal expression printed in eq. (18),
$-C''(g)\,\partial(F^{-1}(1 - \epsilon)\sigma)/\partial \epsilon$, evaluates to
$4\sqrt{3} > 0$ (contradicting $\le 0$), whereas the exact chain-rule derivative of
$\widehat{\mathrm{LMP}}(\epsilon)$ (`hasDerivAt_riskAwareLmpOfEps`) evaluates to
$-4\sqrt{3} < 0$. -/
theorem counterexample_appendix2_eq18 :
    ∃ (C invCdf : ℝ → ℝ) (σ g0 cShift ε : ℝ),
      StrictConvexOn ℝ univ C ∧
      0 < σ ∧ 0 < ε ∧ ε < 1 ∧
      (∀ u ∈ Ioo (1 / 2 : ℝ) (5 / 6),
        invCdf u = ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u)) ∧
      0 < -deriv (deriv C) (g0 + σ * invCdf (1 - ε)) *
        deriv (fun e ↦ invCdf (1 - e) * σ) ε ∧
      deriv (riskAwareLmpOfEps C invCdf σ g0 cShift) ε < 0 := by
  let C : ℝ → ℝ := fun g ↦ g ^ 2 + 10 * g
  let invCdf : ℝ → ℝ := fun u ↦ ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u)
  have hDerivC : ∀ g, deriv C g = 2 * g + 10 := fun g ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * g) g := by simpa using hasDerivAt_pow 2 g
    have h2 : HasDerivAt (fun x : ℝ ↦ 10 * x) 10 g := by
      simpa using (hasDerivAt_id g).const_mul (10 : ℝ)
    exact (h1.add h2).deriv
  have hDeriv2C : ∀ g, HasDerivAt (deriv C) 2 g := fun g ↦ by
    rw [show deriv C = fun x : ℝ ↦ 2 * x + 10 from funext hDerivC]
    simpa using ((hasDerivAt_id g).const_mul (2 : ℝ)).add_const (10 : ℝ)
  have hInvEq : ∀ᶠ u in nhds (4 / 5 : ℝ),
      invCdf u = Real.sqrt 3 * (2 * u - 1) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 4 / 5)
      (by norm_num : (4 : ℝ) / 5 < 5 / 6)] with u hu
    dsimp only [invCdf]
    rw [symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half
      (by linarith [hu.2]) (by linarith [hu.1])]
    ring
  have hInvLin : HasDerivAt (fun u : ℝ ↦ Real.sqrt 3 * (2 * u - 1))
      (2 * Real.sqrt 3) (4 / 5) := by
    have hLin : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 (4 / 5) := by
      simpa using ((hasDerivAt_id (4 / 5 : ℝ)).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    simpa [mul_comm] using hLin.const_mul (Real.sqrt 3)
  have hQ : HasDerivAt invCdf (2 * Real.sqrt 3) (1 - (1 / 5 : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]
    exact hInvLin.congr_of_eventuallyEq hInvEq
  have hQEps : HasDerivAt (fun e : ℝ ↦ invCdf (1 - e) * 1) (-(2 * Real.sqrt 3)) (1 / 5) := by
    have hSub : HasDerivAt (fun e : ℝ ↦ 1 - e) (-1) (1 / 5) := by
      simpa using (hasDerivAt_id (1 / 5 : ℝ)).const_sub (1 : ℝ)
    have hComp : HasDerivAt (fun e : ℝ ↦ invCdf (1 - e)) (-(2 * Real.sqrt 3)) (1 / 5) := by
      simpa [Function.comp_def] using hQ.comp (1 / 5 : ℝ) hSub
    have hMul := hComp.mul_const (1 : ℝ)
    rw [mul_one] at hMul
    exact hMul
  have hLmp : HasDerivAt (riskAwareLmpOfEps C invCdf 1 4 0)
      (-deriv (deriv C) (4 + 1 * invCdf (1 - 1 / 5)) * (1 * (2 * Real.sqrt 3))) (1 / 5) := by
    refine hasDerivAt_riskAwareLmpOfEps ?_ hQ
    have h2 := hDeriv2C (4 + 1 * invCdf (1 - 1 / 5))
    rwa [h2.deriv]
  have hSqrtPos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨C, invCdf, 1, 4, 0, 1 / 5, ?_, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ rfl, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hSum ↦ ?_⟩
    have hSq : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    obtain rfl : β = 1 - α := by linarith
    simp only [C, smul_eq_mul]
    have hId : α * (x ^ 2 + 10 * x) + (1 - α) * (y ^ 2 + 10 * y) -
        ((α * x + (1 - α) * y) ^ 2 + 10 * (α * x + (1 - α) * y)) =
        α * (1 - α) * (x - y) ^ 2 := by ring
    linarith
  · rw [(hDeriv2C _).deriv, hQEps.deriv]
    nlinarith
  · rw [hLmp.deriv, (hDeriv2C _).deriv]
    nlinarith

end Papers.arxiv_2502_18598

end
