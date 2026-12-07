module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2506_12169.CoalescingDuality
public import Papers.arxiv_2506_12169.DegreeAsymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.InfinitePi

/-!
# Mean-Field Coalescence Theory and Kingman Exponential Series Law

This module formalizes the mean-field coalescence and consensus theory and the Kingman exponential
series and mixed-geometric ancestor count law from Section IV of Avena, Capannoli, Garlaschelli,
and Hazra, *Voter model on heterogeneous directed networks* (`arXiv:2506.12169v3`), under standard
Lean axioms.

## Main declarations

* `kingmanStepLaw`, `kingmanSeriesMeasure`, `shiftedGeometricMeasure`, `oliAncestorMeasure`,
  `oliAncestorPMF`, `oliJointMeasure`: exponential inter-coalescence laws
  $\mathrm{Exp}(\binom{k}{2})$ ($k \ge 2$), mixed-geometric initial-opinion ancestor count
  $K_u = U A + (1 - U) B$, almost-sure summability, and exact expectations
  $\mathbf{E}[\sum_{k > m} Z_k] = 2 / m$, $\mathbf{E}[\sum_{k \ge 2} Z_k] = 2$, and
  $\mathbf{E}[\sum_{k > K_u} Z_k] = 2 H(u)$.
* `pairMeetRate`, `pairMeetSurvival`, `expectedMeetingTimeFrom`, `stationaryMeetingTime`,
  `coalescenceSurvival`, `expectedCoalescenceTime`: absorbed product-walk meeting survival and
  stationary mean meeting time $m_\pi$, full coalescence survival and expected coalescence time,
  Poisson-equation characterizations, and duality dominance $\mathbf{E}_u[\tau^u_{\mathrm{cons}}]
  \le \mathbf{E}[\tau_{\mathrm{coal}}]$.
* `HasReversibleMeanFieldMixing`, `HasDirectedMeanFieldMixing`: reversible and non-reversible
  mean-field fast-mixing conditions, with implied vanishing of $\pi_{\max}$ and $\pi_\Delta$.

## Source correspondence

* Section IV (`\label{sec: MFtheory: Coalescence}`, lines 1278--1366): coalescence time
  $\tau_{\mathrm{coal}}$, stationary mean meeting time $m_\pi$, Kingman exponential series
  $(Z_k)_{k \ge 2}$, mean-field conditions, mixed-geometric ancestor count $K_u$, and mean
  identity $\mathbf{E}[\sum_{k > K_u} Z_k] = 2 H(u)$ underlying
  $\mathbf{E}[\tau^u_{\mathrm{cons}}] \sim 2 H(u) m_\pi$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

namespace Papers.arxiv_2506_12169

/-! ### Section 1: Kingman Coalescent Exponential Series and Mixed-Geometric Ancestor Law -/

private theorem ae_nonneg_expMeasure (r : ℝ) :
    ∀ᵐ x ∂ProbabilityTheory.expMeasure r, 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 by ext x; simp,
    ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl

private theorem lintegral_ofReal_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal x ∂ProbabilityTheory.expMeasure r = ENNReal.ofReal (1 / r) := by
  have hm1 : Measurable (ProbabilityTheory.gammaPDF 1 r) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hm2 : Measurable (ProbabilityTheory.gammaPDF 2 r) :=
    (ProbabilityTheory.measurable_gammaPDFReal 2 r).ennreal_ofReal
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume hm1 ENNReal.measurable_ofReal]
  have hpt : ∀ x : ℝ, ProbabilityTheory.gammaPDF 1 r x * ENNReal.ofReal x =
      ENNReal.ofReal (1 / r) * ProbabilityTheory.gammaPDF 2 r x := fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx, ProbabilityTheory.gammaPDF_of_nonneg hx]
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.Gamma_one, hG2, Real.rpow_one, show (2 : ℝ) - 1 = 1 by ring,
        show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      field_simp [hr.ne']
    · push Not at hx
      rw [ProbabilityTheory.gammaPDF_of_neg (a := 1) hx,
        ProbabilityTheory.gammaPDF_of_neg (a := 2) hx,
        ENNReal.ofReal_of_nonpos hx.le, mul_zero, mul_zero]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt, lintegral_const_mul _ hm2,
    ProbabilityTheory.lintegral_gammaPDF_eq_one two_pos hr, mul_one]

/-- Integrability of `x ↦ x` under `ProbabilityTheory.expMeasure r` for `0 < r`. -/
theorem integrable_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure r) := by
  have hlt : ∫⁻ x, ENNReal.ofReal x ∂ProbabilityTheory.expMeasure r ≠ ⊤ := by
    rw [lintegral_ofReal_expMeasure hr]; exact ENNReal.ofReal_ne_top
  refine (integrable_toReal_of_lintegral_ne_top ENNReal.measurable_ofReal.aemeasurable hlt).congr ?_
  filter_upwards [ae_nonneg_expMeasure r] with x hx using ENNReal.toReal_ofReal hx

/-- Exact mean $\int x\,\mathrm{d}\mathrm{Exp}(r)(x) = 1 / r$ for `0 < r`. -/
theorem integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂ProbabilityTheory.expMeasure r = 1 / r := by
  have hlt : ∫⁻ x, ENNReal.ofReal x ∂ProbabilityTheory.expMeasure r < ⊤ := by
    rw [lintegral_ofReal_expMeasure hr]; exact ENNReal.ofReal_lt_top
  have hae : (fun x : ℝ ↦ x) =ᵐ[ProbabilityTheory.expMeasure r]
      fun x : ℝ ↦ (ENNReal.ofReal x).toReal := by
    filter_upwards [ae_nonneg_expMeasure r] with x hx using (ENNReal.toReal_ofReal hx).symm
  rw [integral_congr_ae hae, integral_toReal ENNReal.measurable_ofReal.aemeasurable
    (ae_lt_top ENNReal.measurable_ofReal hlt.ne), lintegral_ofReal_expMeasure hr,
    ENNReal.toReal_ofReal (by positivity)]

private theorem cast_choose_two_eq (k : ℕ) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rcases k with _ | k
  · simp
  · have h2 : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, add_tsub_cancel_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast : (2 : ℝ) * (Nat.choose (k + 1) 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast h2
    push_cast at hcast ⊢; linarith

private theorem choose_two_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    0 < (Nat.choose k 2 : ℝ) := by
  rw [cast_choose_two_eq]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  positivity

/-- Exact mean of $\mathrm{Exp}(\binom{k}{2})$ for $k \ge 2$:
$\int x\,\mathrm{d}\mathrm{Exp}(\binom{k}{2})(x) = 1 / \binom{k}{2}$. -/
theorem integral_expMeasure_choose_two {k : ℕ} (hk : 2 ≤ k) :
    ∫ x, x ∂ProbabilityTheory.expMeasure (Nat.choose k 2 : ℝ) = 1 / (Nat.choose k 2 : ℝ) :=
  integral_id_expMeasure (choose_two_pos_of_two_le hk)

/-- Rationalized mean $\int x\,\mathrm{d}\mathrm{Exp}(\binom{k}{2})(x) = \frac{2}{k(k - 1)}$
for $k \ge 2$. -/
theorem integral_expMeasure_choose_two_eq_div {k : ℕ} (hk : 2 ≤ k) :
    ∫ x, x ∂ProbabilityTheory.expMeasure (Nat.choose k 2 : ℝ) =
      2 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  rw [integral_expMeasure_choose_two hk, cast_choose_two_eq]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  field_simp [(by linarith : (k : ℝ) ≠ 0), (by linarith : (k : ℝ) - 1 ≠ 0)]

/-- Telescoping tail summation identity $\sum_{k > m} \frac{1}{\binom{k}{2}} = \frac{2}{m}$
for every $m \ge 1$. -/
theorem hasSum_one_div_choose_two_of_lt {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ if m < k then (1 / (Nat.choose k 2 : ℝ)) else 0) (2 / (m : ℝ)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by split_ifs <;> positivity) _).mpr ?_
  have hpart : ∀ d : ℕ, (∑ k ∈ Finset.range (m + 1 + d),
      if m < k then (1 / (Nat.choose k 2 : ℝ)) else 0) =
      2 / (m : ℝ) - 2 / ((m + d : ℕ) : ℝ) := fun d ↦ by
    induction d with
    | zero =>
      simp only [Nat.add_zero, sub_self]
      exact Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun hmk ↦ absurd (Finset.mem_range.mp hk) (by omega)
    | succ d ih =>
      rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, Finset.sum_range_succ, ih,
        ite_eq_left (by omega : m < m + 1 + d), cast_choose_two_eq]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      push_cast
      rw [show (m : ℝ) + 1 + (d : ℝ) - 1 = (m : ℝ) + (d : ℝ) by ring]
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + (d : ℝ) ≠ 0),
        (by positivity : (m : ℝ) + ((d : ℝ) + 1) ≠ 0)]; ring
  have hinv : Tendsto (fun N : ℕ ↦ 2 / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp
      (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine (by simpa using tendsto_const_nhds.sub hinv :
      Tendsto (fun N : ℕ ↦ 2 / (m : ℝ) - 2 / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 (2 / (m : ℝ)))).congr' ?_
  filter_upwards [Ici_mem_atTop (m + 1)] with N (hN : m + 1 ≤ N)
  have hEq := hpart (N - (m + 1))
  rw [show m + 1 + (N - (m + 1)) = N by omega, show m + (N - (m + 1)) = N - 1 by omega] at hEq
  exact hEq.symm

/-- Full Kingman coalescent mean identity: $\sum_{k \ge 2} \frac{1}{\binom{k}{2}} = 2$. -/
theorem hasSum_one_div_choose_two :
    HasSum (fun k : ℕ ↦ if 2 ≤ k then (1 / (Nat.choose k 2 : ℝ)) else 0) 2 := by
  simpa [show ∀ k : ℕ, (1 < k) ↔ (2 ≤ k) from fun k ↦ by omega] using
    hasSum_one_div_choose_two_of_lt (m := 1) le_rfl

/-- Law of the $k$-th Kingman coalescent holding time $Z_k \sim \mathrm{Exp}(\binom{k}{2})$ for
$k \ge 2$ (totalized as $\delta_0$ for $k < 2$ so every coordinate is a probability measure). -/
def kingmanStepLaw (k : ℕ) : Measure ℝ :=
  if 2 ≤ k then ProbabilityTheory.expMeasure (Nat.choose k 2 : ℝ) else Measure.dirac 0

theorem kingmanStepLaw_def (k : ℕ) :
    kingmanStepLaw k =
      if 2 ≤ k then ProbabilityTheory.expMeasure (Nat.choose k 2 : ℝ) else Measure.dirac 0 := rfl

@[simp, grind =]
theorem kingmanStepLaw_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    kingmanStepLaw k = ProbabilityTheory.expMeasure (Nat.choose k 2 : ℝ) := ite_eq_left hk

@[simp, grind =]
theorem kingmanStepLaw_of_lt_two {k : ℕ} (hk : k < 2) :
    kingmanStepLaw k = Measure.dirac 0 := ite_eq_right (not_le.mpr hk)

/-- Each Kingman step law `kingmanStepLaw k` is a probability measure. -/
instance instIsProbabilityMeasureKingmanStepLaw (k : ℕ) :
    IsProbabilityMeasure (kingmanStepLaw k) := by
  rw [kingmanStepLaw]; split_ifs with hk
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure (choose_two_pos_of_two_le hk)
  · infer_instance

/-- Infinite product law $\bigotimes_{k \in \mathbb{N}} \mathcal{L}(Z_k)$ on $\mathbb{N} \to
\mathbb{R}$ for the independent Kingman exponential holding times $(Z_k)_{k \ge 2}$. -/
def kingmanSeriesMeasure : Measure (ℕ → ℝ) := Measure.infinitePi kingmanStepLaw

theorem kingmanSeriesMeasure_def : kingmanSeriesMeasure = Measure.infinitePi kingmanStepLaw := rfl

/-- The infinite product `kingmanSeriesMeasure` is a probability measure. -/
instance instIsProbabilityMeasureKingmanSeriesMeasure :
    IsProbabilityMeasure kingmanSeriesMeasure := by
  rw [kingmanSeriesMeasure]; infer_instance

/-- Under `kingmanSeriesMeasure`, the coordinate projections `z ↦ z k` are mutually independent. -/
theorem iIndepFun_kingmanSeriesMeasure :
    ProbabilityTheory.iIndepFun (fun (k : ℕ) (z : ℕ → ℝ) ↦ z k) kingmanSeriesMeasure :=
  ProbabilityTheory.iIndepFun_infinitePi (P := kingmanStepLaw) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

/-- For $k \ge 2$, the $k$-th coordinate under `kingmanSeriesMeasure` has law
$\mathrm{Exp}(\binom{k}{2})$. -/
theorem map_eval_kingmanSeriesMeasure {k : ℕ} (hk : 2 ≤ k) :
    kingmanSeriesMeasure.map (fun z : ℕ → ℝ ↦ z k) =
      ProbabilityTheory.expMeasure (Nat.choose k 2 : ℝ) := by
  rw [kingmanSeriesMeasure, Measure.infinitePi_map_eval, kingmanStepLaw_of_two_le hk]

private theorem ae_nonneg_kingmanStepLaw (k : ℕ) : ∀ᵐ x ∂kingmanStepLaw k, 0 ≤ x := by
  by_cases hk : 2 ≤ k
  · rw [kingmanStepLaw_of_two_le hk]; exact ae_nonneg_expMeasure _
  · rw [kingmanStepLaw_of_lt_two (not_le.mp hk)]; exact (ae_dirac_iff measurableSet_Ici).mpr le_rfl

private theorem summable_ae_and_integral_tsum_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ f k ω) {S : ℝ} (hS : 0 ≤ S)
    (hlint : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (f k ω)) ∂μ = ENNReal.ofReal S) :
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ f k ω)) ∧
      Integrable (fun ω : Ω ↦ ∑' k : ℕ, f k ω) μ ∧
      (∫ ω, (∑' k : ℕ, f k ω) ∂μ) = S := by
  let G : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, ENNReal.ofReal (f k ω)
  have hG_meas : Measurable G := Measurable.tsum fun k ↦ (hf_meas k).ennreal_ofReal
  have hG_ne_top : ∫⁻ ω, G ω ∂μ ≠ ⊤ := by rw [hlint]; exact ENNReal.ofReal_ne_top
  have hae_fin : ∀ᵐ ω ∂μ, G ω < ⊤ := ae_lt_top hG_meas hG_ne_top
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ f k ω) ∧ (G ω).toReal = ∑' k : ℕ, f k ω := by
    filter_upwards [hae_fin, ae_all_iff.mpr hf_nn] with ω hfin hnn
    have hconv : (fun k : ℕ ↦ (ENNReal.ofReal (f k ω)).toReal) = fun k : ℕ ↦ f k ω :=
      funext fun k ↦ ENNReal.toReal_ofReal (hnn k)
    exact ⟨hconv ▸ ENNReal.summable_toReal hfin.ne,
      by rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), hconv]⟩
  have hae_eq : (fun ω ↦ (G ω).toReal) =ᵐ[μ] fun ω ↦ ∑' k : ℕ, f k ω :=
    hae_sum.mono fun _ h ↦ h.2
  refine ⟨hae_sum.mono fun _ h ↦ h.1,
    (integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_ne_top).congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq, integral_toReal hG_meas.aemeasurable hae_fin, hlint,
    ENNReal.toReal_ofReal hS]

private theorem lintegral_kingman_tail {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ z, (∑' k : ℕ, ENNReal.ofReal (if m < k then z k else 0)) ∂kingmanSeriesMeasure =
      ENNReal.ofReal (2 / (m : ℝ)) := by
  rw [lintegral_tsum fun k ↦ (by fun_prop :
    Measurable fun z : ℕ → ℝ ↦ ENNReal.ofReal (if m < k then z k else 0)).aemeasurable]
  have hterm : ∀ k : ℕ,
      (∫⁻ z, ENNReal.ofReal (if m < k then z k else 0) ∂kingmanSeriesMeasure) =
        ENNReal.ofReal (if m < k then (1 / (Nat.choose k 2 : ℝ)) else 0) := fun k ↦ by
    by_cases hmk : m < k
    · have hk2 : 2 ≤ k := by omega
      simp only [ite_eq_left hmk]
      have hcomp := (measurePreserving_eval_infinitePi kingmanStepLaw k).lintegral_comp
        (f := ENNReal.ofReal) ENNReal.measurable_ofReal
      dsimp only [Function.comp_def, Function.eval] at hcomp
      rw [kingmanSeriesMeasure, hcomp, kingmanStepLaw_of_two_le hk2,
        lintegral_ofReal_expMeasure (choose_two_pos_of_two_le hk2)]
    · simp [hmk]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity)
    (hasSum_one_div_choose_two_of_lt hm).summable,
    (hasSum_one_div_choose_two_of_lt hm).tsum_eq]

/-- For every $m \ge 1$, the Kingman tail series $\sum_{k > m} Z_k$ is almost surely summable,
integrable, and has expectation $2 / m$. -/
theorem kingmanTailSeries_summable_and_integral {m : ℕ} (hm : 1 ≤ m) :
    (∀ᵐ z ∂kingmanSeriesMeasure, Summable (fun k : ℕ ↦ if m < k then z k else 0)) ∧
      Integrable (fun z : ℕ → ℝ ↦ ∑' k : ℕ, if m < k then z k else 0) kingmanSeriesMeasure ∧
      (∫ z, (∑' k : ℕ, if m < k then z k else 0) ∂kingmanSeriesMeasure) = 2 / (m : ℝ) := by
  refine summable_ae_and_integral_tsum_of_lintegral
    (fun k ↦ by by_cases h : m < k <;> [simpa [h] using measurable_pi_apply k; simp [h]])
    (fun k ↦ ?_) (by positivity) (lintegral_kingman_tail hm)
  by_cases hmk : m < k
  · simp only [ite_eq_left hmk, kingmanSeriesMeasure]
    exact (measurePreserving_eval_infinitePi kingmanStepLaw k).quasiMeasurePreserving.ae
      (ae_nonneg_kingmanStepLaw k)
  · simp [hmk]

/-- The full Kingman coalescence time series $\sum_{k \ge 2} Z_k$ is almost surely summable,
integrable, and has exact expectation $2$. -/
theorem kingmanFullSeries_summable_and_integral :
    (∀ᵐ z ∂kingmanSeriesMeasure, Summable (fun k : ℕ ↦ if 2 ≤ k then z k else 0)) ∧
      Integrable (fun z : ℕ → ℝ ↦ ∑' k : ℕ, if 2 ≤ k then z k else 0) kingmanSeriesMeasure ∧
      (∫ z, (∑' k : ℕ, if 2 ≤ k then z k else 0) ∂kingmanSeriesMeasure) = 2 := by
  simpa [show ∀ k : ℕ, (1 < k) ↔ (2 ≤ k) from fun k ↦ by omega] using
    kingmanTailSeries_summable_and_integral (m := 1) le_rfl

/-- Positive-integer geometric distribution $\mathrm{Geom}(p)$ on $\{1, 2, \dots\}$. -/
def shiftedGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (ProbabilityTheory.geometricMeasure p).map (· + 1)

theorem shiftedGeometricMeasure_def (p : unitInterval) :
    shiftedGeometricMeasure p = (ProbabilityTheory.geometricMeasure p).map (· + 1) := rfl

/-- The shifted geometric distribution `shiftedGeometricMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureShiftedGeometricMeasure (p : unitInterval) :
    IsProbabilityMeasure (shiftedGeometricMeasure p) := by
  rw [shiftedGeometricMeasure]; infer_instance

@[simp]
theorem shiftedGeometricMeasure_singleton_zero (p : unitInterval) :
    shiftedGeometricMeasure p {0} = 0 := by
  rw [shiftedGeometricMeasure, Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    show (fun n : ℕ ↦ n + 1) ⁻¹' ({0} : Set ℕ) = ∅ by ext n; simp, measure_empty]

theorem shiftedGeometricMeasure_real_singleton_succ {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {n + 1} = (1 - (p : ℝ)) ^ n * (p : ℝ) := by
  rw [Measure.real, shiftedGeometricMeasure,
    Measure.map_apply (by fun_prop) (measurableSet_singleton (n + 1)),
    show (fun k : ℕ ↦ k + 1) ⁻¹' ({n + 1} : Set ℕ) = {n} by ext k; simp,
    ← Measure.real, ProbabilityTheory.geometricMeasure_real_singleton hp n]

/-- Independent triple law of $(U, A, B)$ with $U \sim \mathrm{Bern}(u)$ on $\{1, 0\}$,
$A \sim \mathrm{Geom}(1 - u)$, and $B \sim \mathrm{Geom}(u)$ on $\{1, 2, \dots\}$. -/
def oliTripleMeasure (u : unitInterval) : Measure (ℕ × ℕ × ℕ) :=
  (ProbabilityTheory.bernoulliMeasure 1 0 u).prod
    ((shiftedGeometricMeasure (unitInterval.symm u)).prod (shiftedGeometricMeasure u))

/-- The independent triple law `oliTripleMeasure u` is a probability measure. -/
instance instIsProbabilityMeasureOliTripleMeasure (u : unitInterval) :
    IsProbabilityMeasure (oliTripleMeasure u) := by rw [oliTripleMeasure]; infer_instance

/-- Mixed-geometric initial-opinion ancestor count distribution $K_u = U A + (1 - U) B$. -/
def oliAncestorMeasure (u : unitInterval) : Measure ℕ :=
  (oliTripleMeasure u).map (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 + (1 - t.1) * t.2.2)

theorem oliAncestorMeasure_def (u : unitInterval) :
    oliAncestorMeasure u =
      (oliTripleMeasure u).map (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 + (1 - t.1) * t.2.2) := rfl

/-- The mixed-geometric ancestor law `oliAncestorMeasure u` is a probability measure. -/
instance instIsProbabilityMeasureOliAncestorMeasure (u : unitInterval) :
    IsProbabilityMeasure (oliAncestorMeasure u) := by rw [oliAncestorMeasure]; infer_instance

/-- Probability mass function of the mixed-geometric ancestor count $K_u$. -/
def oliAncestorPMF (u : unitInterval) : PMF ℕ := (oliAncestorMeasure u).toPMF

theorem oliAncestorPMF_def (u : unitInterval) : oliAncestorPMF u = (oliAncestorMeasure u).toPMF :=
  rfl

@[simp]
theorem oliAncestorMeasure_singleton_zero (u : unitInterval) : oliAncestorMeasure u {0} = 0 := by
  rw [oliAncestorMeasure, Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    oliTripleMeasure]
  have hsub : (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 + (1 - t.1) * t.2.2) ⁻¹' ({0} : Set ℕ) ⊆
      ({0, 1} : Set ℕ)ᶜ ×ˢ Set.univ ∪
      Set.univ ×ˢ (({0} : Set ℕ) ×ˢ Set.univ ∪ Set.univ ×ˢ ({0} : Set ℕ)) := by
    intro ⟨b, a, c⟩ hmem
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
    by_cases hb : b = 0 ∨ b = 1
    · right; refine ⟨trivial, ?_⟩
      rcases hb with rfl | rfl
      · right; exact ⟨trivial, by simpa using hmem⟩
      · left; exact ⟨by simpa using hmem, trivial⟩
    · left; exact ⟨by simpa [or_comm] using hb, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ProbabilityTheory.bernoulliMeasure_def]
    have h01 : Measure.dirac (1 : ℕ) ({0, 1} : Set ℕ)ᶜ = 0 ∧
        Measure.dirac (0 : ℕ) ({0, 1} : Set ℕ)ᶜ = 0 := by simp
    simp [h01.1, h01.2]
  · rw [Measure.prod_prod]
    rw [measure_union_null
      (by rw [Measure.prod_prod, shiftedGeometricMeasure_singleton_zero, zero_mul])
      (by rw [Measure.prod_prod, shiftedGeometricMeasure_singleton_zero, mul_zero]), mul_zero]

@[simp]
theorem oliAncestorPMF_apply_zero (u : unitInterval) : oliAncestorPMF u 0 = 0 := by
  rw [oliAncestorPMF, Measure.toPMF_apply, oliAncestorMeasure_singleton_zero]

/-- Exact probability mass formula for $K_u = U A + (1 - U) B$ on $m \ge 1$ when $u \in (0, 1)$:
$\mathbf{P}(K_u = m) = u^m (1 - u) + (1 - u)^m u$. -/
theorem oliAncestorMeasure_real_singleton_of_pos {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    (oliAncestorMeasure u).real {m} =
      (u : ℝ) ^ m * (1 - (u : ℝ)) + (1 - (u : ℝ)) ^ m * (u : ℝ) := by
  have hu_ne0 : u ≠ 0 := fun h ↦ hu0 (by simp [h])
  have hsym_ne0 : unitInterval.symm u ≠ 0 := fun h ↦ by
    have h1 : ((unitInterval.symm u : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) :=
      congrArg Subtype.val h
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_zero] at h1; exact hu1 (by linarith)
  rw [Measure.real, oliAncestorMeasure,
    Measure.map_apply (by fun_prop) (measurableSet_singleton m), oliTripleMeasure]
  set S := (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 + (1 - t.1) * t.2.2) ⁻¹' ({m} : Set ℕ)
  have hS : MeasurableSet S := (by fun_prop : Measurable fun t : ℕ × ℕ × ℕ ↦
    t.1 * t.2.1 + (1 - t.1) * t.2.2) (measurableSet_singleton m)
  rw [Measure.prod_apply hS, ProbabilityTheory.bernoulliMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_measure_prodMk_left hS),
    lintegral_dirac' _ (measurable_measure_prodMk_left hS),
    show Prod.mk 1 ⁻¹' S = ({m} : Set ℕ) ×ˢ Set.univ by ext ⟨a, c⟩; simp [S],
    show Prod.mk 0 ⁻¹' S = Set.univ ×ˢ ({m} : Set ℕ) by ext ⟨a, c⟩; simp [S],
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hmA : shiftedGeometricMeasure (unitInterval.symm u) {n + 1} =
      ENNReal.ofReal ((u : ℝ) ^ n * (1 - (u : ℝ))) := by
    have hr := shiftedGeometricMeasure_real_singleton_succ hsym_ne0 n
    simp only [unitInterval.coe_symm_eq, sub_sub_cancel] at hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr]
  have hmB : shiftedGeometricMeasure u {n + 1} =
      ENNReal.ofReal ((1 - (u : ℝ)) ^ n * (u : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
      shiftedGeometricMeasure_real_singleton_succ hu_ne0 n]
  rw [hmA, hmB]; simp only [ENNReal.smul_def, smul_eq_mul]
  have hu_nn : 0 ≤ (u : ℝ) := u.2.1
  have h1u_nn : 0 ≤ 1 - (u : ℝ) := unitInterval.one_sub_nonneg u
  have hc1 : (ENNReal.ofNNReal (unitInterval.toNNReal u)) = ENNReal.ofReal (u : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hu_nn]; rfl
  have hc2 : (ENNReal.ofNNReal (unitInterval.toNNReal (unitInterval.symm u))) =
      ENNReal.ofReal (1 - (u : ℝ)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal h1u_nn]; rfl
  rw [hc1, hc2, ← ENNReal.ofReal_mul hu_nn, ← ENNReal.ofReal_mul h1u_nn,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]; ring

/-- PMF evaluation formula for `oliAncestorPMF u m` ($m \ge 1$, $u \in (0, 1)$). -/
theorem oliAncestorPMF_toReal_of_pos {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    (oliAncestorPMF u m).toReal =
      (u : ℝ) ^ m * (1 - (u : ℝ)) + (1 - (u : ℝ)) ^ m * (u : ℝ) := by
  rw [oliAncestorPMF, Measure.toPMF_apply, ← Measure.real,
    oliAncestorMeasure_real_singleton_of_pos hu0 hu1 hm]

/-- Joint product law of $(K_u, (Z_k)_{k \in \mathbb{N}})$ with $K_u$ independent of $(Z_k)$. -/
def oliJointMeasure (u : unitInterval) : Measure (ℕ × (ℕ → ℝ)) :=
  (oliAncestorMeasure u).prod kingmanSeriesMeasure

theorem oliJointMeasure_def (u : unitInterval) :
    oliJointMeasure u = (oliAncestorMeasure u).prod kingmanSeriesMeasure := rfl

/-- The joint ancestor and Kingman series law `oliJointMeasure u` is a probability measure. -/
instance instIsProbabilityMeasureOliJointMeasure (u : unitInterval) :
    IsProbabilityMeasure (oliJointMeasure u) := by rw [oliJointMeasure]; infer_instance

/-- **Exact Mean-Field Consensus Series Identity**: for every $u \in (0, 1)$, under the independent
joint law of $K_u = U A + (1 - U) B$ and $Z_k \sim \mathrm{Exp}(\binom{k}{2})$, the random series
$\sum_{k > K_u} Z_k$ is almost surely summable, integrable, and has exact expectation
$2 H(u) = 2\,\mathrm{voterEntropy}(u)$. -/
theorem oliConsensusSeries_summable_and_integral {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    (∀ᵐ ω ∂oliJointMeasure u, Summable (fun k : ℕ ↦ if ω.1 < k then ω.2 k else 0)) ∧
      Integrable (fun ω : ℕ × (ℕ → ℝ) ↦ ∑' k : ℕ, if ω.1 < k then ω.2 k else 0)
        (oliJointMeasure u) ∧
      (∫ ω, (∑' k : ℕ, if ω.1 < k then ω.2 k else 0) ∂oliJointMeasure u) =
        2 * voterEntropy (u : ℝ) := by
  have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
  have hu_lt1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
  have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.mpr hu_lt1
  have hf_meas : ∀ k : ℕ, Measurable (fun ω : ℕ × (ℕ → ℝ) ↦ if ω.1 < k then ω.2 k else 0) :=
    fun k ↦ Measurable.ite (measurable_fst (MeasurableSet.of_discrete (s := {m : ℕ | m < k})))
      ((measurable_pi_apply k).comp measurable_snd) measurable_const
  have hf_nn : ∀ k : ℕ, ∀ᵐ ω ∂oliJointMeasure u, 0 ≤ (if ω.1 < k then ω.2 k else 0) := fun k ↦ by
    filter_upwards [(MeasureTheory.measurePreserving_snd
      (μ := oliAncestorMeasure u) (ν := kingmanSeriesMeasure)).quasiMeasurePreserving.ae
      ((measurePreserving_eval_infinitePi kingmanStepLaw k).quasiMeasurePreserving.ae
        (ae_nonneg_kingmanStepLaw k))] with ω hω
    split_ifs <;> [exact hω; exact le_rfl]
  refine summable_ae_and_integral_tsum_of_lintegral hf_meas hf_nn
    (mul_nonneg zero_le_two (voterEntropy_nonneg ⟨u.2.1, u.2.2⟩)) ?_
  have hjoint_meas : Measurable (fun ω : ℕ × (ℕ → ℝ) ↦
      ∑' k : ℕ, ENNReal.ofReal (if ω.1 < k then ω.2 k else 0)) :=
    Measurable.tsum fun k ↦ (hf_meas k).ennreal_ofReal
  rw [oliJointMeasure, lintegral_prod _ hjoint_meas.aemeasurable, lintegral_countable']
  let c : ℕ → ℝ := fun m ↦ if m = 0 then 0
    else (2 / (m : ℝ)) * ((u : ℝ) ^ m * (1 - (u : ℝ)) + (1 - (u : ℝ)) ^ m * (u : ℝ))
  have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m ↦ by dsimp only [c]; split_ifs <;> positivity
  have hc_sum : HasSum c (2 * voterEntropy (u : ℝ)) := by
    have hlog1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := (u : ℝ))
      (by rw [abs_of_pos hu_pos]; exact hu_lt1)).mul_left (2 * (1 - (u : ℝ)))
    have hlog2 : HasSum (fun n : ℕ ↦ (2 * (u : ℝ)) * ((1 - (u : ℝ)) ^ (n + 1) / ((n : ℝ) + 1)))
        ((2 * (u : ℝ)) * (-Real.log (u : ℝ))) := by
      have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - (u : ℝ))
        (by rw [abs_of_pos h1u_pos]; linarith)).mul_left (2 * (u : ℝ))
      rwa [sub_sub_cancel] at h
    have hshift : HasSum (fun n : ℕ ↦ c (n + 1)) (2 * voterEntropy (u : ℝ)) := by
      rw [voterEntropy_def,
        show 2 * (-(1 - (u : ℝ)) * Real.log (1 - (u : ℝ)) - (u : ℝ) * Real.log (u : ℝ)) =
          (2 * (1 - (u : ℝ))) * (-Real.log (1 - (u : ℝ))) +
            (2 * (u : ℝ)) * (-Real.log (u : ℝ)) by ring]
      refine (hlog1.add hlog2).congr_fun fun n ↦ ?_
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hn1]
    exact (hasSum_nat_add_iff' 1).mp (by simpa [c] using hshift)
  have hterm : ∀ m : ℕ,
      (∫⁻ y : ℕ → ℝ, ∑' k : ℕ, ENNReal.ofReal (if m < k then y k else 0) ∂kingmanSeriesMeasure) *
        oliAncestorMeasure u {m} = ENNReal.ofReal (c m) := fun m ↦ by
    rcases m with _ | n
    · simp [c]
    · have hm1 : 1 ≤ n + 1 := by omega
      rw [lintegral_kingman_tail hm1, ← ENNReal.ofReal_toReal (measure_ne_top _ {n + 1}),
        ← Measure.real, oliAncestorMeasure_real_singleton_of_pos hu0 hu1 hm1,
        ← ENNReal.ofReal_mul (by positivity)]
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum.summable, hc_sum.tsum_eq]

/-! ### Section 2: Pairwise Meeting Time, Full Coalescence Time, and Mean-Field Conditions -/

section ClosedTargetHitting

private theorem closedTarget_jumpSemigroup_eq_zero {S : Type*} [Fintype S] {q : S → S → ℝ}
    {A : S → Prop} (hclosed : ∀ ⦃a b : S⦄, A a → ¬ A b → q a b = 0) {f : S → ℝ}
    (hf : ∀ a : S, A a → f a = 0) (t : ℝ) {a : S} (ha : A a) :
    ProbabilityTheory.jumpSemigroup q t f a = 0 := by
  have hpow : ∀ n : ℕ, ∀ b : S, A b → (ProbabilityTheory.unifStepCLM q ^ n) f b = 0 := fun n ↦ by
    induction n with
    | zero => exact hf
    | succ m ih =>
      intro b hb
      rw [pow_succ', mul_apply_eq_comp, ProbabilityTheory.unifStepCLM_apply, ih b hb, zero_add,
        ProbabilityTheory.jumpGenerator_apply, Finset.sum_eq_zero fun y _ ↦ ?_, mul_zero]
      by_cases hy : A y
      · rw [ih y hy, ih b hb, sub_self, mul_zero]
      · rw [hclosed hb hy, zero_mul]
  exact (ProbabilityTheory.hasSum_jumpSemigroup_unif q t f a).unique
    (hasSum_zero.congr_fun fun n ↦ by simp [hpow n a ha])

private theorem jumpSemigroup_pos_of_reflTransGen' {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : ProbabilityTheory.HasNonnegOffDiag q) {a b : S}
    (hp : Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) a b) {t : ℝ} (ht : 0 < t)
    {g : S → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hgb : 0 < g b) :
    0 < ProbabilityTheory.jumpSemigroup q t g a := by
  have hstep_pos : ∀ {u v : S}, u ≠ v → 0 < q u v → ∀ {f : S → ℝ}, (∀ z, 0 ≤ f z) → 0 < f v →
      0 < ProbabilityTheory.unifStepCLM q f u := by
    intro u v huv_ne huv f hf hfv; classical
    set s := ∑ y ∈ Finset.univ.erase u, q u y
    have hs_bound : s < ProbabilityTheory.unifClockRate q := by
      have h1 := (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase u) ↦ le_abs_self (q u y))
        |>.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
      have h2 := Finset.single_le_sum (f := fun w : S ↦ ∑ y, |q w y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      rw [ProbabilityTheory.unifClockRate_def]; linarith
    have hcoef : 0 < 1 - (ProbabilityTheory.unifClockRate q)⁻¹ * s := by
      rwa [sub_pos, inv_mul_eq_div, div_lt_one (ProbabilityTheory.unifClockRate_pos q)]
    rw [ProbabilityTheory.unifStepCLM_apply, ProbabilityTheory.jumpGenerator_eq_sum_erase,
      show f u + (ProbabilityTheory.unifClockRate q)⁻¹ *
        ∑ y ∈ Finset.univ.erase u, q u y * (f y - f u) =
        (1 - (ProbabilityTheory.unifClockRate q)⁻¹ * s) * f u +
          (ProbabilityTheory.unifClockRate q)⁻¹ * ∑ y ∈ Finset.univ.erase u, q u y * f y by
        simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring]
    have hterm : 0 < (ProbabilityTheory.unifClockRate q)⁻¹ *
        ∑ y ∈ Finset.univ.erase u, q u y * f y :=
      mul_pos (inv_pos.mpr (ProbabilityTheory.unifClockRate_pos q))
        (Finset.sum_pos' (fun y hy ↦ mul_nonneg (hq (Finset.ne_of_mem_erase hy).symm) (hf y))
          ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv_ne, Finset.mem_univ v⟩, mul_pos huv hfv⟩)
    linarith [mul_nonneg hcoef.le (hf u)]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < (ProbabilityTheory.unifStepCLM q ^ n) g a := by
    induction hp generalizing g with
    | refl => exact ⟨0, hgb⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih (ProbabilityTheory.unifStepCLM_nonneg hq hg_nn)
        (hstep_pos huv.1 huv.2 hg_nn hgb)
      exact ⟨n + 1, by rwa [pow_succ, mul_apply_eq_comp]⟩
  have hhas := ProbabilityTheory.hasSum_jumpSemigroup_unif q t g a
  have hnn : ∀ m : ℕ, 0 ≤ Real.exp (-ProbabilityTheory.unifClockRate q * t) *
      ((ProbabilityTheory.unifClockRate q * t) ^ m / (m.factorial : ℝ)) *
      ((ProbabilityTheory.unifStepCLM q ^ m) g a) := fun m ↦
    mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (ProbabilityTheory.unifClockRate_pos q).le ht.le) m)
        (Nat.cast_nonneg _))) (ProbabilityTheory.unifStepCLM_pow_nonneg hq m hg_nn a)
  have hpos_n : 0 < Real.exp (-ProbabilityTheory.unifClockRate q * t) *
      ((ProbabilityTheory.unifClockRate q * t) ^ n / (n.factorial : ℝ)) *
      ((ProbabilityTheory.unifStepCLM q ^ n) g a) :=
    mul_pos (mul_pos (Real.exp_pos _)
      (div_pos (pow_pos (mul_pos (ProbabilityTheory.unifClockRate_pos q) ht) n)
        (Nat.cast_pos.mpr (Nat.factorial_pos n)))) hn
  exact hpos_n.trans_le (by simpa using sum_le_hasSum ({n} : Finset ℕ) (fun m _ ↦ hnn m) hhas)

private theorem closedTarget_antitoneOn {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : ProbabilityTheory.HasNonnegOffDiag q) {A : S → Prop} [DecidablePred A]
    (hclosed : ∀ ⦃a b : S⦄, A a → ¬ A b → q a b = 0) (s₀ : S) :
    AntitoneOn (fun t ↦ ProbabilityTheory.jumpSemigroup q t (fun z ↦ if A z then 0 else 1) s₀)
      (Set.Ici 0) := by
  let ind : S → ℝ := fun z ↦ if A z then 0 else 1
  have hgen_np : ∀ z : S, ProbabilityTheory.jumpGenerator q ind z ≤ 0 := fun z ↦ by
    classical
    rw [ProbabilityTheory.jumpGenerator_eq_sum_erase]
    refine Finset.sum_nonpos fun y hy ↦ ?_
    by_cases hz : A z
    · by_cases hyA : A y <;> [simp [ind, hz, hyA]; rw [hclosed hz hyA, zero_mul]]
    · refine mul_nonpos_of_nonneg_of_nonpos (hq (Finset.ne_of_mem_erase hy).symm) ?_
      have hz1 : ind z = 1 := by simp [ind, hz]
      have hy1 : ind y ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      linarith
  intro s hs t ht hst
  have hgen_le : ∀ ξ, ProbabilityTheory.jumpSemigroup q (t - s) ind ξ ≤ ind ξ := fun ξ ↦ by
    have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r ↦ ProbabilityTheory.jumpSemigroup q r ind ξ)
        (ProbabilityTheory.jumpSemigroup q u (ProbabilityTheory.jumpGenerator q ind) ξ) u :=
      fun u _ ↦ ProbabilityTheory.hasDerivAt_jumpSemigroup_backward q ind ξ u
    have hnp : ∀ u ∈ Set.Ici (0 : ℝ),
        ProbabilityTheory.jumpSemigroup q u (ProbabilityTheory.jumpGenerator q ind) ξ ≤ 0 :=
      fun u hu ↦ by simpa using ProbabilityTheory.jumpSemigroup_mono hq hu (g := 0) hgen_np ξ
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).deriv ▸ hnp u (interior_subset hu))
    simpa using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sub_nonneg.mpr hst))
      (sub_nonneg.mpr hst)
  calc ProbabilityTheory.jumpSemigroup q t ind s₀
      = ProbabilityTheory.jumpSemigroup q s (ProbabilityTheory.jumpSemigroup q (t - s) ind) s₀ := by
          rw [← ProbabilityTheory.jumpSemigroup_apply_add, add_sub_cancel]
    _ ≤ ProbabilityTheory.jumpSemigroup q s ind s₀ :=
        ProbabilityTheory.jumpSemigroup_mono hq hs hgen_le s₀

private theorem closedTarget_exists_le_exp {S : Type*} [Fintype S] [Nonempty S] {q : S → S → ℝ}
    (hq : ProbabilityTheory.HasNonnegOffDiag q) {A : S → Prop} [DecidablePred A]
    (hclosed : ∀ ⦃a b : S⦄, A a → ¬ A b → q a b = 0)
    (hreach : ∀ s : S, ∃ a : S, A a ∧ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) s a) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ s : S,
      ProbabilityTheory.jumpSemigroup q t (fun z ↦ if A z then 0 else 1) s ≤
        C * Real.exp (-c * t) := by
  let ind : S → ℝ := fun z ↦ if A z then 0 else 1
  have hlt1 : ∀ s : S, ProbabilityTheory.jumpSemigroup q 1 ind s < 1 := fun s ↦ by
    let hit : S → ℝ := fun z ↦ if A z then 1 else 0
    have hpart : ind + hit = fun _ ↦ (1 : ℝ) := by
      ext z; dsimp only [Pi.add_apply, ind, hit]; split_ifs <;> norm_num
    have hsum : ProbabilityTheory.jumpSemigroup q 1 ind s +
        ProbabilityTheory.jumpSemigroup q 1 hit s = 1 := by
      have h1 := congrFun (map_add (ProbabilityTheory.jumpSemigroup q 1) ind hit) s
      rw [hpart, ProbabilityTheory.jumpSemigroup_const] at h1; exact h1.symm
    obtain ⟨a, ha, hp⟩ := hreach s
    linarith [jumpSemigroup_pos_of_reflTransGen' hq hp one_pos (g := hit)
      (fun z ↦ by dsimp only [hit]; split_ifs <;> norm_num) (by simp [hit, ha])]
  let α : ℝ := max (Finset.univ.sup' Finset.univ_nonempty
    (fun s ↦ ProbabilityTheory.jumpSemigroup q 1 ind s)) (1 / 2)
  have hα_pos : 0 < α := by positivity
  have hα1 : α < 1 := max_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun s _ ↦ hlt1 s)
    (by norm_num)
  have hstep1 : ∀ s : S, ProbabilityTheory.jumpSemigroup q 1 ind s ≤ α := fun s ↦
    (Finset.le_sup' (f := fun z ↦ ProbabilityTheory.jumpSemigroup q 1 ind z)
      (Finset.mem_univ s)).trans (le_max_left _ _)
  have hpow : ∀ (n : ℕ) (s : S), ProbabilityTheory.jumpSemigroup q n ind s ≤ α ^ n := fun n ↦ by
    induction n with
    | zero => intro s; dsimp only [Nat.cast_zero, ind]; simp; split_ifs <;> norm_num
    | succ m ih =>
      intro s
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
        ProbabilityTheory.jumpSemigroup_apply_add]
      calc ProbabilityTheory.jumpSemigroup q (m : ℝ) (ProbabilityTheory.jumpSemigroup q 1 ind) s
          ≤ ProbabilityTheory.jumpSemigroup q (m : ℝ) (fun z ↦ α * ind z) s := by
            refine ProbabilityTheory.jumpSemigroup_mono hq (Nat.cast_nonneg m) (fun z ↦ ?_) s
            by_cases hz : A z
            · rw [closedTarget_jumpSemigroup_eq_zero hclosed
                (fun b hb ↦ by simp [ind, hb]) 1 hz]; simp [ind, hz]
            · have hind1 : ind z = 1 := by simp [ind, hz]
              rw [hind1, mul_one]; exact hstep1 z
        _ = α * ProbabilityTheory.jumpSemigroup q m ind s :=
            congrFun (ContinuousLinearMap.map_smul
              (ProbabilityTheory.jumpSemigroup q (m : ℝ)) α ind) s
        _ ≤ α ^ (m + 1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih s) hα_pos.le
  let c : ℝ := -Real.log α
  refine ⟨α⁻¹, inv_pos.mpr hα_pos, c, neg_pos.mpr (Real.log_neg hα_pos hα1), fun t ht s ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  have htn1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  calc ProbabilityTheory.jumpSemigroup q t ind s
      ≤ α ^ n := (closedTarget_antitoneOn hq hclosed s (Nat.cast_nonneg n) ht
          (Nat.floor_le ht)).trans (hpow n s)
    _ = α⁻¹ * Real.exp (-c * ((n : ℝ) + 1)) := by
        have hexp : Real.exp (-c) = α := by simp [c, Real.exp_log hα_pos]
        rw [show -c * ((n : ℝ) + 1) = -c * (n : ℝ) + (-c) by ring, Real.exp_add,
          mul_comm (-c) (n : ℝ), Real.exp_nat_mul, hexp]; field_simp [hα_pos.ne']
    _ ≤ α⁻¹ * Real.exp (-c * t) := by
        have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hα_pos hα1)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (inv_nonneg.mpr hα_pos.le)

private theorem tendsto_exp_neg_mul_atTop' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.atTop_mul_const hc tendsto_id))).congr fun _ ↦ by dsimp; ring_nf

private theorem integrableOn_exp_neg_mul_Ioi' {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ (((hasDerivAt_id t).const_mul (-c)).exp.const_mul (-c⁻¹)).congr_deriv
      (by simp only [id_eq]; field_simp [hc.ne']))
    (fun _ _ ↦ Real.exp_nonneg _) (by simpa using (tendsto_exp_neg_mul_atTop' hc).const_mul (-c⁻¹))

private theorem closedTarget_integrableOn {S : Type*} [Fintype S] [Nonempty S] {q : S → S → ℝ}
    (hq : ProbabilityTheory.HasNonnegOffDiag q) {A : S → Prop} [DecidablePred A]
    (hclosed : ∀ ⦃a b : S⦄, A a → ¬ A b → q a b = 0)
    (hreach : ∀ s : S, ∃ a : S, A a ∧ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) s a)
    (s : S) :
    IntegrableOn
      (fun t : ℝ ↦ ProbabilityTheory.jumpSemigroup q t (fun z ↦ if A z then 0 else 1) s)
      (Set.Ioi 0) := by
  let ind : S → ℝ := fun z ↦ if A z then 0 else 1
  obtain ⟨C, _, c, hc, hbound⟩ := closedTarget_exists_le_exp hq hclosed hreach
  refine ((integrableOn_exp_neg_mul_Ioi' hc).const_mul C).mono'
    (ProbabilityTheory.continuous_jumpSemigroup_eval q ind s).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.jumpSemigroup_nonneg hq (le_of_lt ht)
    (fun z ↦ by split_ifs <;> norm_num) s)]
  exact hbound t (le_of_lt ht) s

private theorem closedTarget_integral_eq_of_poisson {S : Type*} [Fintype S] [Nonempty S]
    {q : S → S → ℝ} (hq : ProbabilityTheory.HasNonnegOffDiag q) {A : S → Prop} [DecidablePred A]
    (hclosed : ∀ ⦃a b : S⦄, A a → ¬ A b → q a b = 0)
    (hreach : ∀ s : S, ∃ a : S, A a ∧ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) s a)
    {h : S → ℝ} (h0 : ∀ a : S, A a → h a = 0)
    (hpoiss : ∀ s : S, ¬ A s → -ProbabilityTheory.jumpGenerator q h s = 1) (s : S) :
    (∫ t in Set.Ioi (0 : ℝ),
      ProbabilityTheory.jumpSemigroup q t (fun z ↦ if A z then 0 else 1) s) = h s := by
  let ind : S → ℝ := fun z ↦ if A z then 0 else 1
  have hgen_eq : ProbabilityTheory.jumpGenerator q h = -ind := by
    ext z; rw [Pi.neg_apply]
    by_cases hz : A z
    · simp only [ind, ite_eq_left hz, neg_zero, ProbabilityTheory.jumpGenerator_apply]
      exact Finset.sum_eq_zero fun y _ ↦ by
        by_cases hy : A y
        · rw [h0 y hy, h0 z hz, sub_self, mul_zero]
        · rw [hclosed hz hy, zero_mul]
    · have hind1 : ind z = 1 := by simp [ind, hz]
      rw [hind1]; linarith [hpoiss z hz]
  let g : ℝ → ℝ := fun t ↦ ProbabilityTheory.jumpSemigroup q t h s
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (-ProbabilityTheory.jumpSemigroup q t ind s) t := fun t _ ↦ by
    have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward q h s t
    rwa [hgen_eq, map_neg, Pi.neg_apply] at hd
  obtain ⟨C, _, c, hc, hbound⟩ := closedTarget_exists_le_exp hq hclosed hreach
  have habs_le : ∀ t : ℝ, 0 ≤ t → |g t| ≤ ‖h‖ * ProbabilityTheory.jumpSemigroup q t ind s :=
    fun t ht ↦ by
      have hpt : ∀ z : S, |h z| ≤ ‖h‖ * ind z := fun z ↦ by
        by_cases hz : A z
        · simp [ind, hz, h0 z hz]
        · have hind1 : ind z = 1 := by simp [ind, hz]
          rw [hind1, mul_one]; exact norm_le_pi_norm h z
      have hsm : ProbabilityTheory.jumpSemigroup q t (fun z ↦ ‖h‖ * ind z) s =
          ‖h‖ * ProbabilityTheory.jumpSemigroup q t ind s := by
        simpa [Pi.smul_def] using
          congrFun (ContinuousLinearMap.map_smul (ProbabilityTheory.jumpSemigroup q t) ‖h‖ ind) s
      have hng : ProbabilityTheory.jumpSemigroup q t (fun z ↦ -(‖h‖ * ind z)) s =
          -(‖h‖ * ProbabilityTheory.jumpSemigroup q t ind s) := by
        rw [show (fun z ↦ -(‖h‖ * ind z)) = -(fun z ↦ ‖h‖ * ind z) from rfl,
          map_neg, Pi.neg_apply, hsm]
      exact abs_le.mpr
        ⟨hng ▸ ProbabilityTheory.jumpSemigroup_mono hq ht
          (f := fun z ↦ -(‖h‖ * ind z)) (g := h) (fun z ↦ (abs_le.mp (hpt z)).1) s,
         hsm ▸ ProbabilityTheory.jumpSemigroup_mono hq ht (fun z ↦ (abs_le.mp (hpt z)).2) s⟩
  have hzero : Tendsto (fun t : ℝ ↦ ‖h‖ * (C * Real.exp (-c * t))) atTop (𝓝 0) := by
    simpa [mul_zero] using (((tendsto_exp_neg_mul_atTop' hc).const_mul C).const_mul ‖h‖)
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact (habs_le t ht).trans (mul_le_mul_of_nonneg_left (hbound t ht s) (norm_nonneg h))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (closedTarget_integrableOn hq hclosed hreach s).neg htend
  have hg0 : g 0 = h s := by simp [g]
  rw [hg0, zero_sub] at hftc
  linarith [integral_neg (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (fun t ↦ ProbabilityTheory.jumpSemigroup q t ind s)]

end ClosedTargetHitting

section Indicators

/-- Off-diagonal indicator $\mathbf{1}_{x \ne y}$ on `V × V`. -/
def nonDiagInd {V : Type*} [DecidableEq V] (p : V × V) : ℝ := if p.1 = p.2 then 0 else 1
theorem nonDiagInd_def {V : Type*} [DecidableEq V] (p : V × V) :
    nonDiagInd p = if p.1 = p.2 then 0 else 1 := rfl
@[simp, grind =] theorem nonDiagInd_diag {V : Type*} [DecidableEq V] (x : V) :
    nonDiagInd (x, x) = 0 := by simp [nonDiagInd]
theorem nonDiagInd_of_ne {V : Type*} [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    nonDiagInd (x, y) = 1 := by simp [nonDiagInd, hxy]

/-- Indicator observable $\mathbf{1}_{|A| > 1}$ of uncoalesced multi-particle subsets. -/
def nonCoalescedInd {V : Type*} (A : Finset V) : ℝ := if A.card ≤ 1 then 0 else 1
theorem nonCoalescedInd_def {V : Type*} (A : Finset V) :
    nonCoalescedInd A = if A.card ≤ 1 then 0 else 1 := rfl

end Indicators

section MeetingAndCoalescence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jump rate kernel on `V × V` for two independent continuous-time random walks on `G` absorbed
upon hitting the diagonal $\Delta = \{(x, x) : x \in V\}$. -/
def pairMeetRate (G : DirectedMultigraph V) (p q : V × V) : ℝ :=
  if p.1 = p.2 then 0
  else (if q.2 = p.2 then G.rwRate p.1 q.1 else 0) + (if q.1 = p.1 then G.rwRate p.2 q.2 else 0)

theorem pairMeetRate_def (G : DirectedMultigraph V) (p q : V × V) :
    pairMeetRate G p q = if p.1 = p.2 then 0
      else (if q.2 = p.2 then G.rwRate p.1 q.1 else 0) +
        (if q.1 = p.1 then G.rwRate p.2 q.2 else 0) := rfl

@[simp, grind =] theorem pairMeetRate_diag (G : DirectedMultigraph V) (x : V) (q : V × V) :
    pairMeetRate G (x, x) q = 0 := by simp [pairMeetRate]

theorem pairMeetRate_nonneg (G : DirectedMultigraph V) (p q : V × V) : 0 ≤ pairMeetRate G p q := by
  rw [pairMeetRate]; split_ifs
  · exact le_rfl
  · exact add_nonneg (G.rwRate_nonneg _ _) (G.rwRate_nonneg _ _)
  · exact add_nonneg (G.rwRate_nonneg _ _) le_rfl
  · exact add_nonneg le_rfl (G.rwRate_nonneg _ _)
  · exact add_nonneg le_rfl le_rfl

theorem hasNonnegOffDiag_pairMeetRate (G : DirectedMultigraph V) :
    ProbabilityTheory.HasNonnegOffDiag (pairMeetRate G) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (pairMeetRate_nonneg G)

/-- Off-diagonal evaluation of `jumpGenerator (pairMeetRate G)` as the sum of the two independent
one-particle random-walk generators. -/
theorem jumpGenerator_pairMeetRate_of_ne (G : DirectedMultigraph V) (h : V × V → ℝ)
    {x y : V} (hxy : x ≠ y) :
    ProbabilityTheory.jumpGenerator (pairMeetRate G) h (x, y) =
      (∑ x' : V, G.rwRate x x' * (h (x', y) - h (x, y))) +
      (∑ y' : V, G.rwRate y y' * (h (x, y') - h (x, y))) := by
  rw [ProbabilityTheory.jumpGenerator_apply, Fintype.sum_prod_type]
  simp_rw [pairMeetRate_def, ite_eq_right_iff.mpr fun hEq : x = y ↦ absurd hEq hxy,
    add_mul, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun x' _ ↦ by simp [ite_mul]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y' _ ↦ by simp [ite_mul]

/-- Pairwise meeting-time survival probability $\mathbf{P}_{(x,y)}(\tau_{\mathrm{meet}} > t)$. -/
def pairMeetSurvival (G : DirectedMultigraph V) (p : V × V) (t : ℝ) : ℝ :=
  ProbabilityTheory.jumpSemigroup (pairMeetRate G) t nonDiagInd p

theorem pairMeetSurvival_def (G : DirectedMultigraph V) (p : V × V) (t : ℝ) :
    pairMeetSurvival G p t = ProbabilityTheory.jumpSemigroup (pairMeetRate G) t nonDiagInd p := rfl

@[simp] theorem pairMeetSurvival_zero (G : DirectedMultigraph V) (p : V × V) :
    pairMeetSurvival G p 0 = nonDiagInd p := by simp [pairMeetSurvival]

private theorem closed_diag (G : DirectedMultigraph V) ⦃p q : V × V⦄
    (hp : p.1 = p.2) (_ : ¬ q.1 = q.2) : pairMeetRate G p q = 0 := by cases p; cases hp; simp

@[simp] theorem pairMeetSurvival_diag (G : DirectedMultigraph V) (x : V) (t : ℝ) :
    pairMeetSurvival G (x, x) t = 0 :=
  closedTarget_jumpSemigroup_eq_zero (closed_diag G)
    (fun p hp ↦ by cases p; cases hp; simp) t rfl

theorem pairMeetSurvival_nonneg (G : DirectedMultigraph V) (p : V × V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pairMeetSurvival G p t :=
  ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_pairMeetRate G) ht
    (fun q ↦ by rw [nonDiagInd_def]; split_ifs <;> norm_num) p

theorem pairMeetSurvival_le_one (G : DirectedMultigraph V) (p : V × V) {t : ℝ} (ht : 0 ≤ t) :
    pairMeetSurvival G p t ≤ 1 := by
  simpa [pairMeetSurvival, ProbabilityTheory.jumpSemigroup_const] using
    ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_pairMeetRate G) ht (g := fun _ ↦ 1)
      (fun q ↦ by rw [nonDiagInd_def]; split_ifs <;> norm_num) p

theorem pairMeetSurvival_antitoneOn (G : DirectedMultigraph V) (p : V × V) :
    AntitoneOn (pairMeetSurvival G p) (Set.Ici 0) :=
  closedTarget_antitoneOn (hasNonnegOffDiag_pairMeetRate G) (closed_diag G) p

/-- Pointwise expected pairwise meeting time $\mathbf{E}_{(x,y)}[\tau_{\mathrm{meet}}]$. -/
def expectedMeetingTimeFrom (G : DirectedMultigraph V) (x y : V) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), pairMeetSurvival G (x, y) t

theorem expectedMeetingTimeFrom_def (G : DirectedMultigraph V) (x y : V) :
    expectedMeetingTimeFrom G x y = ∫ t in Set.Ioi (0 : ℝ), pairMeetSurvival G (x, y) t := rfl

@[simp] theorem expectedMeetingTimeFrom_self (G : DirectedMultigraph V) (x : V) :
    expectedMeetingTimeFrom G x x = 0 := by simp [expectedMeetingTimeFrom]

theorem expectedMeetingTimeFrom_nonneg (G : DirectedMultigraph V) (x y : V) :
    0 ≤ expectedMeetingTimeFrom G x y :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ pairMeetSurvival_nonneg G (x, y) (le_of_lt ht)

/-- **Stationary mean meeting time**
$m_\pi = \sum_{x, y} \pi(x)\pi(y)\,\mathbf{E}_{(x,y)}[\tau_{\mathrm{meet}}]$. -/
def stationaryMeetingTime (G : DirectedMultigraph V) : ℝ :=
  ∑ x : V, ∑ y : V, G.rwStationaryDist x * G.rwStationaryDist y * expectedMeetingTimeFrom G x y

theorem stationaryMeetingTime_def (G : DirectedMultigraph V) :
    stationaryMeetingTime G =
      ∑ x : V, ∑ y : V,
        G.rwStationaryDist x * G.rwStationaryDist y * expectedMeetingTimeFrom G x y := rfl

theorem stationaryMeetingTime_nonneg [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) : 0 ≤ stationaryMeetingTime G := by
  have hprob := G.isProbDist_rwStationaryDist hconn hpos
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hprob.nonneg x) (hprob.nonneg y)) (expectedMeetingTimeFrom_nonneg G x y)

private theorem reachable_diag_pairMeetRate {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (p : V × V) :
    ∃ a : V × V, a.1 = a.2 ∧
      Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < pairMeetRate G u v) p a := by
  rcases p with ⟨x, y⟩; refine ⟨(y, y), rfl, ?_⟩
  have hwalk : ∀ {u : V}, Relation.ReflTransGen (fun a b ↦ 0 < G.adj a b) u y →
      Relation.ReflTransGen (fun p q ↦ p ≠ q ∧ 0 < pairMeetRate G p q) (u, y) (y, y) := by
    intro u hp; induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab _ ih =>
      by_cases hay : a = y
      · subst hay; exact .refl
      · by_cases hab_eq : a = b
        · subst hab_eq; exact ih
        · refine .head ⟨fun h ↦ hab_eq (Prod.mk.inj h).1, ?_⟩ ih
          rw [pairMeetRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hay]
          have hrate : 0 < G.rwRate a b := (G.rwRate_pos_iff hpos a b).mpr hab
          have h2 : 0 ≤ (if b = a then G.rwRate y y else 0) := by
            split_ifs <;> [exact G.rwRate_nonneg y y; exact le_rfl]
          simp only [↓reduceIte]; linarith
  exact hwalk (hconn x y)

/-- Uniform exponential decay of `pairMeetSurvival` on strongly connected networks. -/
theorem exists_pairMeetSurvival_le_exp [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ p : V × V,
      pairMeetSurvival G p t ≤ C * Real.exp (-c * t) :=
  closedTarget_exists_le_exp (hasNonnegOffDiag_pairMeetRate G) (closed_diag G)
    (reachable_diag_pairMeetRate hconn hpos)

theorem integrableOn_pairMeetSurvival [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (p : V × V) :
    IntegrableOn (pairMeetSurvival G p) (Set.Ioi 0) :=
  closedTarget_integrableOn (hasNonnegOffDiag_pairMeetRate G) (closed_diag G)
    (reachable_diag_pairMeetRate hconn hpos) p

/-- **Poisson-equation characterization of pointwise expected meeting time**. -/
theorem expectedMeetingTimeFrom_eq_of_poisson [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {h : V × V → ℝ} (hdiag : ∀ x : V, h (x, x) = 0)
    (hpoiss : ∀ x y : V, x ≠ y →
      -ProbabilityTheory.jumpGenerator (pairMeetRate G) h (x, y) = 1) (x y : V) :
    expectedMeetingTimeFrom G x y = h (x, y) :=
  closedTarget_integral_eq_of_poisson (hasNonnegOffDiag_pairMeetRate G) (closed_diag G)
    (reachable_diag_pairMeetRate hconn hpos)
    (fun p hp ↦ by cases p; cases hp; exact hdiag _)
    (fun p hp ↦ hpoiss p.1 p.2 hp) (x, y)

/-- **Poisson-equation formula for stationary mean meeting time $m_\pi$**. -/
theorem stationaryMeetingTime_eq_of_poisson [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {h : V × V → ℝ} (hdiag : ∀ x : V, h (x, x) = 0)
    (hpoiss : ∀ x y : V, x ≠ y →
      -ProbabilityTheory.jumpGenerator (pairMeetRate G) h (x, y) = 1) :
    stationaryMeetingTime G =
      ∑ x : V, ∑ y : V, G.rwStationaryDist x * G.rwStationaryDist y * h (x, y) := by
  rw [stationaryMeetingTime_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [expectedMeetingTimeFrom_eq_of_poisson hconn hpos hdiag hpoiss x y]

/-- Subset coalescence survival probability $\mathbf{P}_A(\tau_{\mathrm{coal}} > t)$. -/
def coalescenceSurvivalFrom (G : DirectedMultigraph V) (A : Finset V) (t : ℝ) : ℝ :=
  ProbabilityTheory.jumpSemigroup (coalescingRate G) t nonCoalescedInd A

/-- Full-network coalescence survival probability $\mathbf{P}(\tau_{\mathrm{coal}} > t)$. -/
def coalescenceSurvival (G : DirectedMultigraph V) (t : ℝ) : ℝ :=
  coalescenceSurvivalFrom G Finset.univ t

theorem coalescenceSurvival_def (G : DirectedMultigraph V) (t : ℝ) :
    coalescenceSurvival G t =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t nonCoalescedInd Finset.univ := rfl

/-- Expected coalescence time $\mathbf{E}_A[\tau_{\mathrm{coal}}]$ from subset `A`. -/
def expectedCoalescenceTimeFrom (G : DirectedMultigraph V) (A : Finset V) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), coalescenceSurvivalFrom G A t

/-- Full expected coalescence time $\mathbf{E}[\tau_{\mathrm{coal}}]$. -/
def expectedCoalescenceTime (G : DirectedMultigraph V) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), coalescenceSurvival G t

theorem expectedCoalescenceTime_def (G : DirectedMultigraph V) :
    expectedCoalescenceTime G = ∫ t in Set.Ioi (0 : ℝ), coalescenceSurvival G t := rfl

private theorem closed_coalesced (G : DirectedMultigraph V) ⦃A B : Finset V⦄
    (hA : A.card ≤ 1) (hB : ¬ B.card ≤ 1) : coalescingRate G A B = 0 := by
  rw [coalescingRate_def]
  exact Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦
    ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq ▸ (card_coalescingStep_le hx y).trans hA) hB

theorem coalescenceSurvivalFrom_of_card_le_one (G : DirectedMultigraph V) {A : Finset V}
    (hA : A.card ≤ 1) (t : ℝ) : coalescenceSurvivalFrom G A t = 0 :=
  closedTarget_jumpSemigroup_eq_zero (closed_coalesced G)
    (fun B hB ↦ by simp [nonCoalescedInd, hB]) t hA

theorem coalescenceSurvivalFrom_nonneg (G : DirectedMultigraph V) (A : Finset V) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ coalescenceSurvivalFrom G A t :=
  ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_coalescingRate G) ht
    (fun B ↦ by rw [nonCoalescedInd_def]; split_ifs <;> norm_num) A

theorem coalescenceSurvival_nonneg (G : DirectedMultigraph V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ coalescenceSurvival G t := coalescenceSurvivalFrom_nonneg G Finset.univ ht

theorem coalescenceSurvival_antitoneOn (G : DirectedMultigraph V) :
    AntitoneOn (coalescenceSurvival G) (Set.Ici 0) :=
  closedTarget_antitoneOn (hasNonnegOffDiag_coalescingRate G) (closed_coalesced G) Finset.univ

private theorem reachable_coalesced_coalescingRate {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (A : Finset V) :
    ∃ C : Finset V, C.card ≤ 1 ∧
      Relation.ReflTransGen (fun U W ↦ U ≠ W ∧ 0 < coalescingRate G U W) A C := by
  have hcpos : ∀ {B : Finset V} {x y : V}, x ∈ B → 0 < G.rwRate x y →
      0 < coalescingRate G B (coalescingStep B x y) := fun {B x y} hx hq ↦ by
    rw [coalescingRate_def]
    refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
        split_ifs <;> [exact G.rwRate_nonneg u v; exact le_rfl]) ⟨x, hx, ?_⟩
    exact Finset.sum_pos' (fun v _ ↦ by split_ifs <;> [exact G.rwRate_nonneg x v; exact le_rfl])
      ⟨y, Finset.mem_univ y, by simp [hq]⟩
  have hdrop : ∀ {x y : V}, Relation.ReflTransGen (fun u v ↦ 0 < G.adj u v) x y →
      ∀ B : Finset V, x ∈ B → y ∈ B → x ≠ y →
        ∃ B' : Finset V, B'.card < B.card ∧
          Relation.ReflTransGen (fun U W ↦ U ≠ W ∧ 0 < coalescingRate G U W) B B' := by
    intro x y hp; induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _ _ hxy; exact absurd rfl hxy
    | @head a b hab _ ih =>
      intro B haB hyB hay
      by_cases hab_eq : a = b
      · subst hab_eq; exact ih B haB hyB hay
      · let B₁ := coalescingStep B a b
        have hstep : 0 < coalescingRate G B B₁ := hcpos haB ((G.rwRate_pos_iff hpos a b).mpr hab)
        by_cases hb : b ∈ B.erase a
        · have hlt : B₁.card < B.card := by
            rw [show B₁ = B.erase a from Finset.insert_eq_of_mem hb]
            exact Finset.card_erase_lt_of_mem haB
          exact ⟨B₁, hlt, .single ⟨fun hEq ↦ hlt.ne' (congrArg Finset.card hEq), hstep⟩⟩
        · have hy_er : y ∈ B.erase a := Finset.mem_erase.mpr ⟨Ne.symm hay, hyB⟩
          have hcard_eq : B₁.card = B.card := by
            rw [show B₁ = insert b (B.erase a) from rfl, Finset.card_insert_of_notMem hb,
              Finset.card_erase_add_one haB]
          obtain ⟨B', hlt, hrest⟩ := ih B₁ (Finset.mem_insert_self b _)
            (Finset.mem_insert_of_mem hy_er) (fun h ↦ hb (h ▸ hy_er))
          have hne_B : B ≠ B₁ := fun hEq ↦ by
            rcases mem_coalescingStep.mp (hEq ▸ haB : a ∈ B₁) with rfl | ⟨haa, _⟩ <;>
              [exact hab_eq rfl; exact haa rfl]
          exact ⟨B', hcard_eq ▸ hlt, .head ⟨hne_B, hstep⟩ hrest⟩
  have hind : ∀ k : ℕ, ∀ B : Finset V, B.card = k →
      ∃ C : Finset V, C.card ≤ 1 ∧
        Relation.ReflTransGen (fun U W ↦ U ≠ W ∧ 0 < coalescingRate G U W) B C := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro B hk; by_cases hle : B.card ≤ 1
      · exact ⟨B, hle, .refl⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (not_le.mp hle)
        obtain ⟨B', hlt, hstep⟩ := hdrop (hconn x y) B hx hy hxy
        obtain ⟨C, hC, hrest⟩ := ih B'.card (hk ▸ hlt) B' rfl
        exact ⟨C, hC, hstep.trans hrest⟩
  exact hind A.card A rfl

/-- Uniform exponential decay of `coalescenceSurvivalFrom` on strongly connected networks. -/
theorem exists_coalescenceSurvivalFrom_le_exp {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ A : Finset V,
      coalescenceSurvivalFrom G A t ≤ C * Real.exp (-c * t) :=
  closedTarget_exists_le_exp (hasNonnegOffDiag_coalescingRate G) (closed_coalesced G)
    (reachable_coalesced_coalescingRate hconn hpos)

theorem integrableOn_coalescenceSurvivalFrom {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (A : Finset V) :
    IntegrableOn (coalescenceSurvivalFrom G A) (Set.Ioi 0) :=
  closedTarget_integrableOn (hasNonnegOffDiag_coalescingRate G) (closed_coalesced G)
    (reachable_coalesced_coalescingRate hconn hpos) A

theorem integrableOn_coalescenceSurvival {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    IntegrableOn (coalescenceSurvival G) (Set.Ioi 0) :=
  integrableOn_coalescenceSurvivalFrom hconn hpos Finset.univ

/-- **Poisson-equation characterization of subset expected coalescence time**. -/
theorem expectedCoalescenceTimeFrom_eq_of_poisson {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {h : Finset V → ℝ} (h0 : ∀ A : Finset V, A.card ≤ 1 → h A = 0)
    (hpoiss : ∀ A : Finset V, 1 < A.card → -coalescingGenerator G h A = 1) (A : Finset V) :
    expectedCoalescenceTimeFrom G A = h A :=
  closedTarget_integral_eq_of_poisson (hasNonnegOffDiag_coalescingRate G) (closed_coalesced G)
    (reachable_coalesced_coalescingRate hconn hpos) h0 (fun B hB ↦ hpoiss B (not_le.mp hB)) A

/-- **Duality dominance**: $\mathbf{P}_u(\tau^u_{\mathrm{cons}} > t) \le
\mathbf{P}(\tau_{\mathrm{coal}} > t)$ for every $u \in [0, 1]$ and $t \ge 0$. -/
theorem consensusSurvival_le_coalescenceSurvival [Nonempty V] (G : DirectedMultigraph V)
    (u : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    consensusSurvival G u t ≤ coalescenceSurvival G t := by
  rw [consensusSurvival_eq_one_sub_coalescing, coalescenceSurvival_def]
  have h1 : (1 : ℝ) - ProbabilityTheory.jumpSemigroup (coalescingRate G) t
      (fun T : Finset V ↦ (u : ℝ) ^ T.card + (1 - (u : ℝ)) ^ T.card) Finset.univ =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ 1 - ((u : ℝ) ^ T.card + (1 - (u : ℝ)) ^ T.card)) Finset.univ := by
    have hsub : (fun T : Finset V ↦ 1 - ((u : ℝ) ^ T.card + (1 - (u : ℝ)) ^ T.card)) =
        (fun _ ↦ (1 : ℝ)) - fun T ↦ (u : ℝ) ^ T.card + (1 - (u : ℝ)) ^ T.card := rfl
    rw [hsub, map_sub, Pi.sub_apply, ProbabilityTheory.jumpSemigroup_const]
  rw [h1]
  refine ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_coalescingRate G) ht (fun T ↦ ?_)
    Finset.univ
  by_cases hT : T.card ≤ 1
  · rw [nonCoalescedInd_def, ite_eq_left hT]
    rcases (by omega : T.card = 0 ∨ T.card = 1) with hc0 | hc1
    · rw [hc0]; norm_num
    · rw [hc1]; ring_nf; exact le_rfl
  · rw [nonCoalescedInd_def, ite_eq_right hT]
    linarith [add_nonneg (pow_nonneg u.2.1 T.card)
      (pow_nonneg (unitInterval.one_sub_nonneg u) T.card)]

/-- **Expected consensus-to-coalescence bound**: $\mathbf{E}_u[\tau^u_{\mathrm{cons}}] \le
\mathbf{E}[\tau_{\mathrm{coal}}]$. -/
theorem expectedConsensusTime_le_expectedCoalescenceTime [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (u : unitInterval) :
    expectedConsensusTime G u ≤ expectedCoalescenceTime G :=
  setIntegral_mono_on (integrableOn_consensusSurvival hconn hpos u)
    (integrableOn_coalescenceSurvival hconn hpos) measurableSet_Ioi
    fun _ ht ↦ consensusSurvival_le_coalescenceSurvival G u (le_of_lt ht)

end MeetingAndCoalescence

section MeanFieldConditions

/-- Reversible transitive fast-mixing mean-field condition
$\lim_{n \to \infty} t_{\mathrm{mix}}(G_n) / m_\pi(G_n) = 0$. -/
def HasReversibleMeanFieldMixing {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, DirectedMultigraph (V n)) : Prop :=
  Tendsto (fun n : ℕ ↦ (G n).rwMixingTime / stationaryMeetingTime (G n)) atTop (𝓝 0)

theorem hasReversibleMeanFieldMixing_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, DirectedMultigraph (V n)) :
    HasReversibleMeanFieldMixing G =
      Tendsto (fun n : ℕ ↦ (G n).rwMixingTime / stationaryMeetingTime (G n)) atTop (𝓝 0) := rfl

@[simp, grind =] theorem hasReversibleMeanFieldMixing_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {G : ∀ n, DirectedMultigraph (V n)} :
    HasReversibleMeanFieldMixing G ↔
      Tendsto (fun n : ℕ ↦ (G n).rwMixingTime / stationaryMeetingTime (G n)) atTop (𝓝 0) :=
  Iff.rfl

/-- General non-reversible directed mean-field condition
$\lim_{n \to \infty} (1 + q_{\max}(G_n)\,t_{\mathrm{mix}}(G_n))\,\pi_{\max}(G_n) = 0$. -/
def HasDirectedMeanFieldMixing {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, DirectedMultigraph (V n)) : Prop :=
  Tendsto (fun n : ℕ ↦ (1 + (G n).maxExitRate * (G n).rwMixingTime) * (G n).maxStationaryMass)
    atTop (𝓝 0)

theorem hasDirectedMeanFieldMixing_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, DirectedMultigraph (V n)) :
    HasDirectedMeanFieldMixing G =
      Tendsto (fun n : ℕ ↦ (1 + (G n).maxExitRate * (G n).rwMixingTime) * (G n).maxStationaryMass)
        atTop (𝓝 0) := rfl

@[simp, grind =] theorem hasDirectedMeanFieldMixing_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {G : ∀ n, DirectedMultigraph (V n)} :
    HasDirectedMeanFieldMixing G ↔
      Tendsto (fun n : ℕ ↦ (1 + (G n).maxExitRate * (G n).rwMixingTime) * (G n).maxStationaryMass)
        atTop (𝓝 0) := Iff.rfl

/-- Under `HasDirectedMeanFieldMixing`, both $\pi_{\max}(G_n) \to 0$ and $\pi_\Delta(G_n) \to 0$
along any sequence of nonempty strongly connected networks with positive out-degrees. -/
theorem HasDirectedMeanFieldMixing.tendsto_maxStationaryMass_and_diagStationaryMass
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {G : ∀ n, DirectedMultigraph (V n)} (hmf : HasDirectedMeanFieldMixing G)
    (hconn : ∀ n, (G n).IsStronglyConnected) (hpos : ∀ n, (G n).HasPosOutDeg) :
    Tendsto (fun n : ℕ ↦ (G n).maxStationaryMass) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (G n).diagStationaryMass) atTop (𝓝 0) := by
  have hmax_nn : ∀ n : ℕ, 0 ≤ (G n).maxStationaryMass := fun n ↦
    ((G n).isProbDist_rwStationaryDist (hconn n) (hpos n)).nonneg (Classical.arbitrary (V n))
      |>.trans ((G n).rwStationaryDist_le_maxStationaryMass _)
  have hmax_le : ∀ n : ℕ, (G n).maxStationaryMass ≤
      (1 + (G n).maxExitRate * (G n).rwMixingTime) * (G n).maxStationaryMass := fun n ↦ by
    have hq_nn : 0 ≤ (G n).maxExitRate * (G n).rwMixingTime :=
      mul_nonneg ((G n).maxExitRate_mem_Icc (hpos n)).1 (G n).rwMixingTime_nonneg
    nlinarith [hmax_nn n]
  have ht_max : Tendsto (fun n : ℕ ↦ (G n).maxStationaryMass) atTop (𝓝 0) :=
    squeeze_zero hmax_nn hmax_le hmf
  exact ⟨ht_max, squeeze_zero (fun n ↦ ((G n).diagStationaryMass_pos
    ((G n).isProbDist_rwStationaryDist (hconn n) (hpos n))).le)
    (fun n ↦ (G n).diagStationaryMass_le_maxStationaryMass
      ((G n).isProbDist_rwStationaryDist (hconn n) (hpos n))) ht_max⟩

end MeanFieldConditions


end Papers.arxiv_2506_12169

end
