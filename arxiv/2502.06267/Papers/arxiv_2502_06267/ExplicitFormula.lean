module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06267.BenchmarkExamples
public import Papers.arxiv_2502_06267.RegularityDifferentiability
public import Papers.arxiv_2502_06267.StateRepresentation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Formula for the Optimal Effort Profile and Discontinuity Characterization

This module derives the explicit analytical characterization of the optimal cumulative effort
profile $\alpha_{\mathrm{opt}}$ and its derivative $\eta_{\mathrm{opt}}$ for Gavish and Katriel,
*"Optimal regulation in a periodic environment: insights from a simple model"*
(`arXiv:2502.06267v2`, §§3.2, 3.3, 4.3, and 4.6) under standard Lean axioms.

## Main declarations

- `etaStar`: the analytical active-regime effort rate $\eta^*(t)$.
- `optControl_stateOp_hasDerivAt_ae_on_subinterval`: almost-everywhere ODE verification for
  $\mathcal{S}[\alpha_{\mathrm{opt}}]$ and $\alpha_{\mathrm{opt}}'$ on closed subintervals of
  $U = \mathbb{R} \setminus D$.
- `optControl_stateOp_eq_on_activeSupport`: pointwise active-support state representation
  $\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t) / w(t)}$ for all
  $t \in U \cap \Omega(\alpha_{\mathrm{opt}})$.
- `optControl_piecewise_explicit_deriv`: explicit derivative formula for $\alpha_{\mathrm{opt}}$
  almost everywhere on $U$ under piecewise-regular data.
- `optControl_discontinuous_characterization`: complete characterization of the piecewise-regular
  problem, combining the explicit formula on $U$, exclusion of upward jumps $D_+$, and jump
  laws at two-sided limit points of $D_-$.
- `mainLambda`, `etaOpt`, `mainLambda_eq_optStateMultiplier`, `mainLambda_pos`,
  `optControl_continuous_characterization`: explicit multiplier $\lambda > 0$, active density
  $\eta_{\mathrm{opt}}$, integral reconstruction $\alpha_{\mathrm{opt}}(t) = \int_0^t
  \eta_{\mathrm{opt}}(s)\,ds$, and pointwise state equation.
- `cosineInflow_continuous_characterization`, `sawtoothUpInflow_discontinuous_characterization`,
  `stepInflow_discontinuous_characterization`: instantiations on the benchmark inflow profiles.

## Source correspondence

- `PeriodicControl_preprint.tex`, §4.3:
  `optControl_stateOp_hasDerivAt_ae_on_subinterval`, `optControl_stateOp_eq_on_activeSupport`,
  `optControl_piecewise_explicit_deriv`.
- `PeriodicControl_preprint.tex`, §3.3 and §4.6 (`\label{th:discont}`, `\label{eq:ef1}`–
  `\label{eq:sjump}`): `optControl_discontinuous_characterization`.
- `PeriodicControl_preprint.tex`, §3.2 and §4.3 (`\label{th:main}`, `\label{eq:alphae}`–
  `\label{eq:cc}`): `mainLambda`, `etaStar`, `etaOpt`, `mainLambda_eq_optStateMultiplier`,
  `mainLambda_pos`, `optControl_continuous_characterization`.
- `PeriodicControl_preprint.tex`, §§3.2, 3.3: `cosineInflow_continuous_characterization`,
  `sawtoothUpInflow_discontinuous_characterization`, `stepInflow_discontinuous_characterization`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### Explicit active-regime density and piecewise-regular ODE helpers -/

/-- The analytical active-regime effort rate
$\eta^*(t) = \tfrac{1}{\lambda}\sqrt{w(t)c(t)} - \tfrac{1}{2}[\ln(c(t)/w(t))]' - \delta$. -/
def etaStar (δ lam : ℝ) (c w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / lam) * Real.sqrt (w t * c t) -
    (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ

lemma etaStar_def (δ lam : ℝ) (c w : ℝ → ℝ) :
    etaStar δ lam c w = fun t ↦
      (1 / lam) * Real.sqrt (w t * c t) -
        (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ := by rfl

@[simp]
lemma etaStar_apply (δ lam : ℝ) (c w : ℝ → ℝ) (t : ℝ) :
    etaStar δ lam c w t =
      (1 / lam) * Real.sqrt (w t * c t) -
        (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ := by rfl

private lemma isPiecewiseRegularData_diff_on_compl {T : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) :
    ∃ S : Set ℝ, S.Countable ∧
      (∀ t ∈ (jumpDiscontinuitySet c w)ᶜ \ S,
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ w t) ∧
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ (jumpDiscontinuitySet c w)ᶜ →
        AbsolutelyContinuousOnInterval c a b ∧ AbsolutelyContinuousOnInterval w a b) := by
  obtain ⟨_, _, _, S, hS_count, hS_prop⟩ := (isPiecewiseRegularData_iff T c w).mp hp
  refine ⟨S, hS_count, fun t ⟨htU, htS⟩ ↦ ?_, fun a b hab hsub ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hp.isOpen_compl_jumpDiscontinuitySet t htU
    have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ (jumpDiscontinuitySet c w)ᶜ :=
      fun x hx ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hS_prop (t - ε / 2) (t + ε / 2) (by linarith) hsub).2.2 t
      ⟨⟨by linarith, by linarith⟩, htS⟩
  · exact ⟨(hS_prop a b hab hsub).1, (hS_prop a b hab hsub).2.1⟩

private lemma piecewise_continuousOn_compl {T : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) :
    ContinuousOn c (jumpDiscontinuitySet c w)ᶜ ∧ ContinuousOn w (jumpDiscontinuitySet c w)ᶜ :=
  ⟨fun _ ht ↦ (hp.continuousAt_of_notMem ht).1.continuousWithinAt,
   fun _ ht ↦ (hp.continuousAt_of_notMem ht).2.continuousWithinAt⟩

/-- Under `IsPiecewiseRegularData`, both `optControl` and the optimal state `stateOp` are
absolutely continuous on every closed subinterval `[a, b]` contained in the continuity locus
$U = \mathbb{R} \setminus D$. -/
theorem optControl_ac_on_subinterval_of_isPiecewiseRegularData {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ (jumpDiscontinuitySet c w)ᶜ) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    AbsolutelyContinuousOnInterval α_opt a b ∧
      AbsolutelyContinuousOnInterval (stateOp T δ ηBar c α_opt) a b := by
  obtain ⟨S, hS_count, hS_diff, hS_ac⟩ := isPiecewiseRegularData_diff_on_compl hp
  obtain ⟨hc_cont, hw_cont⟩ := piecewise_continuousOn_compl hp
  exact optControl_ac_on_subinterval hp.toIsExistenceData hδ hη
    hp.isOpen_compl_jumpDiscontinuitySet hc_cont hw_cont
    (fun t ht ↦ (hp.pos_of_notMem ht).1) (fun t ht ↦ (hp.pos_of_notMem ht).2)
    hS_count (fun t ht ↦ (hS_diff t ht).1) (fun t ht ↦ (hS_diff t ht).2)
    hab hsub (hS_ac a b hab hsub).1 (hS_ac a b hab hsub).2

private lemma stateOp_hasDerivAt_of_differentiableAt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T)
    {t : ℝ} (hc : ContinuousAt c t) (hα : DifferentiableAt ℝ α t) :
    HasDerivAt (stateOp T δ ηBar c α) (c t - (deriv α t + δ) * stateOp T δ ηBar c α t) t := by
  have hT := h.period_pos
  let D : ℝ := 1 - Real.exp (-(ηBar + δ) * T)
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  have hlin : HasDerivAt (fun x ↦ -(α x) - δ * x) (-(deriv α t + δ)) t :=
    (hα.hasDerivAt.fun_neg.fun_sub ((hasDerivAt_id t).const_mul δ)).congr_deriv (by ring)
  have hexp_d : HasDerivAt (fun x ↦ Real.exp (-(α x) - δ * x) / D)
      ((-(deriv α t + δ) * Real.exp (-(α t) - δ * t)) / D) t :=
    (hlin.exp.div_const D).congr_deriv (by ring)
  have hfwd_d := hasDerivAt_forwardStateInt (δ := δ) (ηBar := ηBar) h α hc hα.continuousAt
  have hprod := hexp_d.fun_mul hfwd_d
  rw [show (fun x ↦ Real.exp (-(α x) - δ * x) / D * forwardStateInt T δ ηBar c α x) =
      stateOp T δ ηBar c α from funext fun x ↦ (stateOp_eq_forwardStateInt T δ ηBar c α x).symm]
    at hprod
  refine hprod.congr_deriv ?_
  have hexp_cancel : Real.exp (-(α t) - δ * t) * Real.exp (α t + δ * t) = 1 := by
    rw [← Real.exp_add, show -(α t) - δ * t + (α t + δ * t) = 0 by ring, Real.exp_zero]
  rw [stateOp_eq_forwardStateInt]
  change (-(deriv α t + δ) * Real.exp (-(α t) - δ * t)) / D * forwardStateInt T δ ηBar c α t +
      Real.exp (-(α t) - δ * t) / D * (D * (c t * Real.exp (α t + δ * t))) =
    c t - (deriv α t + δ) *
      (Real.exp (-(α t) - δ * t) / D * forwardStateInt T δ ηBar c α t)
  calc (-(deriv α t + δ) * Real.exp (-(α t) - δ * t)) / D * forwardStateInt T δ ηBar c α t +
        Real.exp (-(α t) - δ * t) / D * (D * (c t * Real.exp (α t + δ * t)))
      = -(deriv α t + δ) * (Real.exp (-(α t) - δ * t) / D * forwardStateInt T δ ηBar c α t) +
          (D / D) * (Real.exp (-(α t) - δ * t) * Real.exp (α t + δ * t)) * c t := by ring
    _ = c t - (deriv α t + δ) *
          (Real.exp (-(α t) - δ * t) / D * forwardStateInt T δ ηBar c α t) := by
        rw [div_self hD_ne, hexp_cancel]; ring

/-- Along any closed subinterval `[a, b]` of $U = \mathbb{R} \setminus D$, both
$\alpha_{\mathrm{opt}}$ and $\mathcal{S}[\alpha_{\mathrm{opt}}]$ are absolutely continuous and
satisfy $\mathcal{S}[\alpha_{\mathrm{opt}}]'(t) = c(t) - (\alpha_{\mathrm{opt}}'(t) + \delta)
\mathcal{S}[\alpha_{\mathrm{opt}}](t)$ almost everywhere on `(a, b)`. -/
theorem optControl_stateOp_hasDerivAt_ae_on_subinterval {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ (jumpDiscontinuitySet c w)ᶜ) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    let S_opt := stateOp T δ ηBar c α_opt
    AbsolutelyContinuousOnInterval α_opt a b ∧
      AbsolutelyContinuousOnInterval S_opt a b ∧
      (∀ᵐ t ∂volume, t ∈ Ioo a b →
        HasDerivAt S_opt (c t - (deriv α_opt t + δ) * S_opt t) t) ∧
      (∀ᵐ t ∂volume, t ∈ Ioo a b →
        deriv α_opt t = c t / S_opt t - deriv S_opt t / S_opt t - δ) := by
  have h := hp.toIsExistenceData
  let α_opt := optControl T δ ηBar c w h hδ hη
  let S_opt := stateOp T δ ηBar c α_opt
  obtain ⟨hα_ac, hS_ac⟩ :=
    optControl_ac_on_subinterval_of_isPiecewiseRegularData hp hδ hη hab hsub
  obtain ⟨S, hS_count, hS_diff, _⟩ := isPiecewiseRegularData_diff_on_compl hp
  obtain ⟨hc_cont, hw_cont⟩ := piecewise_continuousOn_compl hp
  obtain ⟨E, hE_count, hE_diff⟩ := optControl_differentiable_off_countable h hδ hη
    hp.isOpen_compl_jumpDiscontinuitySet hc_cont hw_cont
    (fun t ht ↦ (hp.pos_of_notMem ht).1) (fun t ht ↦ (hp.pos_of_notMem ht).2)
    hS_count (fun t ht ↦ (hS_diff t ht).1) (fun t ht ↦ (hS_diff t ht).2)
  have hae_ode : ∀ᵐ t ∂volume, t ∈ Ioo a b →
      HasDerivAt S_opt (c t - (deriv α_opt t + δ) * S_opt t) t := by
    filter_upwards [hE_count.ae_notMem volume] with t htE ht_Ioo
    have htU : t ∈ (jumpDiscontinuitySet c w)ᶜ := hsub (Ioo_subset_Icc_self ht_Ioo)
    exact stateOp_hasDerivAt_of_differentiableAt h hδ hη α_opt
      (hp.continuousAt_of_notMem htU).1 (hE_diff t ⟨htU, htE⟩).2.1
  have hae_sol : ∀ᵐ t ∂volume, t ∈ Ioo a b →
      deriv α_opt t = c t / S_opt t - deriv S_opt t / S_opt t - δ := by
    filter_upwards [hae_ode] with t ht_ode ht_Ioo
    have hS_pos : 0 < S_opt t := stateOp_pos_all h hδ hη α_opt (optControl_apply_period h hδ hη) t
    have hS_d := (ht_ode ht_Ioo).deriv
    field_simp [hS_pos.ne']; linarith
  exact ⟨hα_ac, hS_ac, hae_ode, hae_sol⟩

/-! ### Positive density of active support and pointwise state representation -/

private lemma volume_Ioo_inter_activeSupport_pos_of_mem {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (htU : t ∉ jumpDiscontinuitySet c w)
    (ht_supp : t ∈ (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport)
    {ε : ℝ} (hε : 0 < ε) :
    0 < volume (Ioo (t - ε) (t + ε) ∩
      (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport) := by
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hp.isOpen_compl_jumpDiscontinuitySet t htU
  let ε' := min (ε / 2) (r / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hr)
  have hsub_U : Icc (t - ε') (t + ε') ⊆ (jumpDiscontinuitySet c w)ᶜ := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : ε' ≤ r / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hα_ac := (optControl_ac_on_subinterval_of_isPiecewiseRegularData hp hδ hη
    (by linarith : t - ε' ≤ t + ε') hsub_U).1
  have hint_pos : 0 < ∫ s in (t - ε')..(t + ε'), deriv α_opt s := by
    rw [hα_ac.integral_deriv_eq_sub]
    exact (α_opt.mem_activeSupport_iff t).mp ht_supp ε' hε'
  have hsub_Ioo : Ioo (t - ε') (t + ε') ⊆ Ioo (t - ε) (t + ε) := by
    have hle : ε' ≤ ε / 2 := min_le_left _ _
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_inter_left _ hsub_Ioo))
  by_contra hle
  have hzero : volume (Ioo (t - ε') (t + ε') ∩ α_opt.activeSupport) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hzero_Ioc : volume (Ioc (t - ε') (t + ε') ∩ α_opt.activeSupport) = 0 := by
    have hcov : Ioc (t - ε') (t + ε') ∩ α_opt.activeSupport ⊆
        (Ioo (t - ε') (t + ε') ∩ α_opt.activeSupport) ∪ {t + ε'} := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1.2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨hs.1.1, hlt⟩, hs.2⟩
    refine measure_mono_null hcov ?_
    rw [measure_union_null_iff]
    exact ⟨hzero, Real.volume_singleton⟩
  have hae_not : ∀ᵐ s ∂(volume.restrict (Ioc (t - ε') (t + ε'))), s ∉ α_opt.activeSupport := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    simpa [not_not, inter_comm] using hzero_Ioc
  have hae_zero : deriv α_opt =ᵐ[volume.restrict (Ioc (t - ε') (t + ε'))] 0 :=
    hae_not.mono fun s hs ↦ (α_opt.hasDerivAt_zero_of_notMem_activeSupport hs).deriv
  have hint_zero : ∫ s in (t - ε')..(t + ε'), deriv α_opt s = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hae_zero]
    simp only [Pi.zero_apply, integral_zero]
  linarith

private lemma volume_activeSupport_inter_Ico_pos_of_mem {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (htU : t ∉ jumpDiscontinuitySet c w)
    (ht_supp : t ∈ (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport) :
    0 < volume
      ((optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport ∩ Ico 0 T) := by
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  have hpos_all : 0 < volume α_opt.activeSupport :=
    (volume_Ioo_inter_activeSupport_pos_of_mem hp hδ hη htU ht_supp zero_lt_one).trans_le
      (measure_mono inter_subset_right)
  by_contra hle
  have hzero : volume (α_opt.activeSupport ∩ Ico 0 T) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hsub : α_opt.activeSupport ⊆
      ⋃ k : ℤ, (fun s ↦ s + (k : ℝ) * T) ⁻¹' (α_opt.activeSupport ∩ Ico 0 T) := fun s hs ↦ by
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hp.period_pos s 0
    exact mem_iUnion.mpr ⟨k, (α_opt.add_zsmul_period_mem_activeSupport_iff s k).mpr hs,
      by simpa [zsmul_eq_mul] using hk.1⟩
  have hnull : volume α_opt.activeSupport = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k ↦ by
      rw [measure_preimage_add_right volume ((k : ℝ) * T), hzero])
  exact hpos_all.ne' hnull

/-- Pointwise active-support state representation: under `IsPiecewiseRegularData`, the identity
$\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t) / w(t)}$ holds at **every** point
$t \in (\mathbb{R} \setminus D) \cap \Omega(\alpha_{\mathrm{opt}})$, where
$\lambda = \mathrm{optStateMultiplier} > 0$. -/
theorem optControl_stateOp_eq_on_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    ∀ t ∈ (jumpDiscontinuitySet c w)ᶜ ∩ α_opt.activeSupport,
      stateOp T δ ηBar c α_opt t =
        optStateMultiplier T δ ηBar c w hp hδ hη * Real.sqrt (c t / w t) := by
  have h := hp.toIsExistenceData
  let α_opt := optControl T δ ηBar c w h hδ hη
  let S_opt := stateOp T δ ηBar c α_opt
  let lam := optStateMultiplier T δ ηBar c w hp hδ hη
  dsimp only
  intro t ⟨htU, ht_supp⟩
  let Bad : Set ℝ :=
    {s : ℝ | ¬(s ∈ α_opt.activeSupport → S_opt s = lam * Real.sqrt (c s / w s))}
  have hBad : volume Bad = 0 :=
    ae_iff.mp (optControl_stateOp_ae_eq_on_activeSupport hp hδ hη)
  have hex : ∀ n : ℕ, ∃ s ∈ Ioo (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1)),
      s ∈ α_opt.activeSupport ∧ S_opt s = lam * Real.sqrt (c s / w s) := fun n ↦ by
    have hε_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hvol := volume_Ioo_inter_activeSupport_pos_of_mem hp hδ hη htU ht_supp hε_pos
    by_contra! hno
    have hsub : Ioo (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1)) ∩ α_opt.activeSupport ⊆
        Bad := fun s ⟨hs_Ioo, hs_supp⟩ h_imp ↦ hno s hs_Ioo hs_supp (h_imp hs_supp)
    exact hvol.ne' (measure_mono_null hsub hBad)
  choose s hs_Ioo hs_supp hs_eq using hex
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hdiv : 1 / ((n : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hN
    exact ⟨by linarith [(hs_Ioo n).1], by linarith [(hs_Ioo n).2]⟩
  obtain ⟨hc_cont, hw_cont⟩ := hp.continuousAt_of_notMem htU
  have hw_pos := (hp.pos_of_notMem htU).2
  have hS_cont : ContinuousAt S_opt t :=
    optControl_stateOp_continuousAt_of_mem_activeSupport h hδ hη ht_supp hc_cont hw_cont
      (hp.pos_of_notMem htU).1 hw_pos
  have hR_cont : ContinuousAt (fun x ↦ lam * Real.sqrt (c x / w x)) t :=
    continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp (hc_cont.div hw_cont hw_pos.ne'))
  exact tendsto_nhds_unique (hS_cont.tendsto.comp hs_tend)
    ((hR_cont.tendsto.comp hs_tend).congr fun n ↦ (hs_eq n).symm)

/-! ### Explicit formula on the continuity locus and `th:discont` -/

/-- Explicit active-regime derivative formula on the continuity locus: under
`IsPiecewiseRegularData`, $\alpha_{\mathrm{opt}}$ is differentiable on
$U = \mathbb{R} \setminus D$ outside a countable set, absolutely continuous on every closed
subinterval of $U$, and satisfies $\alpha_{\mathrm{opt}}'(t) = \mathbf{1}_\Omega(t) \eta^*(t)$
for almost every $t \in U$ with $\lambda = \mathrm{optStateMultiplier}$. -/
theorem optControl_piecewise_explicit_deriv {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let U := (jumpDiscontinuitySet c w)ᶜ
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    let lam := optStateMultiplier T δ ηBar c w hp hδ hη
    (∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ U \ E, DifferentiableAt ℝ α_opt t) ∧
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval α_opt a b) ∧
      (∀ᵐ t ∂volume, t ∈ U →
        deriv α_opt t = α_opt.activeSupport.indicator (etaStar δ lam c w) t) := by
  have h := hp.toIsExistenceData
  let U := (jumpDiscontinuitySet c w)ᶜ
  let α_opt := optControl T δ ηBar c w h hδ hη
  let S_opt := stateOp T δ ηBar c α_opt
  let lam := optStateMultiplier T δ ηBar c w hp hδ hη
  have hlam_pos : 0 < lam := optStateMultiplier_pos hp hδ hη
  obtain ⟨S, hS_count, hS_diff, _⟩ := isPiecewiseRegularData_diff_on_compl hp
  obtain ⟨hc_cont, hw_cont⟩ := piecewise_continuousOn_compl hp
  obtain ⟨E, hE_count, hE_diff⟩ := optControl_differentiable_off_countable h hδ hη
    hp.isOpen_compl_jumpDiscontinuitySet hc_cont hw_cont
    (fun t ht ↦ (hp.pos_of_notMem ht).1) (fun t ht ↦ (hp.pos_of_notMem ht).2)
    hS_count (fun t ht ↦ (hS_diff t ht).1) (fun t ht ↦ (hS_diff t ht).2)
  let g : ℝ → ℝ := fun s ↦ lam * Real.sqrt (c s / w s)
  let A : Set ℝ := U ∩ α_opt.activeSupport
  have hfg : EqOn S_opt g A := optControl_stateOp_eq_on_activeSupport hp hδ hη
  have hf_d : ∀ᵐ t ∂volume, t ∈ A →
      HasDerivAt S_opt (c t - (deriv α_opt t + δ) * S_opt t) t := by
    filter_upwards [hE_count.ae_notMem volume] with t htE ⟨htU, _⟩
    exact stateOp_hasDerivAt_of_differentiableAt h hδ hη α_opt
      (hp.continuousAt_of_notMem htU).1 (hE_diff t ⟨htU, htE⟩).2.1
  have hg_d : ∀ᵐ t ∂volume, t ∈ A →
      HasDerivAt g (g t * ((1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t)) t := by
    filter_upwards [hS_count.ae_notMem volume] with t htS ⟨htU, _⟩
    obtain ⟨hc_d, hw_d⟩ := hS_diff t ⟨htU, htS⟩
    obtain ⟨hc_pos, hw_pos⟩ := hp.pos_of_notMem htU
    have hr_d : HasDerivAt (fun s ↦ c s / w s) (deriv (fun s ↦ c s / w s) t) t :=
      (hc_d.div hw_d hw_pos.ne').hasDerivAt
    have hr_pos : 0 < c t / w t := div_pos hc_pos hw_pos
    have hlog_d : HasDerivAt (fun s ↦ Real.log (c s / w s))
        (deriv (fun s ↦ c s / w s) t / (c t / w t)) t := hr_d.log hr_pos.ne'
    have hsqrt_d : HasDerivAt g (lam * (deriv (fun s ↦ c s / w s) t /
        (2 * Real.sqrt (c t / w t)))) t :=
      (hr_d.sqrt hr_pos.ne').const_mul lam
    refine hsqrt_d.congr_deriv ?_
    rw [hlog_d.deriv]
    have hsq : Real.sqrt (c t / w t) ^ 2 = c t / w t := Real.sq_sqrt hr_pos.le
    have hs_ne : Real.sqrt (c t / w t) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    dsimp only [g]
    field_simp [hs_ne, hr_pos.ne']
    rw [hsq]
    field_simp [hw_pos.ne']
  have hderiv_eq := ae_hasDerivAt_eq_of_eqOn hfg hf_d hg_d
  refine ⟨⟨E, hE_count, fun t ht ↦ (hE_diff t ht).2.1⟩, fun a b hab hsub ↦
    (optControl_ac_on_subinterval_of_isPiecewiseRegularData hp hδ hη hab hsub).1, ?_⟩
  filter_upwards [hE_count.ae_notMem volume, hderiv_eq] with t htE h_eq htU
  by_cases ht_supp : t ∈ α_opt.activeSupport
  · rw [indicator_of_mem ht_supp, etaStar_apply]
    have hS_eq : S_opt t = lam * Real.sqrt (c t / w t) :=
      optControl_stateOp_eq_on_activeSupport hp hδ hη t ⟨htU, ht_supp⟩
    have h_ode := h_eq ⟨htU, ht_supp⟩
    dsimp only [g] at h_ode
    rw [hS_eq] at h_ode
    obtain ⟨hc_pos, hw_pos⟩ := hp.pos_of_notMem htU
    have hsc_ne : Real.sqrt (c t) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    have hsw_ne : Real.sqrt (w t) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    have hs_ne : Real.sqrt (c t / w t) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hc_pos hw_pos)).ne'
    have hdiv_eq : c t / (lam * Real.sqrt (c t / w t)) = (1 / lam) * Real.sqrt (w t * c t) := by
      rw [Real.sqrt_div hc_pos.le, Real.sqrt_mul hw_pos.le]
      have hsq_c : Real.sqrt (c t) ^ 2 = c t := Real.sq_sqrt hc_pos.le
      field_simp [hlam_pos.ne', hsc_ne, hsw_ne]
      rw [hsq_c]
    have h_mul : c t / (lam * Real.sqrt (c t / w t)) - (deriv α_opt t + δ) =
        (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t := by
      field_simp [hlam_pos.ne', hs_ne]; linarith
    linarith
  · rw [indicator_of_notMem ht_supp]
    exact (α_opt.hasDerivAt_zero_of_notMem_activeSupport ht_supp).deriv

/-- Piecewise-regular characterization: under `IsPiecewiseRegularData`,
$\alpha_{\mathrm{opt}}$ is differentiable on $U = \mathbb{R} \setminus D$ outside a countable set,
absolutely continuous on every closed subinterval of $U$, satisfies the explicit a.e. derivative
formula with multiplier $\lambda = \mathrm{optStateMultiplier} > 0$, avoids every upward jump
$t \in D_+$, and has exact jump laws at every two-sided active-support limit point $t \in D_-$. -/
theorem optControl_discontinuous_characterization {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let U := (jumpDiscontinuitySet c w)ᶜ
    let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
    let S_opt := stateOp T δ ηBar c α_opt
    let lam := optStateMultiplier T δ ηBar c w hp hδ hη
    (∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ U \ E, DifferentiableAt ℝ α_opt t) ∧
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval α_opt a b) ∧
      (0 < lam ∧
        ∀ᵐ t ∂volume, t ∈ U →
          deriv α_opt t = α_opt.activeSupport.indicator (etaStar δ lam c w) t) ∧
      (∀ t ∈ upwardJumps c w, t ∉ α_opt.activeSupport) ∧
      (∀ t ∈ downwardJumps c w,
        t ∈ closure (α_opt.activeSupport ∩ Ioi t) ∩ closure (α_opt.activeSupport ∩ Iio t) →
          t ∈ α_opt.activeSupport ∧
            Tendsto α_opt (𝓝[>] t) (𝓝 (rightLim α_opt t)) ∧
            Tendsto α_opt (𝓝[<] t) (𝓝 (leftLim α_opt t)) ∧
            rightLim α_opt t = α_opt t ∧
            rightLim α_opt t - leftLim α_opt t =
              (1 / 2 : ℝ) * Real.log (leftLim (costRatio c w) t / rightLim (costRatio c w) t) ∧
            α_opt t - leftLim α_opt t =
              (1 / 2 : ℝ) * Real.log (leftLim (costRatio c w) t / rightLim (costRatio c w) t) ∧
            0 < rightLim α_opt t - leftLim α_opt t ∧
            Tendsto S_opt (𝓝[>] t) (𝓝 (rightLim S_opt t)) ∧
            Tendsto S_opt (𝓝[<] t) (𝓝 (leftLim S_opt t)) ∧
            rightLim S_opt t = S_opt t ∧
            0 < rightLim S_opt t ∧
            0 < leftLim S_opt t ∧
            rightLim S_opt t / leftLim S_opt t =
              Real.sqrt (rightLim (costRatio c w) t / leftLim (costRatio c w) t) ∧
            rightLim S_opt t / leftLim S_opt t < 1) := by
  obtain ⟨hE, hAC, hAE⟩ := optControl_piecewise_explicit_deriv hp hδ hη
  refine ⟨hE, hAC, ⟨optStateMultiplier_pos hp hδ hη, hAE⟩,
    fun _ ht ↦ notMem_activeSupport_of_mem_upwardJumps hp hδ hη ht,
    fun _ ht ht_lim ↦ jump_of_mem_downwardJumps_of_two_sided_limit hp hδ hη ht ht_lim⟩

/-! ### Smooth regular characterization -/

/-- Explicit active-support multiplier $\lambda$ in the smooth regular case. -/
def mainLambda (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) : ℝ :=
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  let Ω := α_opt.activeSupport
  (∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t)) /
    (T * ηBar + δ * (volume (Ω ∩ Ico 0 T)).toReal +
      (1 / 2 : ℝ) * ∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t)

lemma mainLambda_def (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    mainLambda T δ ηBar c w hr hδ hη =
      let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
      let Ω := α_opt.activeSupport
      (∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t)) /
        (T * ηBar + δ * (volume (Ω ∩ Ico 0 T)).toReal +
          (1 / 2 : ℝ) * ∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t) := by rfl

/-- The explicit optimal effort rate $\eta_{\mathrm{opt}}(t) = \mathbf{1}_\Omega(t) \eta^*(t)$
under `IsRegularData`. -/
def etaOpt (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (t : ℝ) : ℝ :=
  (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport.indicator
    (etaStar δ (mainLambda T δ ηBar c w hr hδ hη) c w) t

lemma etaOpt_def (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    etaOpt T δ ηBar c w hr hδ hη =
      (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport.indicator
        (etaStar δ (mainLambda T δ ηBar c w hr hδ hη) c w) := by rfl

lemma etaOpt_apply (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (t : ℝ) :
    etaOpt T δ ηBar c w hr hδ hη t =
      (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport.indicator
        (etaStar δ (mainLambda T δ ηBar c w hr hδ hη) c w) t := by rfl

@[simp]
lemma etaOpt_of_mem (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∈ (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport) :
    etaOpt T δ ηBar c w hr hδ hη t =
      etaStar δ (mainLambda T δ ηBar c w hr hδ hη) c w t := by
  rw [etaOpt_apply, indicator_of_mem ht]

@[simp]
lemma etaOpt_of_notMem (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht : t ∉ (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport) :
    etaOpt T δ ηBar c w hr hδ hη t = 0 := by
  rw [etaOpt_apply, indicator_of_notMem ht]

/-- Under `IsRegularData`, `t ↦ Real.log (c t / w t)` is absolutely continuous on every closed
interval `[a, b]`. -/
lemma IsRegularData.ac_log_costRatio {T : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w)
    (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.log (c t / w t)) a b :=
  ((hr.c_ac_on a b).div (hr.w_ac_on a b) fun t _ ↦ (hr.w_pos t).ne').log
    fun t _ ↦ (div_pos (hr.c_pos t) (hr.w_pos t)).ne'

/-- Under `IsRegularData`, the integral of `[ln(c / w)]'` over one period `[0, T]` vanishes. -/
lemma IsRegularData.integral_deriv_log_costRatio_period_eq_zero {T : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) :
    ∫ t in (0 : ℝ)..T, deriv (fun s ↦ Real.log (c s / w s)) t = 0 := by
  have hcT : c T = c 0 := zero_add T ▸ hr.c_periodic 0
  have hwT : w T = w 0 := zero_add T ▸ hr.w_periodic 0
  rw [(hr.ac_log_costRatio 0 T).integral_deriv_eq_sub, hcT, hwT, sub_self]

/-- Under `IsRegularData`, the closed-form multiplier `mainLambda` coincides with
`optStateMultiplier`. -/
theorem mainLambda_eq_optStateMultiplier {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    mainLambda T δ ηBar c w hr hδ hη =
      optStateMultiplier T δ ηBar c w hr.toIsPiecewiseRegularData hδ hη := by
  have hT := hr.period_pos
  have hp := hr.toIsPiecewiseRegularData
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  let Ω := α_opt.activeSupport
  let lam := optStateMultiplier T δ ηBar c w hp hδ hη
  have hlam_pos : 0 < lam := optStateMultiplier_pos hp hδ hη
  have hα_ac : AbsolutelyContinuousOnInterval α_opt 0 T :=
    (optControl_ac_of_isRegularData hr hδ hη 0 T).1
  have hα_per : α_opt T = T * ηBar := optControl_apply_period hr.toIsExistenceData hδ hη
  have h_total : T * ηBar = ∫ t in (0 : ℝ)..T, deriv α_opt t := by
    rw [hα_ac.integral_deriv_eq_sub, hα_per, α_opt.apply_zero, sub_zero]
  have h_ae := (optControl_piecewise_explicit_deriv hp hδ hη).2.2
  have h_univ : (jumpDiscontinuitySet c w)ᶜ = univ := by
    rw [hr.jumpDiscontinuitySet_empty, compl_empty]
  have h_ae_all : deriv α_opt =ᵐ[volume] Ω.indicator (etaStar δ lam c w) :=
    h_ae.mono fun t ht ↦ ht (h_univ ▸ mem_univ t)
  have hΩ_meas : MeasurableSet Ω := α_opt.isClosed_activeSupport.measurableSet
  have hIoc_eq_Icc : (Ω ∩ Ioc 0 T : Set ℝ) =ᵐ[volume] Ω ∩ Icc 0 T :=
    EventuallyEqSet.inter EventuallyEqSet.rfl Ioc_ae_eq_Icc
  have hIco_eq_Icc : (Ω ∩ Ico 0 T : Set ℝ) =ᵐ[volume] Ω ∩ Icc 0 T :=
    EventuallyEqSet.inter EventuallyEqSet.rfl Ico_ae_eq_Icc
  have h_vol_eq : volume (Ω ∩ Ico 0 T) = volume (Ω ∩ Icc 0 T) := measure_congr hIco_eq_Icc
  have h_lt_top : volume (Ω ∩ Icc 0 T) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have h1_int : IntegrableOn (fun t ↦ Real.sqrt (w t * c t)) (Ω ∩ Icc 0 T) volume :=
    ((Real.continuous_sqrt.comp (hr.continuous_w.mul
      hr.continuous_c)).continuousOn.integrableOn_Icc).mono_set inter_subset_right
  have h2_int : IntegrableOn (fun t ↦ deriv (fun s ↦ Real.log (c s / w s)) t)
      (Ω ∩ Icc 0 T) volume := by
    have hi : IntegrableOn (deriv (fun s ↦ Real.log (c s / w s))) (Ioc 0 T) volume :=
      (uIoc_of_le hT.le ▸ (intervalIntegrable_iff.mp
        (hr.ac_log_costRatio 0 T).intervalIntegrable_deriv))
    rw [IntegrableOn, ← Measure.restrict_congr_set hIoc_eq_Icc]
    exact hi.mono_set inter_subset_right
  have h3_int : IntegrableOn (fun _ : ℝ ↦ δ) (Ω ∩ Icc 0 T) volume :=
    integrableOn_const (hs := h_lt_top)
  have h_int_eq : T * ηBar =
      (1 / lam) * (∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t)) -
        (1 / 2 : ℝ) * (∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t) -
        δ * (volume (Ω ∩ Ico 0 T)).toReal := by
    rw [h_total, intervalIntegral.integral_of_le hT.le,
      integral_congr_ae (ae_restrict_of_ae h_ae_all),
      setIntegral_indicator hΩ_meas, inter_comm (Ioc 0 T) Ω,
      setIntegral_congr_set hIoc_eq_Icc]
    have h12_int : IntegrableOn
        (fun t ↦ (1 / lam) * Real.sqrt (w t * c t) -
          (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t) (Ω ∩ Icc 0 T) volume :=
      (h1_int.const_mul (1 / lam)).sub (h2_int.const_mul (1 / 2))
    have h_split :
        (fun t ↦ etaStar δ lam c w t) =
          fun t ↦ ((1 / lam) * Real.sqrt (w t * c t) -
            (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t) - δ := by
      ext t; rw [etaStar_apply]
    rw [h_split, integral_sub h12_int h3_int,
      integral_sub (h1_int.const_mul (1 / lam)) (h2_int.const_mul (1 / 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      setIntegral_const, Measure.real_def, smul_eq_mul, h_vol_eq, mul_comm _ δ]
  obtain ⟨t₀, ht₀_supp, _⟩ :=
    α_opt.activeSupport_nonempty_of_period_pos (by linarith [mul_pos hT hη])
  have hvol_pos : 0 < (volume (Ω ∩ Icc 0 T)).toReal := by
    have hIco_pos := volume_activeSupport_inter_Ico_pos_of_mem hp hδ hη
      (by rw [hr.jumpDiscontinuitySet_empty]; exact notMem_empty t₀) ht₀_supp
    rw [h_vol_eq] at hIco_pos
    exact ENNReal.toReal_pos hIco_pos.ne' h_lt_top
  have hN_pos : 0 < ∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t) := by
    have hsqrt_cont : Continuous (fun t ↦ Real.sqrt (w t * c t)) :=
      Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)
    obtain ⟨t₁, ht₁, ht₁_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hsqrt_cont.continuousOn
    let m := Real.sqrt (w t₁ * c t₁)
    have hm_pos : 0 < m := Real.sqrt_pos.mpr (mul_pos (hr.w_pos t₁) (hr.c_pos t₁))
    have hconst_pos : 0 < ∫ _ in Ω ∩ Icc 0 T, m := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]; exact mul_pos hvol_pos hm_pos
    refine hconst_pos.trans_le (setIntegral_mono_ae_restrict (integrableOn_const (hs := h_lt_top))
      h1_int (ae_restrict_of_forall_mem (hΩ_meas.inter measurableSet_Icc)
        fun t ht ↦ ht₁_min ht.2))
  have hD_pos : 0 < T * ηBar + δ * (volume (Ω ∩ Ico 0 T)).toReal +
      (1 / 2 : ℝ) * ∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t := by
    have hmul_pos : 0 < (1 / lam) * ∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t) :=
      mul_pos (one_div_pos.mpr hlam_pos) hN_pos
    linarith
  have h_mul : ∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t) =
      lam * (T * ηBar + δ * (volume (Ω ∩ Ico 0 T)).toReal +
        (1 / 2 : ℝ) * ∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t) := by
    have h1 : lam * (T * ηBar) =
        (∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t)) -
          lam * ((1 / 2 : ℝ) * ∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t) -
          lam * (δ * (volume (Ω ∩ Ico 0 T)).toReal) := by
      calc lam * (T * ηBar)
          = lam * ((1 / lam) * (∫ t in Ω ∩ Icc 0 T, Real.sqrt (w t * c t)) -
              (1 / 2 : ℝ) * (∫ t in Ω ∩ Icc 0 T, deriv (fun s ↦ Real.log (c s / w s)) t) -
              δ * (volume (Ω ∩ Ico 0 T)).toReal) := by rw [h_int_eq]
        _ = _ := by field_simp [hlam_pos.ne']
    linarith
  rw [mainLambda_def]
  dsimp only
  rw [h_mul, mul_div_cancel_right₀ _ hD_pos.ne']

/-- Strict positivity of `mainLambda`. -/
theorem mainLambda_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    0 < mainLambda T δ ηBar c w hr hδ hη := by
  rw [mainLambda_eq_optStateMultiplier hr hδ hη]
  exact optStateMultiplier_pos hr.toIsPiecewiseRegularData hδ hη

/-- Main explicit characterization under `IsRegularData`: the optimal effort profile
$\alpha_{\mathrm{opt}}$ is absolutely continuous on every closed interval, reconstructible by
$\alpha_{\mathrm{opt}}(t) = \int_0^t \eta_{\mathrm{opt}}(s)\,ds$ with
$\alpha_{\mathrm{opt}}' = \eta_{\mathrm{opt}}$ almost everywhere, and satisfies
$\mathcal{S}[\alpha_{\mathrm{opt}}](t) = \lambda \sqrt{c(t) / w(t)}$ at **every** point
$t \in \Omega(\alpha_{\mathrm{opt}})$. -/
theorem optControl_continuous_characterization {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval α_opt a b) ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, etaOpt T δ ηBar c w hr hδ hη s) ∧
      (deriv α_opt =ᵐ[volume] etaOpt T δ ηBar c w hr hδ hη) ∧
      (∀ t ∈ α_opt.activeSupport,
        stateOp T δ ηBar c α_opt t =
          mainLambda T δ ηBar c w hr hδ hη * Real.sqrt (c t / w t)) := by
  have hp := hr.toIsPiecewiseRegularData
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  have h_ae_U := (optControl_piecewise_explicit_deriv hp hδ hη).2.2
  have h_univ : (jumpDiscontinuitySet c w)ᶜ = univ := by
    rw [hr.jumpDiscontinuitySet_empty, compl_empty]
  have hlam_eq := mainLambda_eq_optStateMultiplier hr hδ hη
  have hae_eq : deriv α_opt =ᵐ[volume] etaOpt T δ ηBar c w hr hδ hη := by
    filter_upwards [h_ae_U] with t ht
    rw [etaOpt_apply, hlam_eq]
    exact ht (h_univ ▸ mem_univ t)
  refine ⟨fun a b ↦ (optControl_ac_of_isRegularData hr hδ hη a b).1, fun t ↦ ?_, hae_eq,
    fun t ht ↦ ?_⟩
  · have hα_ac := (optControl_ac_of_isRegularData hr hδ hη 0 t).1
    have h_ftc : ∫ s in (0 : ℝ)..t, deriv α_opt s = α_opt t := by
      rw [hα_ac.integral_deriv_eq_sub, α_opt.apply_zero, sub_zero]
    rw [← h_ftc, intervalIntegral.integral_congr_ae (hae_eq.symm.mono fun s hs _ ↦ hs)]
  · rw [hlam_eq]
    exact optControl_stateOp_eq_on_activeSupport hp hδ hη t
      ⟨by rw [hr.jumpDiscontinuitySet_empty]; exact notMem_empty t, ht⟩

/-! ### Benchmark instantiations and global AC criterion without downward jumps -/

private lemma ac_of_local_ac {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, ∃ r > 0, AbsolutelyContinuousOnInterval f (t - r) (t + r)) :
    AbsolutelyContinuousOnInterval f a b := by
  let S : Set ℝ := {x ∈ Icc a b | AbsolutelyContinuousOnInterval f a x}
  have hS_a : a ∈ S := ⟨⟨le_rfl, hab⟩, AbsolutelyContinuousOnInterval.rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  let s : ℝ := sSup S
  have hs_a : a ≤ s := le_csSup hS_bdd hS_a
  have hs_b : s ≤ b := csSup_le ⟨a, hS_a⟩ fun _ hx ↦ hx.1.2
  obtain ⟨r, hr, h_ac_s⟩ := hloc s ⟨hs_a, hs_b⟩
  have h_ac_as : AbsolutelyContinuousOnInterval f a s := by
    rcases eq_or_lt_of_le hs_a with has_eq | has
    · exact has_eq ▸ AbsolutelyContinuousOnInterval.rfl
    · have hlt : max a (s - r) < s := max_lt has (sub_lt_self s hr)
      obtain ⟨x, hxS, hx_gt⟩ := exists_lt_of_lt_csSup ⟨a, hS_a⟩ hlt
      have hx_le : x ≤ s := le_csSup hS_bdd hxS
      have hsub : uIcc x s ⊆ uIcc (s - r) (s + r) := by
        rw [uIcc_of_le hx_le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (le_trans (le_max_right _ _) hx_gt.le) (by linarith)
      exact hxS.2.trans (h_ac_s.mono hsub)
  have hs_eq : s = b := by
    by_contra hne
    have hsb : s < b := lt_of_le_of_ne hs_b hne
    let y : ℝ := min b (s + r / 2)
    have hsy : s ≤ y := le_min hsb.le (by linarith)
    have hy_mem : y ∈ Icc a b := ⟨hs_a.trans hsy, min_le_left _ _⟩
    have hsub : uIcc s y ⊆ uIcc (s - r) (s + r) := by
      rw [uIcc_of_le hsy, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) (le_trans (min_le_right _ _) (by linarith))
    have hy_S : y ∈ S := ⟨hy_mem, h_ac_as.trans (h_ac_s.mono hsub)⟩
    have hy_le : y ≤ s := le_csSup hS_bdd hy_S
    have hsy_lt : s < y := lt_min hsb (by linarith)
    linarith
  exact hs_eq ▸ h_ac_as

private lemma optControl_ac_everywhere_of_disjoint_activeSupport {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hdisj : ∀ t ∈ jumpDiscontinuitySet c w,
      t ∉ (optControl T δ ηBar c w hp.toIsExistenceData hδ hη).activeSupport)
    (a b : ℝ) :
    AbsolutelyContinuousOnInterval (optControl T δ ηBar c w hp.toIsExistenceData hδ hη) a b := by
  let α_opt := optControl T δ ηBar c w hp.toIsExistenceData hδ hη
  have h_le : ∀ {u v : ℝ}, u ≤ v → AbsolutelyContinuousOnInterval α_opt u v := fun {u v} huv ↦ by
    refine ac_of_local_ac huv fun t _ ↦ ?_
    by_cases htD : t ∈ jumpDiscontinuitySet c w
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
        (α_opt.eventually_eq_const_of_notMem_activeSupport (hdisj t htD))
      refine ⟨r / 2, half_pos hr,
        ((contDiff_const (c := α_opt t)).contDiffOn.absolutelyContinuousOnInterval).congr
          fun s hs ↦ ?_⟩
      rw [uIcc_of_le (by linarith)] at hs
      refine (hball ?_).symm
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hp.isOpen_compl_jumpDiscontinuitySet t htD
      have hsub : Icc (t - r / 2) (t + r / 2) ⊆ (jumpDiscontinuitySet c w)ᶜ :=
        fun s hs ↦ hball <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨r / 2, half_pos hr,
        (optControl_ac_on_subinterval_of_isPiecewiseRegularData hp hδ hη
          (by linarith) hsub).1⟩
  rcases le_total a b with hab | hba
  · exact h_le hab
  · exact (h_le hba).symm

/-- Benchmark instantiation on the smooth cosine inflow: `optControl` is everywhere absolutely
continuous and reconstructed by `etaOpt`, `stateOp` matches `mainLambda * √(cosineInflow t)`
everywhere on the active support, and `etaStar` simplifies to the explicit trigonometric
formula. -/
theorem cosineInflow_continuous_characterization {δ ηBar : ℝ} (hδ : 0 < δ) (hη : 0 < ηBar) :
    let hr := cosineInflow_isRegularData
    let α_opt := optControl 1 δ ηBar cosineInflow (fun _ ↦ 1) hr.toIsExistenceData hδ hη
    let lam := mainLambda 1 δ ηBar cosineInflow (fun _ ↦ 1) hr hδ hη
    0 < lam ∧
      (∀ a b : ℝ, AbsolutelyContinuousOnInterval α_opt a b) ∧
      (∀ t : ℝ,
        α_opt t = ∫ s in (0 : ℝ)..t, etaOpt 1 δ ηBar cosineInflow (fun _ ↦ 1) hr hδ hη s) ∧
      (deriv α_opt =ᵐ[volume] etaOpt 1 δ ηBar cosineInflow (fun _ ↦ 1) hr hδ hη) ∧
      (∀ t ∈ α_opt.activeSupport,
        stateOp 1 δ ηBar cosineInflow α_opt t = lam * Real.sqrt (cosineInflow t)) ∧
      (∀ t : ℝ, etaStar δ lam cosineInflow (fun _ ↦ 1) t =
        (1 / lam) * Real.sqrt (cosineInflow t) -
          (9 * Real.pi * Real.sin (2 * Real.pi * t)) / (10 * cosineInflow t) - δ) := by
  let hr := cosineInflow_isRegularData
  obtain ⟨h_ac, h_int, h_ae, h_st⟩ := optControl_continuous_characterization hr hδ hη
  refine ⟨mainLambda_pos hr hδ hη, h_ac, h_int, h_ae, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · simpa only [div_one] using h_st t ht
  · have hc_d : HasDerivAt cosineInflow
        ((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) t := by
      have h_lin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h_cos : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
          (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := (Real.hasDerivAt_cos _).comp t h_lin
      have h_all := (hasDerivAt_const t (1 : ℝ)).fun_sub (h_cos.const_mul (9 / 10 : ℝ))
      rw [show (fun s : ℝ ↦ 1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * s)) = cosineInflow from
        funext fun s ↦ (cosineInflow_apply s).symm] at h_all
      exact h_all.congr_deriv (by ring)
    have hlog_d : HasDerivAt (fun s ↦ Real.log (cosineInflow s / 1))
        (((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) / cosineInflow t) t := by
      simpa only [div_one] using hc_d.log (cosineInflow_pos t).ne'
    rw [etaStar_apply, one_mul, hlog_d.deriv]
    ring

/-- Benchmark instantiation on the upward-jump sawtooth inflow: $0.5 + k \notin \Omega$ for every
integer $k$, $D_- = \emptyset$, and hence $\alpha_{\mathrm{opt}}$ is globally continuous and
absolutely continuous on every closed interval with explicit a.e. derivative. -/
theorem sawtoothUpInflow_discontinuous_characterization {δ ηBar : ℝ}
    (hδ : 0 < δ) (hη : 0 < ηBar) :
    let hp := sawtoothUpInflow_isPiecewiseRegularData
    let α_opt := optControl 1 δ ηBar sawtoothUpInflow (fun _ ↦ 1) hp.toIsExistenceData hδ hη
    let lam := optStateMultiplier 1 δ ηBar sawtoothUpInflow (fun _ ↦ 1) hp hδ hη
    0 < lam ∧
      (1 / 2 : ℝ) ∉ α_opt.activeSupport ∧
      (∀ k : ℤ, (1 / 2 : ℝ) + k ∉ α_opt.activeSupport) ∧
      (∀ a b : ℝ, AbsolutelyContinuousOnInterval α_opt a b) ∧
      Continuous α_opt ∧
      (∀ᵐ t ∂volume, deriv α_opt t =
        α_opt.activeSupport.indicator (etaStar δ lam sawtoothUpInflow (fun _ ↦ 1)) t) := by
  let hp := sawtoothUpInflow_isPiecewiseRegularData
  let α_opt := optControl 1 δ ηBar sawtoothUpInflow (fun _ ↦ 1) hp.toIsExistenceData hδ hη
  obtain ⟨_, _, ⟨hlam_pos, h_ae⟩, h_up, _⟩ := optControl_discontinuous_characterization hp hδ hη
  have hdisj : ∀ t ∈ jumpDiscontinuitySet sawtoothUpInflow (fun _ ↦ 1),
      t ∉ α_opt.activeSupport := fun t ht ↦ by
    rw [jumpDiscontinuitySet_sawtoothUpInflow] at ht
    exact h_up t (by rw [upwardJumps_sawtoothUpInflow]; exact ht)
  have h_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval α_opt a b :=
    optControl_ac_everywhere_of_disjoint_activeSupport hp hδ hη hdisj
  have h_cont : Continuous α_opt := continuous_iff_continuousAt.mpr fun t ↦
    ((uIcc_of_le (by linarith : t - 1 ≤ t + 1) ▸ (h_ac (t - 1) (t + 1)).continuousOn).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith)))
  have h_all : ∀ k : ℤ, (1 / 2 : ℝ) + k ∉ α_opt.activeSupport := fun k ↦
    h_up _ (by rw [upwardJumps_sawtoothUpInflow]; exact ⟨k, rfl⟩)
  refine ⟨hlam_pos, by simpa using h_all 0, h_all, h_ac, h_cont, ?_⟩
  filter_upwards [h_ae, hp.countable_jumpDiscontinuitySet.ae_notMem volume] with t ht htD
  exact ht htD

/-- Benchmark instantiation on the three-regime step inflow: upward jumps $0.25 + k$ are excluded
from $\Omega(\alpha_{\mathrm{opt}})$, the full discontinuous characterization holds, and on
$(0.25, 0.75)$ the active effort rate reduces to $(1 / \lambda)\sqrt{7/4} - \delta$. -/
theorem stepInflow_discontinuous_characterization {δ ηBar : ℝ} (hδ : 0 < δ) (hη : 0 < ηBar) :
    let hp := stepInflow_isPiecewiseRegularData
    let U := (jumpDiscontinuitySet stepInflow (fun _ ↦ 1))ᶜ
    let α_opt := optControl 1 δ ηBar stepInflow (fun _ ↦ 1) hp.toIsExistenceData hδ hη
    let lam := optStateMultiplier 1 δ ηBar stepInflow (fun _ ↦ 1) hp hδ hη
    0 < lam ∧
      (1 / 4 : ℝ) ∉ α_opt.activeSupport ∧
      (∀ k : ℤ, (1 / 4 : ℝ) + k ∉ α_opt.activeSupport) ∧
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval α_opt a b) ∧
      (∀ᵐ t ∂volume, t ∈ U →
        deriv α_opt t = α_opt.activeSupport.indicator (etaStar δ lam stepInflow (fun _ ↦ 1)) t) ∧
      (∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4),
        etaStar δ lam stepInflow (fun _ ↦ 1) t = (1 / lam) * Real.sqrt (7 / 4) - δ) := by
  let hp := stepInflow_isPiecewiseRegularData
  let α_opt := optControl 1 δ ηBar stepInflow (fun _ ↦ 1) hp.toIsExistenceData hδ hη
  obtain ⟨_, h_ac, ⟨hlam_pos, h_ae⟩, h_up, _⟩ :=
    optControl_discontinuous_characterization hp hδ hη
  have h_all : ∀ k : ℤ, (1 / 4 : ℝ) + k ∉ α_opt.activeSupport := fun k ↦
    h_up _ (by rw [upwardJumps_stepInflow]; exact ⟨k, rfl⟩)
  refine ⟨hlam_pos, by simpa using h_all 0, h_all, h_ac, h_ae, fun t ht ↦ ?_⟩
  have hev : (fun s ↦ Real.log (stepInflow s / 1)) =ᶠ[𝓝 t] fun _ ↦ Real.log (7 / 4) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [stepInflow_of_mem_Ico_mid ⟨hs.1.le, hs.2⟩, div_one]
  have hd : deriv (fun s ↦ Real.log (stepInflow s / 1)) t = 0 :=
    (hasDerivAt_const t (Real.log (7 / 4))).congr_of_eventuallyEq hev |>.deriv
  rw [etaStar_apply, one_mul, stepInflow_of_mem_Ico_mid ⟨ht.1.le, ht.2⟩, hd, mul_zero, sub_zero]

end Papers.arxiv_2502_06267
