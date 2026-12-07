module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.AdmissibleBV
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Sobolev $H^1$ Regularity, Weak Formulation, and $L^2$-Lipschitz Continuity (Lemma 3.2)

First-order Sobolev regularity $(H^1(0, T))^6$ of the control-to-state map $\mathcal{S}$,
distributional weak formulation (`\eqref{eq:weakForm}`) and equivalence with Carathéodory
solutions, and $L^2$-Lipschitz continuity of $\mathcal{S}$ (Lemma 3.2, `\label{lem:CSlip}`) for
Section 3.1 (`\label{sec:OptControl}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`).

## Main declarations

* `Papers.«arxiv-2509.09075».controlToStateH1`,
  `Papers.«arxiv-2509.09075».exists_norm_controlToStateH1_le`: $(H^1(0, T))^6$ lift and uniform
  Sobolev norm bound (`Fin 6 → TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2`).
* `Papers.«arxiv-2509.09075».SatisfiesBehavioralWeakEq`,
  `Papers.«arxiv-2509.09075».IsBehavioralWeakSol`,
  `Papers.«arxiv-2509.09075».isBehavioralWeakSol_iff_isBehavioralCaratheodorySol`: repaired weak
  formulation (`\eqref{eq:weakForm}`) and equivalence with Carathéodory solutions.
* `Papers.«arxiv-2509.09075».exists_lipschitz_L2_controlToState`,
  `Papers.«arxiv-2509.09075».exists_lipschitz_L2_controlToState_admissibleControls`: Lemma 3.2
  (`\label{lem:CSlip}`).

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 3
  (`\label{sec:OptControl}`), lines 327–367. Compiled `\eqref{eq:weakForm}` (line 329) and
  `\eqref{eq:gonnaTakeALimit}` (line 347) omit the integration-by-parts minus sign `-`; see
  `README.md#formalization-notes`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Sobolev $(H^1(0, T))^6$ Lift and Weak Formulation (`\eqref{eq:weakForm}`) -/

private theorem sq_intervalIntegral_le_mul_sq {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T) :
    (∫ t in 0..T, g t) ^ 2 ≤ T * ∫ t in 0..T, g t ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · let A : ℝ := (∫ t in 0..T, g t) / T
    have hnn : 0 ≤ ∫ t in 0..T, (g t ^ 2 - 2 * A * g t + A ^ 2) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ by nlinarith [sq_nonneg (g t - A)]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul (2 * A))) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul (2 * A)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
    have hTA : T * A = ∫ t in 0..T, g t := mul_div_cancel₀ _ hTpos.ne'
    nlinarith [mul_nonneg hTpos.le hnn]

private theorem hasWeakLineDerivOn_coord_of_caratheodorySol
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) (i : Fin 6) :
    IntegrableOn (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i) (Ioo 0 T) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ x t i)
        (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i) 1 := by
  let proj_i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf_int := hx.integrableOn_drift hu
  have hfi_Ioo : IntegrableOn
      (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i) (Ioo 0 T) :=
    IntegrableOn.mono_set (proj_i.integrable_comp hf_int) Ioo_subset_Icc_self
  refine ⟨hfi_Ioo, ?_⟩
  have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
    (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := (1 : ℝ)) (x₀ i)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hfi_Ioo)
  refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hftc := congrArg proj_i (hx.eq_add_intervalIntegral hu t (Ioo_subset_Icc_self ht))
  have hint_0t : IntervalIntegrable
      (fun s ↦ behavioralSIRDrift b δ β γ ξ μStar (x s) (u s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ht.2.le))
  rw [map_add, ← proj_i.intervalIntegral_comp_comm hint_0t] at hftc
  exact hftc.symm

/-- Canonical lift of `controlToState` to `(H^1(0, T))^6`, represented componentwise in
`TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2` (`Revised_Manuscript1_clean.tex`, line 339). -/
noncomputable def controlToStateH1 (b δ β γ ξ μStar T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    Fin 6 → TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 :=
  fun i ↦ Classical.epsilon fun w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 ↦
    TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t ↦ controlToState b δ β γ ξ μStar T x₀ u t i) ∧
    TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar
        (controlToState b δ β γ ξ μStar T x₀ u t) (u t) i)

theorem controlToStateH1_spec {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) (i : Fin 6) :
    TauCeti.W1p.value (controlToStateH1 b δ β γ ξ μStar T x₀ u i) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t ↦ controlToState b δ β γ ξ μStar T x₀ u t i) ∧
    TauCeti.W1p.gradient (controlToStateH1 b δ β γ ξ μStar T x₀ u i) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar
        (controlToState b δ β γ ξ μStar T x₀ u t) (u t) i) := by
  obtain ⟨hx, hx_nn, _, hx_tot⟩ :=
    isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  let B : ℝ := max (totalPop x₀) (b / δ)
  have hB0 : 0 ≤ B := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  obtain ⟨_, Mf, hMf, _⟩ :=
    exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax B
  have hx_box : ∀ t ∈ Icc 0 T,
      controlToState b δ β γ ξ μStar T x₀ u t ∈ ODE.boxCube (Fin 6) (-B) B := fun t ht j ↦
    ⟨(neg_nonpos.mpr hB0).trans (hx_nn t ht j),
      (coord_le_totalPop (hx_nn t ht) j).trans (hx_tot t ht)⟩
  have hxi_lp : MemLp (fun t ↦ controlToState b δ β γ ξ μStar T x₀ u t i)
      2 (volume.restrict Ω) := by
    change MemLp _ 2 (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine MemLp.of_bound ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).continuous
      |>.comp_aestronglyMeasurable (hx.continuousOn.aestronglyMeasurable measurableSet_Icc)) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hx_nn t ht i)]
    exact (coord_le_totalPop (hx_nn t ht) i).trans (hx_tot t ht)
  have hfi_lp : MemLp (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar
      (controlToState b δ β γ ξ μStar T x₀ u t) (u t) i) 2 (volume.restrict Ω) := by
    change MemLp _ 2 (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine MemLp.of_bound ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).continuous
      |>.comp_aestronglyMeasurable (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
        (hx.continuousOn.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable)) Mf ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with t ht hut
    exact (PiLp.norm_apply_le _ i).trans (hMf _ (hx_box t ht) (u t) hut)
  obtain ⟨_, hwl⟩ := hasWeakLineDerivOn_coord_of_caratheodorySol hu hx i
  have hwf : TauCeti.HasWeakFDerivOn volume Ω
      (fun t ↦ controlToState b δ β γ ξ μStar T x₀ u t i)
      (fun t ↦ innerSL ℝ (behavioralSIRDrift b δ β γ ξ μStar
        (controlToState b δ β γ ξ μStar T x₀ u t) (u t) i)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hsv := hwl.smul_direction v
    rw [smul_eq_mul, mul_one] at hsv
    refine hsv.congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
    simp [innerSL_apply_apply, smul_eq_mul]
  have hmk_deriv : (fun t ↦ innerSL ℝ (behavioralSIRDrift b δ β γ ξ μStar
      (controlToState b δ β γ ξ μStar T x₀ u t) (u t) i)) =ᵐ[volume.restrict Ω]
      (fun t ↦ innerSL ℝ (hfi_lp.toLp _ t)) := by
    filter_upwards [hfi_lp.coeFn_toLp] with t ht; rw [ht]
  let w : TauCeti.W1p volume Ω 2 := TauCeti.W1p.mk (hxi_lp.toLp _) (hfi_lp.toLp _)
    ((hwf.congr_ae hxi_lp.coeFn_toLp.symm).congr_ae_deriv hmk_deriv)
  exact Classical.epsilon_spec
    (p := fun w : TauCeti.W1p volume Ω 2 ↦
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t ↦ controlToState b δ β γ ξ μStar T x₀ u t i) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar
          (controlToState b δ β γ ξ μStar T x₀ u t) (u t) i))
    ⟨w, by rw [TauCeti.W1p.value_mk]; exact hxi_lp.coeFn_toLp,
      by rw [TauCeti.W1p.gradient_mk]; exact hfi_lp.coeFn_toLp⟩

/-- **Uniform $(H^1(0, T))^6$ bound on `controlToStateH1`** (`Revised_Manuscript1_clean.tex`,
line 339). -/
theorem exists_norm_controlToStateH1_le {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ C_H1 : ℝ, 0 ≤ C_H1 ∧
      ∀ u : ℝ → EuclideanSpace ℝ (Fin 4),
        IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
        ∀ i : Fin 6, ‖controlToStateH1 b δ β γ ξ μStar T x₀ u i‖ ≤ C_H1 := by
  let B : ℝ := max (totalPop x₀) (b / δ)
  have hB0 : 0 ≤ B := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  obtain ⟨_, Mf, hMf, _⟩ :=
    exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax B
  refine ⟨Real.sqrt (T * (B ^ 2 + (Mf : ℝ) ^ 2)), Real.sqrt_nonneg _, fun u hu i ↦ ?_⟩
  obtain ⟨hval, hgrad⟩ :=
    controlToStateH1_spec hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu i
  obtain ⟨_, hx_nn, _, hx_tot⟩ :=
    isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  let w := controlToStateH1 b δ β γ ξ μStar T x₀ u i
  have hx_box : ∀ t ∈ Icc 0 T,
      controlToState b δ β γ ξ μStar T x₀ u t ∈ ODE.boxCube (Fin 6) (-B) B := fun t ht j ↦
    ⟨(neg_nonpos.mpr hB0).trans (hx_nn t ht j),
      (coord_le_totalPop (hx_nn t ht) j).trans (hx_tot t ht)⟩
  have hvol_Ioo : volume.real (Ioo 0 T) = T := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT]
  have hval_sq : ‖TauCeti.W1p.value w‖ ^ 2 ≤ T * B ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    have hconst : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Ioo 0 T) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hle : (∫ t in Ioo 0 T, (TauCeti.W1p.value w t) ^ 2) ≤ ∫ _t in Ioo 0 T, B ^ 2 := by
      refine integral_mono_ae (Lp.memLp (TauCeti.W1p.value w)).integrable_sq hconst ?_
      filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      rw [ht]; have htIcc := Ioo_subset_Icc_self htIoo
      exact pow_le_pow_left₀ (hx_nn t htIcc i)
        ((coord_le_totalPop (hx_nn t htIcc) i).trans (hx_tot t htIcc)) 2
    rwa [setIntegral_const, smul_eq_mul, hvol_Ioo] at hle
  have hgrad_sq : ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ T * (Mf : ℝ) ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hconst : IntegrableOn (fun _ : ℝ ↦ (Mf : ℝ) ^ 2) (Ioo 0 T) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hle : (∫ t in Ioo 0 T, ‖TauCeti.W1p.gradient w t‖ ^ 2) ≤
        ∫ _t in Ioo 0 T, (Mf : ℝ) ^ 2 := by
      refine integral_mono_ae
        (by simpa using (Lp.memLp (TauCeti.W1p.gradient w)).integrable_norm_pow two_ne_zero)
        hconst ?_
      filter_upwards [hgrad, ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hu.ae_mem] with t ht htIoo hut
      rw [ht]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((PiLp.norm_apply_le _ i).trans (hMf _ (hx_box t (Ioo_subset_Icc_self htIoo)) _ hut)) 2
    rwa [setIntegral_const, smul_eq_mul, hvol_Ioo] at hle
  have hsq : ‖w‖ ^ 2 ≤ T * (B ^ 2 + (Mf : ℝ) ^ 2) := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith
  exact (Real.sqrt_sq (norm_nonneg w)) ▸ Real.sqrt_le_sqrt hsq

/-- Repaired weak ODE pairing (`\eqref{eq:weakForm}` and `\eqref{eq:gonnaTakeALimit}`,
`Revised_Manuscript1_clean.tex`, lines 329 and 347; compiled text omits `-`, see
`README.md#formalization-notes`). -/
def SatisfiesBehavioralWeakEq (b δ β γ ξ μStar T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ → EuclideanSpace ℝ (Fin 6)) : Prop :=
  ∀ ϕ : ℝ → EuclideanSpace ℝ (Fin 6), ContDiff ℝ 1 ϕ → tsupport ϕ ⊆ Ioo 0 T →
    -(∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) =
      ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)

theorem satisfiesBehavioralWeakEq_def (b δ β γ ξ μStar T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    SatisfiesBehavioralWeakEq b δ β γ ξ μStar T u x =
      (∀ ϕ : ℝ → EuclideanSpace ℝ (Fin 6), ContDiff ℝ 1 ϕ → tsupport ϕ ⊆ Ioo 0 T →
        -(∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) =
          ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)) := by rfl

/-- Weak solution predicate on `[0, T]` (`\eqref{eq:weakForm}`, lines 328–330). -/
def IsBehavioralWeakSol (b δ β γ ξ μStar T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) : Prop :=
  0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧ SatisfiesBehavioralWeakEq b δ β γ ξ μStar T u x

theorem isBehavioralWeakSol_def (b δ β γ ξ μStar T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    IsBehavioralWeakSol b δ β γ ξ μStar T x₀ u x =
      (0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        SatisfiesBehavioralWeakEq b δ β γ ξ μStar T u x) := by rfl

@[grind =] theorem isBehavioralWeakSol_iff {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} :
    IsBehavioralWeakSol b δ β γ ξ μStar T x₀ u x ↔
      0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        SatisfiesBehavioralWeakEq b δ β γ ξ μStar T u x := by rfl

/-- Equivalence between weak solutions (`\eqref{eq:weakForm}`) and Carathéodory solutions on
`[0, T]` (`Revised_Manuscript1_clean.tex`, lines 327–330). -/
theorem isBehavioralWeakSol_iff_isBehavioralCaratheodorySol
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    IsBehavioralWeakSol b δ β γ ξ μStar T x₀ u x ↔
      IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x := by
  constructor
  · rintro ⟨hT, hx_cont, hx0, hweak⟩
    rw [isBehavioralCaratheodorySol_iff]
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have hac0 : AbsolutelyContinuousOnInterval x 0 0 :=
        ((LipschitzWith.const (x 0)).lipschitzOnWith.absolutelyContinuousOnInterval
          (a := 0) (b := 0)).congr fun t ht ↦ by simp [show t = 0 by simpa using ht]
      have hvol0 : volume.restrict (Icc (0 : ℝ) 0) = 0 := by
        rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
      exact ⟨le_rfl, hx0, hac0, by rw [hvol0]; simp⟩
    · obtain ⟨Rx, hRx⟩ := isCompact_Icc.bddAbove_image hx_cont.norm
      let R : ℝ := max 0 Rx
      have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 6) (-R) R := fun t ht j ↦
        abs_le.mp <| (PiLp.norm_apply_le (x t) j).trans <|
          (hRx ⟨t, ht, rfl⟩).trans (le_max_right 0 Rx)
      obtain ⟨_, Mf, hMf, _⟩ :=
        exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax R
      have hf_int : IntegrableOn
          (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (Icc 0 T) := by
        have hconst : IntegrableOn (fun _ : ℝ ↦ (Mf : ℝ)) (Icc 0 T) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        refine hconst.mono' (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
          (hx_cont.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with t ht hut
        exact hMf (x t) (hx_box t ht) (u t) hut
      let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
      have hwl : TauCeti.HasWeakLineDerivOn volume Ω x
          (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) 1 := by
        rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
        refine ⟨inferInstance,
          (hx_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).locallyIntegrableOn,
          (hf_int.mono_set Ioo_subset_Icc_self).locallyIntegrableOn, fun ψ ↦ ?_⟩
        ext i
        let proj_i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj i
        let e_i : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single i 1
        let ϕ : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ (ψ : ℝ → ℝ) t • e_i
        have hϕ_cd : ContDiff ℝ 1 ϕ := (ψ.contDiff.of_le (by decide)).smul contDiff_const
        have hϕ_supp : tsupport ϕ ⊆ Ioo 0 T :=
          (tsupport_smul_subset_left (ψ : ℝ → ℝ) fun _ ↦ e_i).trans ψ.tsupport_subset
        have hderiv_ϕ : ∀ t, deriv ϕ t = deriv (ψ : ℝ → ℝ) t • e_i := fun t ↦
          (((ψ.contDiff.of_le (by decide)).differentiable one_ne_zero t).hasDerivAt.smul_const
            e_i).deriv
        have hpair := hweak ϕ hϕ_cd hϕ_supp
        have hL_int : Integrable (fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • x t) volume :=
          TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
            (hx_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).locallyIntegrableOn ψ 1
        have hR_int : Integrable (fun t ↦
            (ψ : ℝ → ℝ) t • behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) volume :=
          ψ.integrable_smul (hf_int.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
        have hinner_single : ∀ v : EuclideanSpace ℝ (Fin 6), inner ℝ v e_i = v i := fun v ↦ by
          simp [e_i, EuclideanSpace.single, PiLp.inner_apply]
        have hL_eq : (∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) =
            proj_i (∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • x t) := by
          rw [← proj_i.integral_comp_comm hL_int]
          have hsupp_L : Function.support (fun t ↦ inner ℝ (x t) (deriv ϕ t)) ⊆ Ioc 0 T :=
            fun t ht ↦ Ioo_subset_Ioc_self (ψ.tsupport_subset (tsupport_deriv_subset
              (subset_tsupport _ fun h0 ↦ ht (by simp [hderiv_ϕ t, h0]))))
          rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp_L]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          simp [proj_i, hderiv_ϕ t, inner_smul_right, hinner_single]
        have hR_eq : (∫ t in 0..T,
            inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)) =
            proj_i (∫ t, (ψ : ℝ → ℝ) t • behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) := by
          rw [← proj_i.integral_comp_comm hR_int]
          have hsupp_R : Function.support (fun t ↦
              inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)) ⊆ Ioc 0 T :=
            fun t ht ↦ Ioo_subset_Ioc_self (ψ.tsupport_subset
              (subset_tsupport _ fun h0 ↦ ht (by simp [ϕ, h0])))
          rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp_R]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          simp [proj_i, ϕ, inner_smul_right, hinner_single]
        rw [hL_eq, hR_eq] at hpair
        change proj_i (∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • x t) =
          proj_i (-(∫ t, (ψ : ℝ → ℝ) t • behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)))
        rw [map_neg]; linarith
      have hftc_all : ∀ t ∈ Icc 0 T,
          x t = x 0 + ∫ s in 0..t, behavioralSIRDrift b δ β γ ξ μStar (x s) (u s) := fun t ht ↦ by
        rw [hwl.integral_eq_sub (hf_int.mono_set Ioo_subset_Icc_self) hx_cont EventuallyEq.rfl
          (left_mem_Icc.mpr hT) ht, add_sub_cancel]
      obtain ⟨hac, hderiv⟩ :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          hT hf_int).mpr hftc_all
      exact ⟨hT, hx0, hac, hderiv⟩
  · intro hx
    have hT := hx.nonneg_horizon
    refine ⟨hT, hx.continuousOn, hx.initial, fun ϕ hϕ hsupp ↦ ?_⟩
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · have hϕ0 : ϕ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 ↦ (hsupp h0).1.ne rfl
      have hϕT : ϕ T = 0 := image_eq_zero_of_notMem_tsupport fun hT' ↦ (hsupp hT').2.ne rfl
      have hf_int := hx.integrableOn_drift hu
      have hcoord (i : Fin 6) : -(∫ t in 0..T, x t i * deriv (fun s ↦ ϕ s i) t) =
          ∫ t in 0..T, behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i * ϕ t i := by
        obtain ⟨hfi_Ioo, hwl⟩ := hasWeakLineDerivOn_coord_of_caratheodorySol hu hx i
        let proj_i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj i
        have hibp := hwl.integral_deriv_smul_eq_sub hfi_Ioo
          (proj_i.continuous.comp_continuousOn hx.continuousOn) EventuallyEq.rfl hT
          (proj_i.contDiff.comp hϕ)
        change (∫ t in 0..T, deriv (fun s ↦ ϕ s i) t * x t i) =
          ϕ T i * x T i - ϕ 0 i * x 0 i -
            ∫ t in 0..T, ϕ t i * behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i at hibp
        rw [hϕ0, hϕT] at hibp
        simp only [PiLp.zero_apply, zero_mul, sub_zero, zero_sub] at hibp
        rw [intervalIntegral.integral_congr (g := fun t ↦ deriv (fun s ↦ ϕ s i) t * x t i)
          fun _ _ ↦ mul_comm _ _, intervalIntegral.integral_congr
          (g := fun t ↦ ϕ t i * behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i)
          fun _ _ ↦ mul_comm _ _, hibp, neg_neg]
      have hderiv_coord : ∀ t (i : Fin 6), deriv (fun s ↦ ϕ s i) t = deriv ϕ t i := fun t i ↦
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          (hϕ.differentiable one_ne_zero t).hasDerivAt).deriv)
      have hsum_int : ∀ {g : Fin 6 → ℝ → ℝ},
          (∀ i : Fin 6, IntervalIntegrable (g i) volume 0 T) →
          (∫ t in 0..T, ∑ i : Fin 6, g i t) = ∑ i : Fin 6, ∫ t in 0..T, g i t := by
        intro g hg
        have hind : ∀ s : Finset (Fin 6),
            IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume 0 T ∧
              (∫ t in 0..T, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in 0..T, g i t := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
              simp_rw [Finset.sum_insert hj]
              exact ⟨(hg j).add ih.1, by rw [intervalIntegral.integral_add (hg j) ih.1, ih.2]⟩
        exact (hind Finset.univ).2
      have hL_sum : (∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) =
          ∑ i : Fin 6, ∫ t in 0..T, x t i * deriv (fun s ↦ ϕ s i) t := by
        have heq : (fun t ↦ inner ℝ (x t) (deriv ϕ t)) =
            fun t ↦ ∑ i : Fin 6, x t i * deriv (fun s ↦ ϕ s i) t := by
          ext t; rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hderiv_coord t i, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [heq]
        refine hsum_int fun i ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
        have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).continuous
          |>.comp_continuousOn hx.continuousOn
        have h2 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).contDiff.comp
          hϕ).continuous_deriv le_rfl
        exact (h1.mul h2.continuousOn).integrableOn_Icc
      have hR_sum : (∫ t in 0..T,
          inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)) =
          ∑ i : Fin 6, ∫ t in 0..T,
            behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i * ϕ t i := by
        have heq : (fun t ↦ inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)) =
            fun t ↦ ∑ i : Fin 6, behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) i * ϕ t i := by
          ext t; rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
        rw [heq]
        refine hsum_int fun i ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
        let proj_i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj i
        exact (IntegrableOn.smul_continuousOn (proj_i.integrable_comp hf_int)
          (proj_i.continuous.comp hϕ.continuous).continuousOn isCompact_Icc).congr_fun
          (fun _ _ ↦ rfl) measurableSet_Icc
      rw [hL_sum, ← Finset.sum_neg_distrib, hR_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-! ### 2. Lemma 3.2 (`\label{lem:CSlip}`): $L^2$-Lipschitz Continuity of $\mathcal{S}$ -/

/-- **Lemma 3.2 (`\label{lem:CSlip}`, general measurable-control form)**: under Proposition 2.1's
standing hypotheses, `controlToState` obeys both the uniform Grönwall bound and the $L^2$-Lipschitz
bound across all measurable admissible controls `u, v`. -/
theorem exists_lipschitz_L2_controlToState {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ L : ℝ≥0,
      (∀ u v : ℝ → EuclideanSpace ℝ (Fin 4),
        IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
        IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
        ∀ t ∈ Icc 0 T,
          ‖controlToState b δ β γ ξ μStar T x₀ u t -
            controlToState b δ β γ ξ μStar T x₀ v t‖ ≤
            (L : ℝ) * Real.exp ((L : ℝ) * T) * ∫ s in 0..T, ‖u s - v s‖) ∧
      (∀ u v : ℝ → EuclideanSpace ℝ (Fin 4),
        IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
        IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
        ∫ t in 0..T,
          ‖controlToState b δ β γ ξ μStar T x₀ u t -
            controlToState b δ β γ ξ μStar T x₀ v t‖ ^ 2 ≤
          ((L : ℝ) * T * Real.exp ((L : ℝ) * T)) ^ 2 * ∫ t in 0..T, ‖u t - v t‖ ^ 2) := by
  let B : ℝ := max (totalPop x₀) (b / δ)
  have hB0 : (0 : ℝ) ≤ B := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  obtain ⟨L, _, _, hLf⟩ :=
    exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax B
  have hpt : ∀ u v : ℝ → EuclideanSpace ℝ (Fin 4),
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
      ∀ t ∈ Icc 0 T,
        ‖controlToState b δ β γ ξ μStar T x₀ u t -
          controlToState b δ β γ ξ μStar T x₀ v t‖ ≤
          (L : ℝ) * Real.exp ((L : ℝ) * T) * ∫ s in 0..T, ‖u s - v s‖ := by
    intro u v hu hv t ht
    obtain ⟨hxu, hxu_nn, _, hxu_tot⟩ :=
      isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
    obtain ⟨hxv, hxv_nn, _, hxv_tot⟩ :=
      isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hv
    have hxu_box : ∀ s ∈ Icc 0 T,
        controlToState b δ β γ ξ μStar T x₀ u s ∈ ODE.boxCube (Fin 6) (-B) B := fun s hs i ↦
      ⟨(neg_nonpos.mpr hB0).trans (hxu_nn s hs i),
        (coord_le_totalPop (hxu_nn s hs) i).trans (hxu_tot s hs)⟩
    have hxv_box : ∀ s ∈ Icc 0 T,
        controlToState b δ β γ ξ μStar T x₀ v s ∈ ODE.boxCube (Fin 6) (-B) B := fun s hs i ↦
      ⟨(neg_nonpos.mpr hB0).trans (hxv_nn s hs i),
        (coord_le_totalPop (hxv_nn s hs) i).trans (hxv_tot s hs)⟩
    have huv_int : IntervalIntegrable (fun s ↦ ‖u s - v s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (memLp_one_iff_integrable.mp ((hu.memLp 1).sub (hv.memLp 1))).norm
    let C : ℝ := (L : ℝ) * ∫ s in 0..T, ‖u s - v s‖
    have hgr_in : ∀ r ∈ Icc 0 T,
        ‖controlToState b δ β γ ξ μStar T x₀ u r -
          controlToState b δ β γ ξ μStar T x₀ v r‖ ≤
          C + ∫ s in 0..r, (L : ℝ) *
            ‖controlToState b δ β γ ξ μStar T x₀ u s -
              controlToState b δ β γ ξ μStar T x₀ v s‖ := by
      intro r hr
      have hi1 : IntervalIntegrable (fun s ↦ behavioralSIRDrift b δ β γ ξ μStar
          (controlToState b δ β γ ξ μStar T x₀ u s) (u s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hxu.integrableOn_drift hu).mono_set (Icc_subset_Icc_right hr.2))
      have hi2 : IntervalIntegrable (fun s ↦ behavioralSIRDrift b δ β γ ξ μStar
          (controlToState b δ β γ ξ μStar T x₀ v s) (v s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hxv.integrableOn_drift hv).mono_set (Icc_subset_Icc_right hr.2))
      have hdiff : controlToState b δ β γ ξ μStar T x₀ u r -
          controlToState b δ β γ ξ μStar T x₀ v r = ∫ s in 0..r,
            (behavioralSIRDrift b δ β γ ξ μStar (controlToState b δ β γ ξ μStar T x₀ u s) (u s) -
              behavioralSIRDrift b δ β γ ξ μStar
                (controlToState b δ β γ ξ μStar T x₀ v s) (v s)) := by
        rw [hxu.eq_add_intervalIntegral hu r hr, hxv.eq_add_intervalIntegral hv r hr,
          intervalIntegral.integral_sub hi1 hi2]; abel
      have hx_int : IntervalIntegrable (fun s ↦ (L : ℝ) *
          ‖controlToState b δ β γ ξ μStar T x₀ u s -
            controlToState b δ β γ ξ μStar T x₀ v s‖) volume 0 r :=
        (uIcc_of_le hr.1 ▸ (((hxu.continuousOn.sub hxv.continuousOn).mono
          (Icc_subset_Icc_right hr.2)).norm.const_mul (L : ℝ))).intervalIntegrable
      have huv_r : IntervalIntegrable (fun s ↦ (L : ℝ) * ‖u s - v s‖) volume 0 r :=
        (huv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ hr))).const_mul (L : ℝ)
      have hae_lip : ∀ᵐ s ∂volume, s ∈ Ioc 0 r →
          ‖behavioralSIRDrift b δ β γ ξ μStar (controlToState b δ β γ ξ μStar T x₀ u s) (u s) -
            behavioralSIRDrift b δ β γ ξ μStar (controlToState b δ β γ ξ μStar T x₀ v s) (v s)‖ ≤
            (L : ℝ) * ‖controlToState b δ β γ ξ μStar T x₀ u s -
              controlToState b δ β γ ξ μStar T x₀ v s‖ + (L : ℝ) * ‖u s - v s‖ := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu.ae_mem.and hv.ae_mem)]
          with s hs hsr
        have hsT : s ∈ Icc 0 T := ⟨hsr.1.le, hsr.2.trans hr.2⟩
        exact (hLf _ (hxu_box s hsT) _ (hxv_box s hsT) _ (hs hsT).1 _ (hs hsT).2).trans_eq
          (mul_add _ _ _)
      have h1 : ‖controlToState b δ β γ ξ μStar T x₀ u r -
          controlToState b δ β γ ξ μStar T x₀ v r‖ ≤ ∫ s in 0..r,
            ((L : ℝ) * ‖controlToState b δ β γ ξ μStar T x₀ u s -
              controlToState b δ β γ ξ μStar T x₀ v s‖ + (L : ℝ) * ‖u s - v s‖) := by
        rw [hdiff]
        exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hae_lip (hx_int.add huv_r)
      rw [intervalIntegral.integral_add hx_int huv_r,
        intervalIntegral.integral_const_mul (L : ℝ) (fun s ↦ ‖u s - v s‖)] at h1
      have huv_mono : (∫ s in 0..r, ‖u s - v s‖) ≤ ∫ s in 0..T, ‖u s - v s‖ :=
        intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _) huv_int
      linarith [mul_le_mul_of_nonneg_left huv_mono L.coe_nonneg]
    have hconst_L : IntegrableOn (fun _ : ℝ ↦ (L : ℝ)) (Icc 0 T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hxu.continuousOn.sub hxv.continuousOn).norm hconst_L
      (Eventually.of_forall fun _ ↦ L.coe_nonneg) hgr_in t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (L : ℝ)] at hgr
    have hexp : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)
    have hC_nn : 0 ≤ C := mul_nonneg L.coe_nonneg
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
    exact hgr.trans ((mul_le_mul_of_nonneg_left hexp hC_nn).trans_eq (by dsimp [C]; ring))
  refine ⟨L, hpt, fun u v hu hv ↦ ?_⟩
  obtain ⟨hxu, _, _, _⟩ :=
    isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  obtain ⟨hxv, _, _, _⟩ :=
    isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hv
  let g : ℝ → ℝ := fun s ↦ ‖u s - v s‖
  have hg_int : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (memLp_one_iff_integrable.mp ((hu.memLp 1).sub (hv.memLp 1))).norm
  have hg2_int : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((hu.memLp 2).sub (hv.memLp 2)).integrable_norm_pow two_ne_zero)
  have hcs := sq_intervalIntegral_le_mul_sq hT hg_int hg2_int
  have hx_diff_int : IntervalIntegrable (fun t ↦
      ‖controlToState b δ β γ ξ μStar T x₀ u t -
        controlToState b δ β γ ξ μStar T x₀ v t‖ ^ 2) volume 0 T :=
    (uIcc_of_le hT ▸ ((hxu.continuousOn.sub hxv.continuousOn).norm.pow 2)).intervalIntegrable
  let K : ℝ := ((L : ℝ) * Real.exp ((L : ℝ) * T)) ^ 2 * T * ∫ s in 0..T, g s ^ 2
  have hpt_sq : ∀ t ∈ Icc 0 T,
      ‖controlToState b δ β γ ξ μStar T x₀ u t -
        controlToState b δ β γ ξ μStar T x₀ v t‖ ^ 2 ≤ K := fun t ht ↦ by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpt u v hu hv t ht) 2).trans ?_
    dsimp [K]; rw [mul_pow]; nlinarith [sq_nonneg ((L : ℝ) * Real.exp ((L : ℝ) * T))]
  calc ∫ t in 0..T,
        ‖controlToState b δ β γ ξ μStar T x₀ u t -
          controlToState b δ β γ ξ μStar T x₀ v t‖ ^ 2
      ≤ ∫ _t in 0..T, K :=
        intervalIntegral.integral_mono_on hT hx_diff_int intervalIntegrable_const hpt_sq
    _ = ((L : ℝ) * T * Real.exp ((L : ℝ) * T)) ^ 2 * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; dsimp [K, g]; ring

/-- **Lemma 3.2 (`\label{lem:CSlip}`)**: on `admissibleControls αMax ηMax μMax νMax M T`, the
control-to-state map `controlToState` is Lipschitz continuous in $L^2([0, T])$. -/
theorem exists_lipschitz_L2_controlToState_admissibleControls
    {b δ β γ ξ μStar αMax ηMax μMax νMax M T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ C : ℝ≥0, ∀ u ∈ admissibleControls αMax ηMax μMax νMax M T,
      ∀ v ∈ admissibleControls αMax ηMax μMax νMax M T,
        ∫ t in 0..T,
          ‖controlToState b δ β γ ξ μStar T x₀ u t -
            controlToState b δ β γ ξ μStar T x₀ v t‖ ^ 2 ≤
          (C : ℝ) ^ 2 * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by
  obtain ⟨L, _, hL2⟩ := exists_lipschitz_L2_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
    hν0 hT hx₀
  exact ⟨⟨(L : ℝ) * T * Real.exp ((L : ℝ) * T), by positivity⟩,
    fun u hu v hv ↦ hL2 u v (mem_admissibleControls_iff.mp hu).2.1
      (mem_admissibleControls_iff.mp hv).2.1⟩

end Papers.arxiv_2509_09075
