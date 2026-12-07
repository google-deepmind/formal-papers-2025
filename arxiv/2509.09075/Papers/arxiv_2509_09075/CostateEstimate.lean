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


public import Papers.arxiv_2509_09075.CostateHamiltonian

/-!
# Cost-Hamiltonian Remainder Estimate (Lemma 4.1)

Exact integral remainder identity (`\eqref{eq:B1}`–`\eqref{eq:B3}`) and quadratic $L^2$ error
bounds (**Lemma 4.1**, `\label{lem:JHrelation}`, `\eqref{eq:B0}`–`\eqref{eq:B4}`) relating the
objective difference $J(x, u) - J(y, v)$ to the Pontryagin Hamiltonian difference for Ngo,
Parkinson, and Wang (`arXiv:2509.09075v3`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09075».costFunctional_sub_eq_hamiltonian_add_remainder`: exact remainder
  identity (`\eqref{eq:B1}`–`\eqref{eq:B3}`).
* `Papers.«arxiv-2509.09075».exists_costFunctional_sub_hamiltonian_abs_le`,
  `Papers.«arxiv-2509.09075».exists_costFunctional_sub_le_hamiltonian_add_sq`,
  `Papers.«arxiv-2509.09075».exists_costFunctional_sub_rev_le_hamiltonian_add_sq`: **Lemma 4.1**
  (`\label{lem:JHrelation}`, `\eqref{eq:B0}`).

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 4
  (`\label{sec:numericalMethods}`), Lemma 4.1 (`\label{lem:JHrelation}`,
  `\eqref{eq:B0}`–`\eqref{eq:B4}`, lines 435–451).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. Cost-Hamiltonian Remainder Identity and Lemma 4.1 -/

private theorem integrableOn_control_diff {αMax ηMax μMax νMax T : ℝ} {u v : ℝ → E₄}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hv : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v) :
    IntegrableOn (fun s ↦ ‖u s - v s‖) (Icc 0 T) ∧
      IntegrableOn (fun s ↦ ‖u s - v s‖ ^ 2) (Icc 0 T) := by
  let B_u : ℝ := 2 * (αMax + ηMax + μMax + νMax)
  have hc1 : IntegrableOn (fun _ : ℝ ↦ B_u) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hc2 : IntegrableOn (fun _ : ℝ ↦ B_u ^ 2) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hbnd : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖u s - v s‖ ≤ B_u := by
    filter_upwards [hu.ae_mem, hv.ae_mem] with s hus hvs
    linarith [norm_sub_le (u s) (v s), norm_le_of_mem_admissibleControlBox hus,
      norm_le_of_mem_admissibleControlBox hvs]
  have hm := (hu.aestronglyMeasurable.sub hv.aestronglyMeasurable).norm
  refine ⟨hc1.mono' hm (hbnd.mono fun s hs ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)]),
    hc2.mono' (hm.pow 2) (hbnd.mono fun s hs ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hs)).mpr hs

private theorem integrableOn_cont_mul_l1 {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hg : IntegrableOn g (Icc 0 T)) (hg_nn : ∀ t, 0 ≤ g t) :
    IntegrableOn (fun t ↦ f t * g t) (Icc 0 T) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.const_mul (max 0 Mf)).mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (hf_nn t ht) (hg_nn t))]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_of_nonneg (hf_nn t ht) ▸ hMf t ht).trans (le_max_right 0 Mf)) (hg_nn t)

private theorem sq_intervalIntegral_le {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T)
    (hg2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 T) :
    (∫ s in 0..T, g s) ^ 2 ≤ T * ∫ s in 0..T, (g s) ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · let I₁ : ℝ := ∫ s in 0..T, g s
    have h1 := hg2.const_mul (T ^ 2); have h2 := hg.const_mul (2 * T * I₁)
    have hnn : 0 ≤ ∫ s in 0..T, ((T ^ 2 * (g s) ^ 2 - (2 * T * I₁) * g s) + I₁ ^ 2) := by
      simpa only [show ∀ s, (T ^ 2 * (g s) ^ 2 - (2 * T * I₁) * g s) + I₁ ^ 2 =
        (T * g s - I₁) ^ 2 from fun _ ↦ by ring] using
        intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg (T * g s - I₁)
    rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    change 0 ≤ T ^ 2 * (∫ s in 0..T, (g s) ^ 2) - 2 * T * I₁ * I₁ + (T - 0) * I₁ ^ 2 at hnn
    nlinarith

private theorem exists_state_diff_bounds {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T)
    {x₀ : E₆} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ C_S : ℝ≥0, ∀ {u v : ℝ → E₄},
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let y := controlToState b δ β γ ξ μStar T x₀ v
      (∫ t in 0..T, ‖x t - y t‖ ^ 2) ≤ ((C_S : ℝ) * T) ^ 2 * ∫ t in 0..T, ‖u t - v t‖ ^ 2 ∧
      (∫ t in 0..T, ‖x t - y t‖ * ‖u t - v t‖) ≤
        (C_S : ℝ) * T * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by
  obtain ⟨L, _, _, hL⟩ := exists_lipschitz_bound_behavioralSIRDrift
    b δ β γ ξ μStar αMax ηMax μMax νMax (max (totalPop x₀) (b / δ))
  let C_val : ℝ := (L : ℝ) * Real.exp ((L : ℝ) * T)
  have hC_nn : 0 ≤ C_val := by positivity
  refine ⟨⟨C_val, hC_nn⟩, fun {u v} hu hv ↦ ?_⟩
  intro x y
  obtain ⟨hx_sol, hx_box⟩ := controlToState_mem_boxCube
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  obtain ⟨hy_sol, hy_box⟩ := controlToState_mem_boxCube
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hv
  obtain ⟨huv_int, huv2_int⟩ := integrableOn_control_diff hu hv
  have hconst_L : IntegrableOn (fun _ : ℝ ↦ (L : ℝ)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hxy_cont : ContinuousOn (fun s ↦ ‖x s - y s‖) (Icc 0 T) :=
    (hx_sol.continuousOn.sub hy_sol.continuousOn).norm
  have huv_iv : IntervalIntegrable (fun s ↦ ‖u s - v s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr huv_int
  have huv2_iv : IntervalIntegrable (fun s ↦ ‖u s - v s‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr huv2_int
  have hgr_in : ∀ t ∈ Icc 0 T,
      ‖x t - y t‖ ≤ ((L : ℝ) * ∫ s in 0..T, ‖u s - v s‖) + ∫ s in 0..t, (L : ℝ) * ‖x s - y s‖ := by
    intro t ht
    have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hfx_iv : IntervalIntegrable _ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hx_sol.integrableOn_drift hu).mono_set hsub_t)
    have hfy_iv : IntervalIntegrable _ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hy_sol.integrableOn_drift hv).mono_set hsub_t)
    have hdiff_eq : x t - y t = ∫ s in 0..t, (behavioralSIRDrift b δ β γ ξ μStar (x s) (u s) -
        behavioralSIRDrift b δ β γ ξ μStar (y s) (v s)) := by
      dsimp only [x, y]
      rw [hx_sol.eq_add_intervalIntegral hu t ht, hy_sol.eq_add_intervalIntegral hv t ht,
        add_sub_add_left_eq_sub, intervalIntegral.integral_sub hfx_iv hfy_iv]
    rw [hdiff_eq]
    have hx_iv : IntervalIntegrable (fun s ↦ (L : ℝ) * ‖x s - y s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hxy_cont.const_mul (L : ℝ)).integrableOn_Icc.mono_set hsub_t)
    have hu_iv : IntervalIntegrable (fun s ↦ (L : ℝ) * ‖u s - v s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((huv_int.mono_set hsub_t).const_mul (L : ℝ))
    have hpt : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
        ‖behavioralSIRDrift b δ β γ ξ μStar (x s) (u s) -
          behavioralSIRDrift b δ β γ ξ μStar (y s) (v s)‖ ≤
          (L : ℝ) * ‖x s - y s‖ + (L : ℝ) * ‖u s - v s‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu.ae_mem.and hv.ae_mem)]
        with s huvs hst
      have hsT : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
      linarith [hL (x s) (hx_box s hsT) (y s) (hy_box s hsT) (u s) (huvs hsT).1 (v s) (huvs hsT).2]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt (hx_iv.add hu_iv)
    rw [intervalIntegral.integral_add hx_iv hu_iv,
      intervalIntegral.integral_const_mul (L : ℝ) (fun s ↦ ‖u s - v s‖)] at h1
    linarith [mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) huv_iv) L.coe_nonneg]
  have hI_nn : 0 ≤ ∫ s in 0..T, ‖u s - v s‖ :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hpt_bound : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ C_val * ∫ s in 0..T, ‖u s - v s‖ := by
    intro t ht
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      hxy_cont hconst_L (Eventually.of_forall fun _ ↦ L.coe_nonneg) hgr_in t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hgr
    calc ‖x t - y t‖ ≤ ((L : ℝ) * ∫ s in 0..T, ‖u s - v s‖) * Real.exp (t * (L : ℝ)) := hgr
      _ ≤ ((L : ℝ) * ∫ s in 0..T, ‖u s - v s‖) * Real.exp ((L : ℝ) * T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2, L.coe_nonneg]))
            (mul_nonneg L.coe_nonneg hI_nn)
      _ = C_val * ∫ s in 0..T, ‖u s - v s‖ := by ring
  have hcs := sq_intervalIntegral_le hT huv_iv huv2_iv
  have hxy2_iv : IntervalIntegrable (fun t ↦ ‖x t - y t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hxy_cont.pow 2).integrableOn_Icc
  have hprod_iv : IntervalIntegrable (fun t ↦ ‖x t - y t‖ * ‖u t - v t‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_cont_mul_l1 hxy_cont (fun _ _ ↦ norm_nonneg _) huv_int fun _ ↦ norm_nonneg _)
  have hle1 : (∫ t in 0..T, ‖x t - y t‖ ^ 2) ≤
      ∫ _t in 0..T, (C_val * ∫ s in 0..T, ‖u s - v s‖) ^ 2 :=
    intervalIntegral.integral_mono_on hT hxy2_iv intervalIntegrable_const fun t ht ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn hI_nn)).mpr (hpt_bound t ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle1
  have hle2 : (∫ t in 0..T, ‖x t - y t‖ * ‖u t - v t‖) ≤
      ∫ t in 0..T, (C_val * ∫ s in 0..T, ‖u s - v s‖) * ‖u t - v t‖ :=
    intervalIntegral.integral_mono_on hT hprod_iv (huv_iv.const_mul _) fun t ht ↦
      mul_le_mul_of_nonneg_right (hpt_bound t ht) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hle2
  refine ⟨?_, ?_⟩
  · calc (∫ t in 0..T, ‖x t - y t‖ ^ 2) ≤ T * (C_val ^ 2 * (∫ s in 0..T, ‖u s - v s‖) ^ 2) := by
          linarith
      _ ≤ T * (C_val ^ 2 * (T * ∫ s in 0..T, ‖u s - v s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg C_val)) hT
      _ = (C_val * T) ^ 2 * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by ring
  · calc (∫ t in 0..T, ‖x t - y t‖ * ‖u t - v t‖) ≤ C_val * (∫ s in 0..T, ‖u s - v s‖) ^ 2 := by
          nlinarith
      _ ≤ C_val * (T * ∫ s in 0..T, ‖u s - v s‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hC_nn
      _ = C_val * T * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by ring

private theorem intervalIntegrable_inner_l1_cont {T : ℝ} (hT : 0 ≤ T) {g z : ℝ → E₆}
    (hg : IntegrableOn g (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ inner ℝ (g t) (z t)) volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  refine (hg.norm.const_mul (max 0 Mz)).mono' (continuous_inner.comp_aestronglyMeasurable₂
    hg.aestronglyMeasurable (hz.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (norm_inner_le_norm _ _).trans (mul_comm ‖g t‖ (max 0 Mz) ▸
    mul_le_mul_of_nonneg_left ((hMz t ht).trans (le_max_right 0 Mz)) (norm_nonneg _))

/-- **Exact Cost-Hamiltonian Integral Remainder Identity (`\eqref{eq:B1}`–`\eqref{eq:B3}`)** in
the proof of Lemma 4.1. -/
theorem costFunctional_sub_eq_hamiltonian_add_remainder
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ} {r : E₆ → ℝ} {gradR : E₆ → E₆} {ℓ : E₄ → ℝ}
    {x₀ : E₆} {u v : ℝ → E₄} {x y p : ℝ → E₆}
    (hr : ∀ z, HasGradientAt r (gradR z) z) (hgradR : Continuous gradR)
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hv : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v)
    (hℓu : IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T))
    (hℓv : IntegrableOn (fun t ↦ ℓ (v t)) (Icc 0 T))
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x)
    (hy : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ v y)
    (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    costFunctional r ℓ T x u - costFunctional r ℓ T y v =
      (∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t))) +
      ∫ t in 0..T, ∫ θ in (0 : ℝ)..1, inner ℝ
        (behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
          behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t + θ • (y t - x t)) (p t) (v t))
        (y t - x t) := by
  have hT : 0 ≤ T := hx.nonneg_horizon
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun z ↦ (hr z).continuousAt
  have hrx_iv : IntervalIntegrable (fun t ↦ r (x t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hr_cont.comp_continuousOn hx.continuousOn).integrableOn_Icc
  have hry_iv : IntervalIntegrable (fun t ↦ r (y t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hr_cont.comp_continuousOn hy.continuousOn).integrableOn_Icc
  have hℓu_iv : IntervalIntegrable _ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hℓu
  have hℓv_iv : IntervalIntegrable _ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hℓv
  have hfxu_int := hx.integrableOn_drift hu; have hfyv_int := hy.integrableOn_drift hv
  have hfxv_int : IntegrableOn (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (v t))
      (Icc 0 T) := by
    obtain ⟨R₀, hR₀⟩ := isCompact_Icc.bddAbove_image hx.continuousOn.norm
    obtain ⟨_, M, hM, _⟩ := exists_lipschitz_bound_behavioralSIRDrift
      b δ β γ ξ μStar αMax ηMax μMax νMax (max 0 R₀)
    have hconst : IntegrableOn (fun _ : ℝ ↦ (M : ℝ)) (Icc 0 T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
      (hx.continuousOn.aestronglyMeasurable measurableSet_Icc) hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv.ae_mem] with t ht hvt
    exact hM (x t) (fun i ↦ abs_le.mp <| (PiLp.norm_apply_le (x t) i).trans <|
      (hR₀ ⟨t, ht, rfl⟩).trans (le_max_right 0 R₀)) (v t) hvt
  have hinner_p {g : ℝ → E₆} (hg : IntegrableOn g (Icc 0 T)) :
      IntervalIntegrable (fun t ↦ inner ℝ (p t) (g t)) volume 0 T := by
    simpa only [real_inner_comm] using intervalIntegrable_inner_l1_cont hT hg hp.continuousOn
  have hHxu_iv : IntervalIntegrable
      (fun t ↦ behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t)) volume 0 T := by
    simp_rw [behavioralHamiltonian_apply]; exact ((hinner_p hfxu_int).add hrx_iv).add hℓu_iv
  have hHxv_iv : IntervalIntegrable
      (fun t ↦ behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t)) volume 0 T := by
    simp_rw [behavioralHamiltonian_apply]; exact ((hinner_p hfxv_int).add hrx_iv).add hℓv_iv
  have hHyv_iv : IntervalIntegrable
      (fun t ↦ behavioralHamiltonian b δ β γ ξ μStar r ℓ (y t) (p t) (v t)) volume 0 T := by
    simp_rw [behavioralHamiltonian_apply]; exact ((hinner_p hfyv_int).add hry_iv).add hℓv_iv
  let g_adj := fun t ↦ behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t)
  have hg_adj_int : IntegrableOn g_adj (Icc 0 T) := by
    have hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint hT
      (aestronglyMeasurable_behavioralSIRStateFDeriv b δ β γ ξ μStar
        (hx.continuousOn.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable)
      (integrableOn_norm_stateFDeriv hx.continuousOn hu)
      (hgradR.comp_continuousOn hx.continuousOn).integrableOn_Icc
    exact (hf.integrableOn_comp hp.continuousOn).neg.congr_fun
      (fun _ _ ↦ by simp [g_adj, behavioralHamiltonianGradX_apply]; abel) measurableSet_Icc
  have hzero_int : IntegrableOn (fun _ : ℝ ↦ ‖(0 : E₆ →L[ℝ] E₆)‖) (Icc 0 T) := by simp
  have hibp := ODE.inner_adjoint_sub_eq_integral (A := fun _ ↦ (0 : E₆ →L[ℝ] E₆))
    (v := fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (y t) (v t) -
      behavioralSIRDrift b δ β γ ξ μStar (x t) (u t))
    (g := g_adj) (y := fun t ↦ y t - x t) (p := p) hT aestronglyMeasurable_const hzero_int
    (hfyv_int.sub hfxu_int) hg_adj_int (hy.continuousOn.sub hx.continuousOn) hp.continuousOn
    (fun t ht ↦ by
      have hfx_t : IntervalIntegrable _ volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hfxu_int.mono_set (Icc_subset_Icc_right ht.2))
      have hfy_t : IntervalIntegrable _ volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hfyv_int.mono_set (Icc_subset_Icc_right ht.2))
      simp only [zero_apply, zero_add, hy.initial, hx.initial, sub_self]
      rw [hy.eq_add_intervalIntegral hv t ht, hx.eq_add_intervalIntegral hu t ht,
        add_sub_add_left_eq_sub, intervalIntegral.integral_sub hfy_t hfx_t])
    (fun t ht ↦ by
      simp only [map_zero, zero_apply, zero_add, hp.terminal, g_adj,
        behavioralHamiltonianGradX_apply]
      exact hp.eq_intervalIntegral hx.continuousOn hu hgradR t ht)
  rw [hp.terminal, inner_zero_left, hy.initial, hx.initial, sub_self, inner_zero_right, sub_zero]
    at hibp
  have hg_yx_iv : IntervalIntegrable (fun t ↦ inner ℝ (g_adj t) (y t - x t)) volume 0 T :=
    intervalIntegrable_inner_l1_cont hT hg_adj_int (hy.continuousOn.sub hx.continuousOn)
  have hpf_diff_iv : IntervalIntegrable (fun t ↦ inner ℝ (p t)
      (behavioralSIRDrift b δ β γ ξ μStar (y t) (v t) -
        behavioralSIRDrift b δ β γ ξ μStar (x t) (u t))) volume 0 T :=
    hinner_p (hfyv_int.sub hfxu_int)
  rw [intervalIntegral.integral_sub hpf_diff_iv hg_yx_iv] at hibp
  have hftc_line (t : ℝ) :
      (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (y t) (p t) (v t)) +
        inner ℝ (g_adj t) (y t - x t) =
      ∫ θ in (0 : ℝ)..1, inner ℝ (g_adj t - behavioralHamiltonianGradX b δ β γ ξ μStar gradR
        (x t + θ • (y t - x t)) (p t) (v t)) (y t - x t) := by
    let φ : ℝ → ℝ := fun θ ↦
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t + θ • (y t - x t)) (p t) (v t)
    let dφ : ℝ → ℝ := fun θ ↦ inner ℝ (behavioralHamiltonianGradX b δ β γ ξ μStar gradR
      (x t + θ • (y t - x t)) (p t) (v t)) (y t - x t)
    have hseg : Continuous (fun θ : ℝ ↦ x t + θ • (y t - x t)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hdφ_eq : dφ = fun θ ↦ inner ℝ
        ((behavioralSIRStateFDeriv b δ β γ ξ μStar (x t + θ • (y t - x t)) (v t)).adjoint (p t) +
          gradR (x t + θ • (y t - x t))) (y t - x t) := by
      ext θ; simp only [dφ, behavioralHamiltonianGradX_apply]
    have hdφ_cont : Continuous dφ := hdφ_eq ▸
      ((((ContinuousLinearMap.apply ℝ _ (p t)).continuous.comp
        ContinuousLinearMap.adjoint.continuous).comp ((continuous_behavioralSIRStateFDeriv
          b δ β γ ξ μStar).comp (hseg.prodMk continuous_const))).add
        (hgradR.comp hseg)).inner continuous_const
    have hint_φ := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ) (fun θ _ ↦ by
      have hf := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_behavioralHamiltonian_state
        b δ β γ ξ μStar ℓ (hr (x t + θ • (y t - x t))) (p t) (v t))
      have hs : HasDerivAt (fun s : ℝ ↦ x t + s • (y t - x t)) (y t - x t) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (y t - x t)).const_add (x t)
      simpa only [Function.comp_def, φ, dφ, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt θ hs) (hdφ_cont.intervalIntegrable 0 1)
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hdφ_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hint_φ]
    simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel]; ring
  rw [costFunctional_def, costFunctional_def]
  have hb1 : (∫ t in 0..T, (r (x t) + ℓ (u t))) - (∫ t in 0..T, (r (y t) + ℓ (v t))) =
      (∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t))) +
      ((∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (y t) (p t) (v t))) +
      ∫ t in 0..T, inner ℝ (p t) (behavioralSIRDrift b δ β γ ξ μStar (y t) (v t) -
        behavioralSIRDrift b δ β γ ξ μStar (x t) (u t))) := by
    rw [← intervalIntegral.integral_sub (hrx_iv.add hℓu_iv) (hry_iv.add hℓv_iv),
      ← intervalIntegral.integral_add (hHxv_iv.sub hHyv_iv) hpf_diff_iv,
      ← intervalIntegral.integral_add (hHxu_iv.sub hHxv_iv)
        ((hHxv_iv.sub hHyv_iv).add hpf_diff_iv)]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [behavioralHamiltonian_apply, inner_sub_right]; ring
  rw [hb1, (by linarith : (∫ t in 0..T, inner ℝ (p t)
      (behavioralSIRDrift b δ β γ ξ μStar (y t) (v t) -
        behavioralSIRDrift b δ β γ ξ μStar (x t) (u t))) =
      ∫ t in 0..T, inner ℝ (g_adj t) (y t - x t)),
    ← intervalIntegral.integral_add (hHxv_iv.sub hHyv_iv) hg_yx_iv]
  exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ hftc_line t)

/-- **Lemma 4.1 (`\label{lem:JHrelation}`, symmetric two-sided form)**: assuming Proposition 2.1
hypotheses and that `r` has a `K_r`-Lipschitz gradient `gradR`, there exists `c > 0` (independent
of `ℓ`, `u`, `v`) such that $|J(x, u) - J(y, v) - \int_0^T (\mathcal{H}(x, p, u) -
\mathcal{H}(x, p, v)) \, dt| \le c \int_0^T \|u(t) - v(t)\|_2^2 \, dt$. -/
theorem exists_costFunctional_sub_hamiltonian_abs_le {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T) {x₀ : E₆}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) {r : E₆ → ℝ} {gradR : E₆ → E₆} {K_r : ℝ≥0}
    (hr : ∀ z, HasGradientAt r (gradR z) z) (hLipR : LipschitzWith K_r gradR) :
    ∃ c > 0, ∀ (ℓ : E₄ → ℝ) {u v : ℝ → E₄},
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) → IntegrableOn (fun t ↦ ℓ (v t)) (Icc 0 T) →
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let y := controlToState b δ β γ ξ μStar T x₀ v
      let p := costateSol b δ β γ ξ μStar T gradR x u
      |costFunctional r ℓ T x u - costFunctional r ℓ T y v - ∫ t in 0..T,
          (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) -
            behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t))| ≤
        c * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by
  let R : ℝ := max (totalPop x₀) (b / δ)
  obtain ⟨L_J, _, _, hL_J⟩ :=
    exists_lipschitz_bound_behavioralSIRStateFDeriv b δ β γ ξ μStar αMax ηMax μMax νMax R
  obtain ⟨P_max, hP_max⟩ := exists_norm_costateSol_le
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hLipR.continuous
  obtain ⟨C_S, hC_S⟩ := exists_state_diff_bounds hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
  let L_H : ℝ := (L_J : ℝ) * (P_max : ℝ) + (K_r : ℝ)
  have hLH_nn : 0 ≤ L_H := by positivity
  let c : ℝ := L_H * (((C_S : ℝ) * T) ^ 2 + (C_S : ℝ) * T) + 1
  refine ⟨c, by positivity, fun ℓ {u v} hu hv hℓu hℓv ↦ ?_⟩
  intro x y p
  obtain ⟨hx_sol, hx_box⟩ := controlToState_mem_boxCube
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  obtain ⟨hy_sol, hy_box⟩ := controlToState_mem_boxCube
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hv
  have hp_sol := isBehavioralCostateSol_costateSol
    b δ β γ ξ μStar hT hLipR.continuous hx_sol.continuousOn hu
  have hid := costFunctional_sub_eq_hamiltonian_add_remainder
    hr hLipR.continuous hu hv hℓu hℓv hx_sol hy_sol hp_sol
  rw [show costFunctional r ℓ T x u - costFunctional r ℓ T y v -
      (∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t))) =
      ∫ t in 0..T, ∫ θ in (0 : ℝ)..1,
        inner ℝ (behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
          behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t + θ • (y t - x t)) (p t) (v t))
          (y t - x t) by linarith, ← Real.norm_eq_abs]
  have hxy_cont : ContinuousOn (fun s ↦ ‖x s - y s‖) (Icc 0 T) :=
    (hx_sol.continuousOn.sub hy_sol.continuousOn).norm
  have hxy2_iv : IntervalIntegrable (fun t ↦ ‖x t - y t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hxy_cont.pow 2).integrableOn_Icc
  have hprod_iv : IntervalIntegrable (fun t ↦ ‖x t - y t‖ * ‖u t - v t‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_cont_mul_l1 hxy_cont (fun _ _ ↦ norm_nonneg _)
        (integrableOn_control_diff hu hv).1 fun _ ↦ norm_nonneg _)
  have hpt : ∀ᵐ t ∂volume, t ∈ Ioc 0 T →
      ‖∫ θ in (0 : ℝ)..1,
        inner ℝ (behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
          behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t + θ • (y t - x t)) (p t) (v t))
          (y t - x t)‖ ≤ L_H * (‖x t - y t‖ ^ 2 + ‖x t - y t‖ * ‖u t - v t‖) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu.ae_mem.and hv.ae_mem)]
      with t huvt ht_Ioc
    have ht : t ∈ Icc 0 T := ⟨ht_Ioc.1.le, ht_Ioc.2⟩
    have hθ_pt : ∀ᵐ θ ∂volume, θ ∈ Ioc (0 : ℝ) 1 →
        ‖inner ℝ (behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
          behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t + θ • (y t - x t)) (p t) (v t))
          (y t - x t)‖ ≤ L_H * (‖x t - y t‖ ^ 2 + ‖x t - y t‖ * ‖u t - v t‖) := by
      refine Eventually.of_forall fun θ hθ ↦ ?_
      let z := x t + θ • (y t - x t)
      have hz_box : z ∈ ODE.boxCube (Fin 6) (-R) R :=
        (show z = (1 - θ) • x t + θ • y t by simp [z]; module) ▸
          ODE.convex_boxCube (Fin 6) (-R) R (hx_box t ht) (hy_box t ht)
            (by linarith [hθ.2]) hθ.1.le (by ring)
      have hxz : ‖x t - z‖ ≤ ‖x t - y t‖ := by
        rw [show x t - z = -(θ • (y t - x t)) by simp [z], norm_neg, norm_smul,
          Real.norm_of_nonneg hθ.1.le, norm_sub_rev]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
      let ΔA := behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t) -
        behavioralSIRStateFDeriv b δ β γ ξ μStar z (v t)
      have hadj_le : ‖ΔA.adjoint (p t)‖ ≤
          (L_J : ℝ) * (P_max : ℝ) * (‖x t - y t‖ + ‖u t - v t‖) := by
        calc ‖ΔA.adjoint (p t)‖ ≤ ‖ΔA.adjoint‖ * ‖p t‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖ΔA‖ * ‖p t‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ ((L_J : ℝ) * (‖x t - z‖ + ‖u t - v t‖)) * (P_max : ℝ) :=
              mul_le_mul (hL_J (x t) (hx_box t ht) z hz_box (u t) (huvt ht).1 (v t) (huvt ht).2)
                (hP_max hu t ht) (norm_nonneg _) (by positivity)
          _ ≤ ((L_J : ℝ) * (‖x t - y t‖ + ‖u t - v t‖)) * (P_max : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) L_J.coe_nonneg) P_max.coe_nonneg
          _ = (L_J : ℝ) * (P_max : ℝ) * (‖x t - y t‖ + ‖u t - v t‖) := by ring
      have hgr_le : ‖gradR (x t) - gradR z‖ ≤ (K_r : ℝ) * (‖x t - y t‖ + ‖u t - v t‖) :=
        (by simpa [dist_eq_norm] using hLipR.dist_le_mul (x t) z :
          ‖gradR (x t) - gradR z‖ ≤ (K_r : ℝ) * ‖x t - z‖).trans
          (mul_le_mul_of_nonneg_left (hxz.trans (le_add_of_nonneg_right (norm_nonneg _)))
            K_r.coe_nonneg)
      have hgradH_le : ‖behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
          behavioralHamiltonianGradX b δ β γ ξ μStar gradR z (p t) (v t)‖ ≤
          L_H * (‖x t - y t‖ + ‖u t - v t‖) := by
        rw [show behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
            behavioralHamiltonianGradX b δ β γ ξ μStar gradR z (p t) (v t) =
            ΔA.adjoint (p t) + (gradR (x t) - gradR z) by
          simp [ΔA, behavioralHamiltonianGradX_apply]; abel]
        exact (norm_add_le _ _).trans (by dsimp only [L_H]; linarith)
      calc ‖inner ℝ (behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
              behavioralHamiltonianGradX b δ β γ ξ μStar gradR z (p t) (v t)) (y t - x t)‖
        _ ≤ ‖behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t) -
              behavioralHamiltonianGradX b δ β γ ξ μStar gradR z (p t) (v t)‖ * ‖y t - x t‖ :=
            norm_inner_le_norm _ _
        _ ≤ (L_H * (‖x t - y t‖ + ‖u t - v t‖)) * ‖x t - y t‖ := by
            rw [norm_sub_rev (y t) (x t)]
            exact mul_le_mul_of_nonneg_right hgradH_le (norm_nonneg _)
        _ = L_H * (‖x t - y t‖ ^ 2 + ‖x t - y t‖ * ‖u t - v t‖) := by ring
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one hθ_pt intervalIntegrable_const
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le hT hpt
    ((hxy2_iv.add hprod_iv).const_mul L_H)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hxy2_iv hprod_iv]
    at hint_le
  obtain ⟨hL2_x, hL2_xu⟩ := hC_S hu hv
  have hI_u2_nn : 0 ≤ ∫ t in 0..T, ‖u t - v t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  exact hint_le.trans ((mul_le_mul_of_nonneg_left (add_le_add hL2_x hL2_xu) hLH_nn).trans
    (by dsimp only [c]; nlinarith))

/-- **Lemma 4.1 (`\label{lem:JHrelation}`, literal `\eqref{eq:B0}`)**:
$J(x, u) - J(y, v) \le \int_0^T (\mathcal{H}(x, p, u) - \mathcal{H}(x, p, v)) \, dt +
c \|u - v\|_{L^2}^2$. -/
theorem exists_costFunctional_sub_le_hamiltonian_add_sq
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T) {x₀ : E₆}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) {r : E₆ → ℝ} {gradR : E₆ → E₆} {K_r : ℝ≥0}
    (hr : ∀ z, HasGradientAt r (gradR z) z) (hLipR : LipschitzWith K_r gradR) :
    ∃ c > 0, ∀ (ℓ : E₄ → ℝ) {u v : ℝ → E₄},
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) → IntegrableOn (fun t ↦ ℓ (v t)) (Icc 0 T) →
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let y := controlToState b δ β γ ξ μStar T x₀ v
      let p := costateSol b δ β γ ξ μStar T gradR x u
      costFunctional r ℓ T x u - costFunctional r ℓ T y v ≤
        (∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) -
          behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t))) +
        c * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := exists_costFunctional_sub_hamiltonian_abs_le
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr hLipR
  exact ⟨c, hc, fun ℓ {u v} hu hv hℓu hℓv ↦ by linarith [(abs_le.mp (hbound ℓ hu hv hℓu hℓv)).2]⟩

/-- **Lemma 4.1 (`\label{lem:JHrelation}`, descent direction for Theorem 4.2)**:
$J(y, v) - J(x, u) \le \int_0^T (\mathcal{H}(x, p, v) - \mathcal{H}(x, p, u)) \, dt +
c \|u - v\|_{L^2}^2$, where `p` is the costate trajectory corresponding to `(x, u)`. -/
theorem exists_costFunctional_sub_rev_le_hamiltonian_add_sq
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T) {x₀ : E₆}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) {r : E₆ → ℝ} {gradR : E₆ → E₆} {K_r : ℝ≥0}
    (hr : ∀ z, HasGradientAt r (gradR z) z) (hLipR : LipschitzWith K_r gradR) :
    ∃ c > 0, ∀ (ℓ : E₄ → ℝ) {u v : ℝ → E₄},
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v →
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) → IntegrableOn (fun t ↦ ℓ (v t)) (Icc 0 T) →
      let x := controlToState b δ β γ ξ μStar T x₀ u
      let y := controlToState b δ β γ ξ μStar T x₀ v
      let p := costateSol b δ β γ ξ μStar T gradR x u
      costFunctional r ℓ T y v - costFunctional r ℓ T x u ≤
        (∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t) -
          behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t))) +
        c * ∫ t in 0..T, ‖u t - v t‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := exists_costFunctional_sub_hamiltonian_abs_le
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr hLipR
  refine ⟨c, hc, fun ℓ {u v} hu hv hℓu hℓv ↦ ?_⟩
  intro x y p
  have habs := (abs_le.mp (hbound ℓ hu hv hℓu hℓv)).1
  have hneg : -(∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t) -
      behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t))) =
      ∫ t in 0..T, (behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (v t) -
        behavioralHamiltonian b δ β γ ξ μStar r ℓ (x t) (p t) (u t)) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

end Papers.arxiv_2509_09075
