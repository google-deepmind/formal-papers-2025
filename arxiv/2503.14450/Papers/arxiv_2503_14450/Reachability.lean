module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14450.SchrodingerSystem
public import Papers.arxiv_2503_14450.VectorFieldFlows

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Unitary PDE Residual Bounds, Reachability, and Simplified 4-Mode System

This module builds the Grönwall-free unitary Duhamel stability bound, approximate reachability
transitivity, and 4-mode Schrödinger system Eq. (1.3) on
$\mathbb{T} = \mathrm{AddCircle}(2\pi)$ for Eugenio Pozzoli and Alessandro Scagliotti,
*Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».norm_torusSchrodingerPropagator_sub_le_integral_residual`:
  unitary PDE residual estimate
  $\|\psi_{\mathrm{exact}}(t) - \psi(t)\|_{L^2} \le \int_0^t \|r\|$.
* `Papers.«arxiv-2503.14450».IsTorusApproxReachable`,
  `Papers.«arxiv-2503.14450».IsTorusSmallTimeApproxReachable`,
  `Papers.«arxiv-2503.14450».IsTorusSmallTimeApproxReachable.trans`: reachability predicates on
  $\mathbb{T}$ and concatenation closure.
* `Papers.«arxiv-2503.14450».simplifiedPotentials`,
  `Papers.«arxiv-2503.14450».continuous_simplifiedPotentials`: the four-mode trigonometric control
  potentials $(\cos x, \sin x, \cos 2x, \cos 4x)$ of Eq. (1.3).

## Source correspondence

* `main.tex`, Section 1.1–1.2 (Eq. (1.1), Eq. (1.3), lines 93–153) and Section 2 (lines 197–225).

## Formalization notes

None in the scope of this module.
-/

public section

noncomputable section

open Complex ContinuousMap Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2503_14450

/-! ### 1. Unitary PDE residual Duhamel bound -/

private lemma norm_sq_integral_eq_two_mul_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {g : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Icc 0 t)) :
    ‖∫ s in 0..t, g s‖ ^ 2 = 2 * ∫ s in 0..t, (⟪∫ τ in 0..s, g τ, g s⟫_ℂ).re := by
  have hg_ioc := hg.mono_set Ioc_subset_Icc_self
  have hinner_sq : (‖∫ s in 0..t, g s‖ ^ 2 : ℝ) = (⟪∫ s in 0..t, g s, ∫ s in 0..t, g s⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  let M : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ (⟪g s₁, g s₂⟫_ℂ).re
  let μ₂ := (volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))
  have hM_int : Integrable (Function.uncurry M) μ₂ :=
    (hg_ioc.norm.mul_prod hg_ioc.norm).mono'
      ((Complex.continuous_re.comp continuous_inner).comp_aestronglyMeasurable
        (hg_ioc.aestronglyMeasurable.comp_fst.prodMk hg_ioc.aestronglyMeasurable.comp_snd))
      (Eventually.of_forall fun p ↦ (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hg_ii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hg
  have hinner_left_comm (s₀ : E) (u : ℝ) (hu0 : 0 ≤ u) (hu : IntegrableOn g (Icc 0 u)) :
      ⟪∫ s₁ in (0 : ℝ)..u, g s₁, s₀⟫_ℂ = ∫ s₁ in (0 : ℝ)..u, ⟪g s₁, s₀⟫_ℂ := by
    have hii : IntervalIntegrable g volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu0).mpr hu
    have hi_c := (innerSL ℂ s₀).intervalIntegral_comp_comm hii
    have hconj := congrArg (starRingEnd ℂ) hi_c
    change conj (∫ x in 0..u, ⟪s₀, g x⟫_ℂ) = conj ⟪s₀, ∫ x in 0..u, g x⟫_ℂ at hconj
    rw [inner_conj_symm] at hconj
    have hi_c2 : IntervalIntegrable (fun x ↦ ⟪s₀, g x⟫_ℂ) volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu0).mpr ((innerSL ℂ s₀).integrable_comp hu)
    have hcom := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi_c2
    change ∫ x in 0..u, conj ⟪s₀, g x⟫_ℂ = conj (∫ x in 0..u, ⟪s₀, g x⟫_ℂ) at hcom
    rw [← hconj, ← hcom]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [inner_conj_symm]
  have hsq_double : ‖∫ s in 0..t, g s‖ ^ 2 = ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, M s₁ s₂ := by
    rw [hinner_sq, hinner_left_comm (∫ s₂ in (0 : ℝ)..t, g s₂) t ht hg]
    have h2 (s₁ : ℝ) : ⟪g s₁, ∫ s₂ in (0 : ℝ)..t, g s₂⟫_ℂ =
        ∫ s₂ in (0 : ℝ)..t, ⟪g s₁, g s₂⟫_ℂ :=
      ((innerSL ℂ (g s₁)).intervalIntegral_comp_comm hg_ii).symm
    simp_rw [h2]
    have hi_outer :
        IntervalIntegrable (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..t, ⟪g s₁, g s₂⟫_ℂ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      have heq_f : (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..t, ⟪g s₁, g s₂⟫_ℂ) =
          fun s₁ ↦ ⟪g s₁, ∫ s₂ in (0 : ℝ)..t, g s₂⟫_ℂ := funext fun s₁ ↦ (h2 s₁).symm
      rw [heq_f]
      exact (hg.norm.mul_const ‖∫ s₂ in (0 : ℝ)..t, g s₂‖).mono'
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
          hg.aestronglyMeasurable) (Eventually.of_forall fun s₁ ↦ norm_inner_le_norm _ _)
    have hre_out : (∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, ⟪g s₁, g s₂⟫_ℂ).re =
        ∫ s₁ in (0 : ℝ)..t, (∫ s₂ in (0 : ℝ)..t, ⟪g s₁, g s₂⟫_ℂ).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hi_outer).symm
    rw [hre_out]
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    have hi_in : IntervalIntegrable (fun s₂ ↦ ⟪g s₁, g s₂⟫_ℂ) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr ((innerSL ℂ (g s₁)).integrable_comp hg)
    exact (Complex.reCLM.intervalIntegral_comp_comm hi_in).symm
  let T_tri : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ if s₁ ≤ s₂ then M s₁ s₂ else 0
  have hT_int : Integrable (Function.uncurry T_tri) μ₂ := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hae_T : AEStronglyMeasurable (Function.uncurry T_tri) μ₂ :=
      (hM_int.aestronglyMeasurable.restrict.piecewise hmeas.nullMeasurableSet
        aestronglyMeasurable_zero).congr (Eventually.of_forall fun p ↦ by
          change (if p.1 ≤ p.2 then M p.1 p.2 else 0) = if p.1 ≤ p.2 then M p.1 p.2 else 0; rfl)
    refine hM_int.norm.mono' hae_T (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, T_tri]; split_ifs
    · exact le_rfl
    · simp only [abs_zero, abs_nonneg]
  have hM_symm (s₁ s₂ : ℝ) : M s₁ s₂ = M s₂ s₁ := by
    dsimp [M]; rw [← inner_conj_symm, Complex.conj_re]
  have hdiag_ae : ∀ᵐ p ∂μ₂, M p.1 p.2 = T_tri p.1 p.2 + T_tri p.2 p.1 := by
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag0 : μ₂ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      have hsing (x : ℝ) :
          (volume.restrict (Ioc 0 t)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        have hset : (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {x} := by ext y; simp [eq_comm]
        rw [hset, Measure.restrict_apply (measurableSet_singleton x)]
        exact measure_mono_null inter_subset_left (measure_singleton x)
      simp only [hsing, lintegral_zero]
    rw [eventually_iff_exists_mem]
    refine ⟨{p : ℝ × ℝ | p.1 ≠ p.2}, ?_, fun p hp ↦ ?_⟩
    · rw [mem_ae_iff, show {p : ℝ × ℝ | p.1 ≠ p.2}ᶜ = {p : ℝ × ℝ | p.1 = p.2} by ext; simp]
      exact hdiag0
    · dsimp [T_tri]; rcases lt_or_gt_of_ne hp with h | h
      · simp [h.le, not_le.mpr h]
      · simp [not_le.mpr h, h.le, hM_symm]
  have hI_tri : (∫ p, M p.1 p.2 ∂μ₂) = 2 * ∫ p, T_tri p.1 p.2 ∂μ₂ := by
    have hs : Measure.map Prod.swap μ₂ = μ₂ := Measure.prod_swap
    have hT_swap : Integrable (fun p : ℝ × ℝ ↦ T_tri p.2 p.1) μ₂ := by
      rw [← hs] at hT_int
      simpa [Function.comp_def, Function.uncurry] using
        (integrable_map_measure hT_int.aestronglyMeasurable measurable_swap.aemeasurable).mp hT_int
    have hT_eq_swap : (∫ p, T_tri p.2 p.1 ∂μ₂) = ∫ p, T_tri p.1 p.2 ∂μ₂ := by
      have hae_s : AEStronglyMeasurable (Function.uncurry T_tri) (Measure.map Prod.swap μ₂) := by
        rw [hs]; exact hT_int.aestronglyMeasurable
      have hm := integral_map measurable_swap.aemeasurable hae_s
      rw [hs] at hm; exact hm.symm
    calc ∫ p, M p.1 p.2 ∂μ₂
      _ = ∫ p, (T_tri p.1 p.2 + T_tri p.2 p.1) ∂μ₂ := integral_congr_ae hdiag_ae
      _ = (∫ p, T_tri p.1 p.2 ∂μ₂) + ∫ p, T_tri p.2 p.1 ∂μ₂ := integral_add hT_int hT_swap
      _ = 2 * ∫ p, T_tri p.1 p.2 ∂μ₂ := by rw [hT_eq_swap]; ring
  have hM_prod : (∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, M s₁ s₂) = ∫ p, M p.1 p.2 ∂μ₂ := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact (MeasureTheory.integral_prod (Function.uncurry M) hM_int).symm
  have hT_prod :
      (∫ p, T_tri p.1 p.2 ∂μ₂) = ∫ s₂ in (0 : ℝ)..t, ∫ s₁ in (0 : ℝ)..t, T_tri s₁ s₂ := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact MeasureTheory.integral_prod_symm (Function.uncurry T_tri) hT_int
  rw [hsq_double, hM_prod, hI_tri, hT_prod]; congr 1
  refine intervalIntegral.integral_congr fun s₂ hs₂ ↦ ?_
  rw [uIcc_of_le ht] at hs₂
  have hg_s₂ := hg.mono_set (Icc_subset_Icc_right hs₂.2)
  have hi1 : IntervalIntegrable (fun s₁ ↦ T_tri s₁ s₂) volume 0 s₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs₂.1]
    have hae : AEStronglyMeasurable (fun s₁ ↦ M s₁ s₂) (volume.restrict (Icc 0 s₂)) :=
      (Complex.continuous_re.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).comp_aestronglyMeasurable
          hg_s₂.aestronglyMeasurable
    have hM_s₂ : IntegrableOn (fun s₁ ↦ M s₁ s₂) (Icc 0 s₂) :=
      (hg_s₂.norm.mul_const ‖g s₂‖).mono' hae (Eventually.of_forall fun s₁ ↦
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    exact hM_s₂.congr_fun (fun s₁ hs₁ ↦ by simp [T_tri, hs₁.2]) measurableSet_Icc
  have hi2 : IntervalIntegrable (fun s₁ ↦ T_tri s₁ s₂) volume s₂ t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs₂.2]
    refine (integrableOn_zero (μ := volume) (s := Icc s₂ t)).congr_fun_ae ?_
    have h0 : ∀ᵐ s₁ : ℝ, s₁ ≠ s₂ := by simp [ae_iff, measure_singleton]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact h0.mono fun s₁ hs₁ hmem ↦ by
      simp [T_tri, not_le.mpr (lt_of_le_of_ne hmem.1 hs₁.symm)]
  have hzero_s₂ : (∫ s₁ in s₂..t, T_tri s₁ s₂) = 0 := by
    rw [intervalIntegral.integral_of_le hs₂.2]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have h0 : ∀ᵐ s₁ : ℝ, s₁ ≠ s₂ := by simp [ae_iff, measure_singleton]
    exact h0.mono fun s₁ hs₁ hmem ↦ by
      simp [T_tri, not_le.mpr (lt_of_le_of_ne hmem.1.le hs₁.symm)]
  have hpart_s₂ : (∫ s₁ in (0 : ℝ)..s₂, T_tri s₁ s₂) = (⟪∫ τ in 0..s₂, g τ, g s₂⟫_ℂ).re := by
    have hcon : (∫ s₁ in (0 : ℝ)..s₂, T_tri s₁ s₂) = ∫ s₁ in (0 : ℝ)..s₂, (⟪g s₁, g s₂⟫_ℂ).re :=
      intervalIntegral.integral_congr fun s₁ hs₁ ↦ by
        rw [uIcc_of_le hs₂.1] at hs₁; simp [T_tri, M, hs₁.2]
    have hi_c : IntervalIntegrable (fun s₁ ↦ ⟪g s₁, g s₂⟫_ℂ) volume 0 s₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs₂.1).mpr
        ((hg_s₂.norm.mul_const ‖g s₂‖).mono'
          ((continuous_inner.comp (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
            hg_s₂.aestronglyMeasurable) (Eventually.of_forall fun s₁ ↦ norm_inner_le_norm _ _))
    have hre_c := (Complex.reCLM.intervalIntegral_comp_comm hi_c).symm
    change (∫ x in 0..s₂, ⟪g x, g s₂⟫_ℂ).re = ∫ x in 0..s₂, (⟪g x, g s₂⟫_ℂ).re at hre_c
    rw [hcon, ← hre_c, hinner_left_comm (g s₂) s₂ hs₂.1 hg_s₂]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hzero_s₂, add_zero, hpart_s₂]

private lemma bihari_sqrt_bound {T : ℝ} {n_δ n_r : ℝ → ℝ}
    (hn_δ_nn : ∀ s : ℝ, 0 ≤ n_δ s) (hn_r_nn : ∀ s : ℝ, 0 ≤ n_r s)
    (hr_int : IntegrableOn n_r (Icc 0 T))
    (hδr_intT : IntegrableOn (fun s ↦ n_δ s * n_r s) (Icc 0 T))
    (hnorm_sq_le : ∀ τ ∈ Icc 0 T, n_δ τ ^ 2 ≤ 2 * ∫ s in 0..τ, n_δ s * n_r s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : n_δ t ≤ ∫ s in 0..t, n_r s := by
  apply le_of_forall_pos_le_add; intro ε hε
  let Φ : ℝ → ℝ := fun τ ↦ ε ^ 2 + 2 * ∫ s in 0..τ, n_δ s * n_r s
  have hΦ_ge : ∀ τ ∈ Icc 0 t, ε ^ 2 ≤ Φ τ := fun τ hτ ↦ by
    have hint_nn : (0 : ℝ) ≤ ∫ s in 0..τ, n_δ s * n_r s :=
      intervalIntegral.integral_nonneg (μ := volume) hτ.1
        fun s _ ↦ mul_nonneg (hn_δ_nn s) (hn_r_nn s)
    dsimp [Φ]; linarith
  have hδ_le_sqrt : ∀ τ ∈ Icc 0 t, n_δ τ ≤ Real.sqrt (Φ τ) := fun τ hτ ↦ by
    rw [← Real.sqrt_sq (hn_δ_nn τ)]
    exact Real.sqrt_le_sqrt (by linarith [hnorm_sq_le τ ⟨hτ.1, hτ.2.trans ht.2⟩, sq_nonneg ε])
  have hΦ_ii : IntervalIntegrable (fun s ↦ 2 * (n_δ s * n_r s)) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hδr_intT.mono_set (Icc_subset_Icc_right ht.2))).const_mul 2
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 t :=
    ((LipschitzWith.const (ε ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval).add (by
      have heq : (fun τ ↦ 2 * ∫ s in 0..τ, n_δ s * n_r s) =
          fun τ ↦ ∫ s in 0..τ, 2 * (n_δ s * n_r s) := funext fun τ ↦ by
        rw [intervalIntegral.integral_const_mul]
      rw [heq]; exact hΦ_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hΦ_deriv : ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      HasDerivAt Φ (2 * (n_δ τ * n_r τ)) τ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hΦ_ii.ae_hasDerivAt_integral, volume.ae_ne 0, volume.ae_ne t]
      with τ hτ h0 ht' hmem
    have hmem_u : τ ∈ uIcc 0 t := uIcc_of_le ht.1 ▸ hmem
    refine ((hτ hmem_u 0 left_mem_uIcc).const_add (ε ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hmem.1.lt_of_ne' h0) (hmem.2.lt_of_ne ht')] with s _
    dsimp [Φ]; rw [intervalIntegral.integral_const_mul]
  let Wf : ℝ → ℝ := fun τ ↦ Real.sqrt (Φ τ)
  have hW_ac : AbsolutelyContinuousOnInterval Wf 0 t := by
    let K : ℝ≥0 := ⟨(2 * ε)⁻¹, by positivity⟩
    have hlip : LipschitzOnWith K Real.sqrt (Ici (ε ^ 2)) := by
      refine (convex_Ici (ε ^ 2)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun x ↦ (2 * Real.sqrt x)⁻¹) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hx_pos : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hε) hx
        simpa [one_div] using (Real.hasDerivAt_sqrt hx_pos.ne').hasDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        change (2 * Real.sqrt x)⁻¹ ≤ (2 * ε)⁻¹
        have hsqrt_le : Real.sqrt (ε ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
        rw [Real.sqrt_sq hε.le] at hsqrt_le
        have hε2 : 0 < 2 * ε := by positivity
        exact inv_anti₀ hε2 (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
    exact hlip.comp_absolutelyContinuousOnInterval
      (fun τ hτ ↦ hΦ_ge τ (uIcc_of_le ht.1 ▸ hτ)) hΦ_ac
  have hW_deriv : ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      HasDerivAt Wf ((n_δ τ * n_r τ) / Wf τ) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hΦ_deriv] with τ hτ hΦd
    have hpos : 0 < Φ τ := lt_of_lt_of_le (sq_pos_of_pos hε) (hΦ_ge τ hτ)
    have hW_pos : Wf τ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp τ hΦd).congr_deriv ?_
    change (1 / (2 * Real.sqrt (Φ τ))) * (2 * (n_δ τ * n_r τ)) = (n_δ τ * n_r τ) / Wf τ
    have hsqrt_eq : Real.sqrt (Φ τ) = Wf τ := rfl
    rw [hsqrt_eq]; field_simp [hW_pos]
  have hW_deriv_u : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → HasDerivAt Wf ((n_δ τ * n_r τ) / Wf τ) τ := by
    have h' := (ae_restrict_iff' measurableSet_Icc).mp hW_deriv
    exact h'.mono fun τ hτ hmem ↦ hτ (by
      have hm : τ ∈ uIcc 0 t := uIoc_subset_uIcc hmem
      rwa [uIcc_of_le ht.1] at hm)
  have hW_eq : ∫ τ in 0..t, (n_δ τ * n_r τ) / Wf τ = Wf t - Wf 0 :=
    hW_ac.integral_eq_sub_of_ae_hasDerivAt hW_deriv_u
  have hW_le : Wf t - Wf 0 ≤ ∫ τ in 0..t, n_r τ := by
    rw [← hW_eq]
    have hi_W : IntervalIntegrable (fun τ ↦ (n_δ τ * n_r τ) / Wf τ) volume 0 t :=
      hW_ac.intervalIntegrable_of_ae_hasDerivAt hW_deriv_u
    have hi_r : IntervalIntegrable n_r volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hr_int.mono_set (Icc_subset_Icc_right ht.2))
    refine intervalIntegral.integral_mono_on ht.1 hi_W hi_r fun τ hτ ↦ ?_
    have hW_pos : 0 < Wf τ := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hε) (hΦ_ge τ hτ))
    rw [div_le_iff₀ hW_pos]
    exact (mul_le_mul_of_nonneg_right (hδ_le_sqrt τ hτ) (hn_r_nn τ)).trans_eq (mul_comm _ _)
  have hW0 : Wf 0 = ε := by dsimp [Wf, Φ]; simp [Real.sqrt_sq hε.le]
  have hWt : n_δ t ≤ Wf t := hδ_le_sqrt t ⟨ht.1, le_rfl⟩
  rw [hW0] at hW_le; linarith [hW_le, hWt]

/-- **Unitary PDE residual stability (Duhamel bound)**:
Suppose $\psi_{\mathrm{ansatz}} \colon \mathbb{R} \to L^2(\mathbb{T}, \mathbb{C})$ is
continuous on $[0, T]$ and admits an $L^1$ residual
$r \colon \mathbb{R} \to L^2(\mathbb{T}, \mathbb{C})$ such that in the interaction picture
$S_0(-t)\psi_{\mathrm{ansatz}}(t)$ has $L^1$-integral representation with initial value
$\psi_0$ and derivative
$-i S_0(-s)B(u(s))\psi_{\mathrm{ansatz}}(s) + S_0(-s)r(s)$ (corresponding to
$\partial_t \psi_{\mathrm{ansatz}} + i H(t)\psi_{\mathrm{ansatz}} = r(t)$). Then for all
$t \in [0, T]$,
$$\|\psi_{\mathrm{exact}}(t) - \psi_{\mathrm{ansatz}}(t)\|_{L^2}
  \le \int_0^t \|r(s)\|_{L^2}\,ds.$$ -/
theorem norm_torusSchrodingerPropagator_sub_le_integral_residual
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    {ψ r : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hψ : ContinuousOn ψ (Icc 0 T))
    (hr : IntegrableOn r (Icc 0 T))
    (hres : ∀ t ∈ Icc 0 T,
      freeSchrodingerVolGroup (-t) (ψ t) = ψ₀ +
        ∫ s in 0..t,
          (interactionVectorField V W u s (freeSchrodingerVolGroup (-s) (ψ s)) +
            freeSchrodingerVolGroup (-s) (r s)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖torusSchrodingerPropagator V W T u hu ψ₀ t - ψ t‖ ≤ ∫ s in 0..t, ‖r s‖ := by
  let z_ex : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    torusInteractionPropagator V W T u hu ψ₀
  let z_ap : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    fun s ↦ freeSchrodingerVolGroup (-s) (ψ s)
  let δ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) := fun s ↦ z_ex s - z_ap s
  have hz_ex_cont : ContinuousOn z_ex (Icc 0 T) :=
    continuousOn_torusInteractionPropagator V W T u hu ψ₀
  have hz_ap_cont : ContinuousOn z_ap (Icc 0 T) :=
    Continuous.comp_continuousOn'
      (g := fun p : ℝ × Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) ↦
        freeSchrodingerVolGroup p.1 p.2)
      (f := fun s ↦ (-s, ψ s)) continuous_freeSchrodingerVolGroup_uncurry
      (continuousOn_neg.prodMk hψ)
  have hδ_cont : ContinuousOn δ (Icc 0 T) := hz_ex_cont.sub hz_ap_cont
  have hf := isCaratheodoryLipschitzOn_interactionVectorField V W hT hu
  have hF_ap_int : IntegrableOn (fun s ↦ interactionVectorField V W u s (z_ap s)) (Icc 0 T) :=
    hf.integrableOn_comp hz_ap_cont
  have hSr_int : IntegrableOn (fun s ↦ freeSchrodingerVolGroup (-s) (r s)) (Icc 0 T) := by
    have hae_neg : AEStronglyMeasurable (fun s : ℝ ↦ -s) (volume.restrict (Icc 0 T)) :=
      continuous_neg.aestronglyMeasurable
    have hae_pair : AEStronglyMeasurable (fun s : ℝ ↦ (-s, r s)) (volume.restrict (Icc 0 T)) :=
      hae_neg.prodMk hr.aestronglyMeasurable
    have hae : AEStronglyMeasurable (fun s ↦ freeSchrodingerVolGroup (-s) (r s))
        (volume.restrict (Icc 0 T)) :=
      Continuous.comp_aestronglyMeasurable
        (g := fun p : ℝ × Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) ↦
          freeSchrodingerVolGroup p.1 p.2)
        (f := fun s ↦ (-s, r s)) continuous_freeSchrodingerVolGroup_uncurry hae_pair
    exact hr.norm.mono' hae (Eventually.of_forall fun s ↦ by rw [LinearIsometryEquiv.norm_map])
  let g : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) := fun s ↦
    interactionVectorField V W u s (δ s) - freeSchrodingerVolGroup (-s) (r s)
  have hg_eq : ∀ s : ℝ, interactionVectorField V W u s (z_ex s) -
      interactionVectorField V W u s (z_ap s) - freeSchrodingerVolGroup (-s) (r s) = g s :=
    fun s ↦ by
      dsimp [g, δ]
      simp only [interactionVectorField_apply, map_sub, smul_sub]
  have hg_int : IntegrableOn g (Icc 0 T) := (hf.integrableOn_comp hδ_cont).sub hSr_int
  have hδ_g_int : ∀ τ ∈ Icc 0 T, δ τ = ∫ s in 0..τ, g s := fun τ hτ ↦ by
    have hex_τ := torusInteractionPropagator_eq_add_intervalIntegral V W hT u hu ψ₀ τ hτ
    have hap_τ := hres τ hτ
    have hi1 : IntervalIntegrable (fun s ↦ interactionVectorField V W u s (z_ex s)) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((hf.integrableOn_comp hz_ex_cont).mono_set (Icc_subset_Icc_right hτ.2))
    have hi2 : IntervalIntegrable (fun s ↦ interactionVectorField V W u s (z_ap s)) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hF_ap_int.mono_set (Icc_subset_Icc_right hτ.2))
    have hi3 : IntervalIntegrable (fun s ↦ freeSchrodingerVolGroup (-s) (r s)) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hSr_int.mono_set (Icc_subset_Icc_right hτ.2))
    have hsub : δ τ = ∫ s in 0..τ,
        (interactionVectorField V W u s (z_ex s) -
          interactionVectorField V W u s (z_ap s) - freeSchrodingerVolGroup (-s) (r s)) := by
      change z_ex τ - z_ap τ = _
      change z_ex τ = _ at hex_τ
      change z_ap τ = _ at hap_τ
      rw [hex_τ, hap_τ, intervalIntegral.integral_add hi2 hi3,
        intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
      abel
    simpa only [hg_eq] using hsub
  have hnorm_sq_eq : ∀ τ ∈ Icc 0 T, ‖δ τ‖ ^ 2 = 2 * ∫ s in 0..τ, (⟪δ s, g s⟫_ℂ).re := by
    intro τ hτ
    have h :=
      norm_sq_integral_eq_two_mul_re_inner hτ.1 (hg_int.mono_set (Icc_subset_Icc_right hτ.2))
    have hδτ : δ τ = ∫ s in 0..τ, g s := hδ_g_int τ hτ
    rw [hδτ]; refine h.trans ?_; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ.1] at hs; rw [hδ_g_int s ⟨hs.1, hs.2.trans hτ.2⟩]
    rfl
  have hre_le : ∀ s : ℝ, (⟪δ s, g s⟫_ℂ).re ≤ ‖δ s‖ * ‖r s‖ := fun s ↦ by
    have hskew : (⟪δ s, interactionVectorField V W u s (δ s)⟫_ℂ).re = 0 := by
      rw [interactionVectorField_apply, inner_smul_right]
      have hiso : ⟪δ s, freeSchrodingerVolGroup (-s)
          (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (δ s)))⟫_ℂ =
          ⟪freeSchrodingerVolGroup s (δ s),
            torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (δ s))⟫_ℂ := by
        have hinv : freeSchrodingerVolGroup (-s) (freeSchrodingerVolGroup s (δ s)) = δ s := by
          have hadd := congrArg (fun U ↦ U (δ s)) (freeSchrodingerVolGroup_add s (-s))
          simpa [freeSchrodingerVolGroup_zero] using hadd.symm
        have h4 := (freeSchrodingerVolGroup (-s)).inner_map_map
          (freeSchrodingerVolGroup s (δ s))
          (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (δ s)))
        rw [hinv] at h4; exact h4
      rw [hiso]; set w := freeSchrodingerVolGroup s (δ s)
      have hsymm : ⟪w, torusPotentialCLM V W (u s) w⟫_ℂ =
          conj ⟪w, torusPotentialCLM V W (u s) w⟫_ℂ := by
        rw [inner_conj_symm]; exact (inner_torusPotentialCLM_left V W (u s) w w).symm
      have him : (⟪w, torusPotentialCLM V W (u s) w⟫_ℂ).im = 0 :=
        Complex.conj_eq_iff_im.mp hsymm.symm
      simp [Complex.mul_re, him]
    dsimp [g]; rw [inner_sub_right, Complex.sub_re, hskew, zero_sub]
    calc -(⟪δ s, freeSchrodingerVolGroup (-s) (r s)⟫_ℂ).re
      _ ≤ ‖⟪δ s, freeSchrodingerVolGroup (-s) (r s)⟫_ℂ‖ :=
          neg_le.mpr ((abs_le.mp (Complex.abs_re_le_norm _)).1)
      _ ≤ ‖δ s‖ * ‖freeSchrodingerVolGroup (-s) (r s)‖ := norm_inner_le_norm _ _
      _ = ‖δ s‖ * ‖r s‖ := by rw [LinearIsometryEquiv.norm_map]
  have hnorm_sq_le : ∀ τ ∈ Icc 0 T, ‖δ τ‖ ^ 2 ≤ 2 * ∫ s in 0..τ, ‖δ s‖ * ‖r s‖ := by
    intro τ hτ; rw [hnorm_sq_eq τ hτ]; gcongr
    have hδr_int : IntervalIntegrable (fun s ↦ ‖δ s‖ * ‖r s‖) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1]
      have hr_τ := (hr.mono_set (Icc_subset_Icc_right hτ.2)).norm
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hδ_cont.mono (Icc_subset_Icc_right hτ.2)).norm
      have hae : AEStronglyMeasurable (fun s ↦ ‖δ s‖ * ‖r s‖) (volume.restrict (Icc 0 τ)) :=
        (((hδ_cont.mono (Icc_subset_Icc_right hτ.2)).norm.aestronglyMeasurable
          measurableSet_Icc).mul hr_τ.aestronglyMeasurable)
      refine (hr_τ.const_mul (max M 0)).mono' hae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hMs : ‖δ s‖ ≤ max M 0 := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hM s hs).trans (le_max_left M 0)
      exact mul_le_mul_of_nonneg_right hMs (norm_nonneg _)
    have hre_int : IntervalIntegrable (fun s ↦ (⟪δ s, g s⟫_ℂ).re) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1]
      have hg_τ := hg_int.mono_set (Icc_subset_Icc_right hτ.2)
      have hae_δ : AEStronglyMeasurable δ (volume.restrict (Icc 0 τ)) :=
        (hδ_cont.mono (Icc_subset_Icc_right hτ.2)).aestronglyMeasurable measurableSet_Icc
      have hae : AEStronglyMeasurable (fun s ↦ (⟪δ s, g s⟫_ℂ).re) (volume.restrict (Icc 0 τ)) :=
        (Complex.continuous_re.comp continuous_inner).comp_aestronglyMeasurable
          (hae_δ.prodMk hg_τ.aestronglyMeasurable)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hδ_cont.mono (Icc_subset_Icc_right hτ.2)).norm
      refine (hg_τ.norm.const_mul (max M 0)).mono' hae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      have hMs : ‖δ s‖ ≤ max M 0 := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hM s hs).trans (le_max_left M 0)
      exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hMs (norm_nonneg _)))
    exact intervalIntegral.integral_mono_on hτ.1 hre_int hδr_int (fun s _ ↦ hre_le s)
  have hδr_intT : IntegrableOn (fun s ↦ ‖δ s‖ * ‖r s‖) (Icc 0 T) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hδ_cont.norm
    have hae : AEStronglyMeasurable (fun s ↦ ‖δ s‖ * ‖r s‖) (volume.restrict (Icc 0 T)) :=
      ((hδ_cont.norm.aestronglyMeasurable measurableSet_Icc).mul
        hr.norm.aestronglyMeasurable)
    refine (hr.norm.const_mul (max M 0)).mono' hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hMs : ‖δ s‖ ≤ max M 0 := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hM s hs).trans (le_max_left M 0)
    exact mul_le_mul_of_nonneg_right hMs (norm_nonneg _)
  have hδ_le_int : ‖δ t‖ ≤ ∫ s in 0..t, ‖r s‖ :=
    bihari_sqrt_bound (fun s ↦ norm_nonneg (δ s)) (fun s ↦ norm_nonneg (r s))
      hr.norm hδr_intT hnorm_sq_le ht
  have hnorm_prop : ‖torusSchrodingerPropagator V W T u hu ψ₀ t - ψ t‖ = ‖δ t‖ := by
    rw [torusSchrodingerPropagator_def]
    have hδ_map : freeSchrodingerVolGroup t (δ t) = freeSchrodingerVolGroup t (z_ex t) - ψ t := by
      dsimp [δ, z_ap]; rw [map_sub]; congr 1
      have hadd := congrArg (fun U ↦ U (ψ t)) (freeSchrodingerVolGroup_add (-t) t)
      simpa [freeSchrodingerVolGroup_zero] using hadd.symm
    rw [← hδ_map, LinearIsometryEquiv.norm_map]
  rwa [hnorm_prop]

/-! ### 2. Reachability predicates, transitivity, and 4-mode simplified system -/

/-- State $\psi_1 \in L^2(\mathbb{T})$ is **approximately reachable** from $\psi_0$ under the
controlled Schrödinger system $(V, W)$ if for every $\varepsilon > 0$ there exist $T \ge 0$ and
integrable controls $u \in L^1([0, T], \mathbb{R}^m)$ driving $\psi_0$ within $\varepsilon$ of
$\psi_1$ at time $T$. -/
@[expose] def IsTorusApproxReachable
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) : Prop :=
  ∀ ε > 0, ∃ (T : ℝ) (_ : 0 ≤ T) (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T)),
    ‖torusSchrodingerPropagator V W T u hu ψ₀ T - ψ₁‖ < ε

/-- State $\psi_1 \in L^2(\mathbb{T})$ is **small-time approximately reachable** from $\psi_0$ under
$(V, W)$ if for every $\varepsilon > 0$ and every time budget $T_0 > 0$ there exist
$T \in [0, T_0]$ and $u \in L^1([0, T], \mathbb{R}^m)$ driving $\psi_0$ within $\varepsilon$ of
$\psi_1$ at time $T$. -/
@[expose] def IsTorusSmallTimeApproxReachable
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) : Prop :=
  ∀ ε > 0, ∀ T₀ > 0, ∃ (T : ℝ) (_ : 0 ≤ T) (_ : T ≤ T₀) (u : ℝ → Fin m → ℝ)
    (hu : IntegrableOn u (Icc 0 T)),
    ‖torusSchrodingerPropagator V W T u hu ψ₀ T - ψ₁‖ < ε

theorem isTorusApproxReachable_def
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    IsTorusApproxReachable V W ψ₀ ψ₁ ↔
      ∀ ε > 0, ∃ (T : ℝ) (_ : 0 ≤ T) (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T)),
        ‖torusSchrodingerPropagator V W T u hu ψ₀ T - ψ₁‖ < ε := Iff.rfl

theorem isTorusSmallTimeApproxReachable_def
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    IsTorusSmallTimeApproxReachable V W ψ₀ ψ₁ ↔
      ∀ ε > 0, ∀ T₀ > 0, ∃ (T : ℝ) (_ : 0 ≤ T) (_ : T ≤ T₀) (u : ℝ → Fin m → ℝ)
        (hu : IntegrableOn u (Icc 0 T)),
        ‖torusSchrodingerPropagator V W T u hu ψ₀ T - ψ₁‖ < ε := Iff.rfl

theorem IsTorusSmallTimeApproxReachable.isTorusApproxReachable
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi)))}
    {m : ℕ} {W : Fin m → C(AddCircle (2 * Real.pi), ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (h : IsTorusSmallTimeApproxReachable V W ψ₀ ψ₁) :
    IsTorusApproxReachable V W ψ₀ ψ₁ := fun ε hε ↦ by
  obtain ⟨T, hT, -, u, hu, hdist⟩ := h ε hε 1 zero_lt_one
  exact ⟨T, hT, u, hu, hdist⟩

/-- **Concatenation transitivity of small-time approximate reachability**: using unitarity of
`torusSchrodingerPropagator` and `torusSchrodingerPropagator_concat`. -/
theorem IsTorusSmallTimeApproxReachable.trans
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi)))}
    {m : ℕ} {W : Fin m → C(AddCircle (2 * Real.pi), ℝ)}
    {ψ₀ ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (h₁ : IsTorusSmallTimeApproxReachable V W ψ₀ ψ₁)
    (h₂ : IsTorusSmallTimeApproxReachable V W ψ₁ ψ₂) :
    IsTorusSmallTimeApproxReachable V W ψ₀ ψ₂ := by
  intro ε hε T₀ hT₀
  obtain ⟨T₁, hT₁0, hT₁le, u₁, hu₁, hdist₁⟩ := h₁ (ε / 2) (half_pos hε) (T₀ / 2) (half_pos hT₀)
  obtain ⟨T₂, hT₂0, hT₂le, u₂, hu₂, hdist₂⟩ := h₂ (ε / 2) (half_pos hε) (T₀ / 2) (half_pos hT₀)
  refine ⟨T₁ + T₂, add_nonneg hT₁0 hT₂0, by linarith,
    fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁),
    integrableOn_concatControl hT₁0 hT₂0 hu₁ hu₂, ?_⟩
  rw [torusSchrodingerPropagator_concat V W hT₁0 hT₂0 hu₁ hu₂ ψ₀]
  set ψ₁' := torusSchrodingerPropagator V W T₁ u₁ hu₁ ψ₀ T₁
  have huni :
      ‖torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁' T₂ -
          torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁ T₂‖ = ‖ψ₁' - ψ₁‖ := by
    have hsmul := torusSchrodingerPropagator_smul V W hT₂0 u₂ hu₂ (-1 : ℂ) ψ₁ ⟨hT₂0, le_rfl⟩
    simp only [neg_one_smul] at hsmul
    have hadd := torusSchrodingerPropagator_add V W hT₂0 u₂ hu₂ ψ₁' (-ψ₁) ⟨hT₂0, le_rfl⟩
    rw [hsmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hadd
    rw [← hadd, norm_torusSchrodingerPropagator V W hT₂0 u₂ hu₂ (ψ₁' - ψ₁) ⟨hT₂0, le_rfl⟩]
  calc ‖torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁' T₂ - ψ₂‖
    _ ≤ ‖torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁' T₂ -
          torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁ T₂‖ +
        ‖torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁ T₂ - ψ₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖ψ₁' - ψ₁‖ + ‖torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁ T₂ - ψ₂‖ := by rw [huni]
    _ < ε / 2 + ε / 2 := add_lt_add hdist₁ hdist₂
    _ = ε := add_halves ε

/-- The real cosine Fourier mode $\cos(k x)$ as a continuous function on
$\mathbb{T} = \mathrm{AddCircle}(2\pi)$. -/
@[expose] def fourierCosMode (k : ℤ) : C(AddCircle (2 * Real.pi), ℝ) where
  toFun x := (fourier k x : ℂ).re
  continuous_toFun := Complex.continuous_re.comp (fourier k).continuous

/-- The real sine Fourier mode $\sin(k x)$ as a continuous function on
$\mathbb{T} = \mathrm{AddCircle}(2\pi)$. -/
@[expose] def fourierSinMode (k : ℤ) : C(AddCircle (2 * Real.pi), ℝ) where
  toFun x := (fourier k x : ℂ).im
  continuous_toFun := Complex.continuous_im.comp (fourier k).continuous

private lemma fourier_coe_two_pi (k : ℤ) (x : ℝ) :
    (fourier k (x : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp ((((k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- The four trigonometric control potentials of the 4-mode Schrödinger system
Eq. (1.3) on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$:
$W_{\mathrm{simp}}(x) = (\cos x, \sin x, \cos 2x, \cos 4x)$. -/
@[expose] def simplifiedPotentials : Fin 4 → C(AddCircle (2 * Real.pi), ℝ)
  | 0 => fourierCosMode 1
  | 1 => fourierSinMode 1
  | 2 => fourierCosMode 2
  | 3 => fourierCosMode 4

theorem continuous_simplifiedPotentials (j : Fin 4) : Continuous (simplifiedPotentials j) :=
  (simplifiedPotentials j).continuous

@[simp]
theorem simplifiedPotentials_zero_coe (x : ℝ) :
    simplifiedPotentials 0 (x : AddCircle (2 * Real.pi)) = Real.cos x := by
  change (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ).re = Real.cos x
  rw [fourier_coe_two_pi, Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_re]

@[simp]
theorem simplifiedPotentials_one_coe (x : ℝ) :
    simplifiedPotentials 1 (x : AddCircle (2 * Real.pi)) = Real.sin x := by
  change (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ).im = Real.sin x
  rw [fourier_coe_two_pi, Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_im]

@[simp]
theorem simplifiedPotentials_two_coe (x : ℝ) :
    simplifiedPotentials 2 (x : AddCircle (2 * Real.pi)) = Real.cos (2 * x) := by
  change (fourier 2 (x : AddCircle (2 * Real.pi)) : ℂ).re = Real.cos (2 * x)
  rw [fourier_coe_two_pi]
  have h : ((((2 : ℤ) : ℝ) * x : ℝ) : ℂ) = ((2 * x : ℝ) : ℂ) := by norm_num
  rw [h, Complex.exp_ofReal_mul_I_re]

@[simp]
theorem simplifiedPotentials_three_coe (x : ℝ) :
    simplifiedPotentials 3 (x : AddCircle (2 * Real.pi)) = Real.cos (4 * x) := by
  change (fourier 4 (x : AddCircle (2 * Real.pi)) : ℂ).re = Real.cos (4 * x)
  rw [fourier_coe_two_pi]
  have h : ((((4 : ℤ) : ℝ) * x : ℝ) : ℂ) = ((4 * x : ℝ) : ℂ) := by norm_num
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- The 1D two-mode rotor system `rotorPotentials 1` embeds directly into the first two controls
of `simplifiedPotentials`: $W_1 = \sin x = W_{\mathrm{simp}, 1}$ and
$W_2 = \cos x = W_{\mathrm{simp}, 0}$. -/
theorem rotorPotentials_one_eq_simplifiedPotentials (x : ℝ) :
    rotorPotentials 1 0 (fun _ ↦ (x : AddCircle (2 * Real.pi))) =
        simplifiedPotentials 1 (x : AddCircle (2 * Real.pi)) ∧
      rotorPotentials 1 1 (fun _ ↦ (x : AddCircle (2 * Real.pi))) =
        simplifiedPotentials 0 (x : AddCircle (2 * Real.pi)) := by
  constructor
  · simpa using rotorPotentials_even_coe (d := 1) 0 (fun _ ↦ x)
  · simpa using rotorPotentials_odd_coe (d := 1) 0 (fun _ ↦ x)

end Papers.arxiv_2503_14450
