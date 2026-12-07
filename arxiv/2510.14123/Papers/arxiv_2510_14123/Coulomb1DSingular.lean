module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2510_14123.Coulomb1DBounded
public import Papers.arxiv_2510_14123.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Monotone.Defs
import Papers.arxiv_2510_14123.LagrangianBridge1D
import Papers.arxiv_2510_14123.PrimitiveEstimates
import Papers.arxiv_2510_14123.WassersteinBridge

/-!
# One-Dimensional Coulomb--Quadratic Dynamics: Weakly Singular Weights and Theorem 1.2

Weakly singular displacement estimate (Lemma 5.2), algebraic decay for singular 1D
Coulomb--quadratic Lagrangian solutions (Proposition 5.1(ii)), and Eulerian convergence to the
traveling flock profile `ρ_∞(t, x) = (1/2) 1_{[η_c(t) - 1, η_c(t) + 1]}` (Theorem 1.2(i)-(ii))
from Sections 1.1.2 and 5.2--5.3 of José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse,
*Exponential and algebraic decay in Euler--alignment system with nonlocal interaction forces*
(`arXiv:2510.14123v2`).

## Main declarations

- `lem_wsc`: Lemma 5.2, controlling the `L²(μ₀)` mismatch
  `∫ |Ψ(η(x) - η(z)) - Ψ(η_r(x) - η_r(z))|² dμ₀(z)` in terms of `‖η̃(x) - η̃(·)‖²_{L²(μ₀)}` and
  an error `(Ψ(δ))² δ` for any `δ > 0`.
- `prop_5_1_ii`: Proposition 5.1(ii) (`LT_hydro_final_v2.tex:1895-1916`), algebraic decay
  `O((1 + t)^{-(3 / (2 α) - 1)})` for `X(t) + Y(t)` and
  `O((1 + t)^{-(1 - α)(3 / (2 α) - 1)})` for `Z(t)` under `φ(r) ≤ B r^{-α}` on `(0, D̄]`.
- `thm_1_2_i`: Theorem 1.2(i) (`LT_hydro_final_v2.tex:420-435`), exponential Eulerian convergence in
  `W_∞(ρ(t), ρ_∞(t)) + ‖u(t, ·) - u_∞‖_{L^∞(ρ(t))}` for bounded weights satisfying `ψ_m ≤ φ`
  on `(0, R]` with `(∀ r > 0, 0 < φ r) ∨ D̄ ≤ R`.
- `thm_1_2_ii`: Theorem 1.2(ii) (`LT_hydro_final_v2.tex:420-446`), algebraic Eulerian convergence in
  `W_2(ρ(t), ρ_∞(t))` and `‖u(t, ·) - u_∞‖_{L^2(ρ(t))}` for weakly singular weights satisfying
  `ψ_m ≤ φ(r) ≤ B r^{-α}` on `(0, R]` with `(∀ r > 0, 0 < φ r) ∨ D̄ ≤ R`.
- `rmk_5_2_counterexample`: counterexample to Remark 5.2, showing that a
  local lower bound on `[0, R]` does not extend to `(0, coulombDiamBound φ ρ₀ η v]` for
  compactly supported nonnegative weights such as `φ = 1_{[0, 1]}`.

## Source correspondence

- `arXiv:2510.14123v2`, Lemma 5.2: `lem_wsc`.
- `arXiv:2510.14123v2`, Proposition 5.1(ii): `prop_5_1_ii`.
- `arXiv:2510.14123v2`, Theorem 1.2, Remark 5.2, and
  Section 5.3: `thm_1_2_i`, `thm_1_2_ii`, `rmk_5_2_counterexample`.

## Formalization notes

In `arXiv:2510.14123v2`, Theorem 1.2 (`LT_hydro_final_v2.tex:420-446`) states
only a local lower bound `φ(|x|) ≥ ψ_m > 0` on `|x| ≤ R` for some `R > 0`, whereas Section 1
defines `φ` on `[0, ∞)` as merely nonnegative and nonincreasing. Consequently, Remark 5.2's
(`LT_hydro_final_v2.tex:1936-1938`) extension of that local bound to `|x| ≤ D̄` fails for
compactly supported nonnegative weights when `R < D̄` (`rmk_5_2_counterexample`). Accordingly,
`thm_1_2_i` and `thm_1_2_ii` take Theorem 1.2's local lower bound on `(0, R]` together with the
disjunction `(∀ r > 0, 0 < φ r) ∨ coulombDiamBoundEulerian φ (ρ 0) (u 0) ≤ R`, accommodating
both globally positive weights (Remark 5.2) and compactly supported weights with `R ≥ D̄`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2510_14123

/-! ### Internal measure-theoretic and analytic helpers -/

private lemma ae_mem_support_wsc {μ : Measure ℝ} : ∀ᵐ x ∂μ, x ∈ μ.support :=
  Measure.support_mem_ae

private lemma integrable_of_continuous_compactSupport_wsc {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {f : ℝ → ℝ} (hS : IsCompact μ₀.support) (hf : Continuous f) : Integrable f μ₀ := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const (max M 0)) hf.aestronglyMeasurable
    (ae_mem_support_wsc.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))

private lemma memLp_two_of_continuous_compactSupport_wsc {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {f : ℝ → ℝ} (hS : IsCompact μ₀.support) (hf : Continuous f) : MemLp f 2 μ₀ := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable (max M 0)
    (ae_mem_support_wsc.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))

private lemma sq_integral_le_integral_sq_wsc {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {f : ℝ → ℝ} (hf : MemLp f 2 μ₀) : (∫ x, f x ∂μ₀) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ₀ := by
  have hid := integral_norm_sq_eq_half_double_integral_add_norm_integral_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at hid
  have hnn : 0 ≤ ∫ x, ∫ y, (f x - f y) ^ 2 ∂μ₀ ∂μ₀ :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma continuous_integral_of_continuous_compactSupport_wsc {X : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X] {μ₀ : Measure ℝ}
    [IsFiniteMeasure μ₀] (hS : IsCompact μ₀.support) {F : X → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun x ↦ ∫ y, F x y ∂μ₀ := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x₀
  obtain ⟨M, hM⟩ := (hK_comp.prod hS).exists_bound_of_continuousOn hF.continuousOn
  have hc : ContinuousOn (fun x ↦ ∫ y, F x y ∂μ₀) K :=
    continuousOn_of_dominated (bound := fun _ ↦ max M 0)
      (fun x _ ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x hx ↦ ae_mem_support_wsc.mono fun y hy ↦ (hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _))
      (integrable_const _)
      (.of_forall fun y ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
  exact hc.continuousAt hK_mem

private lemma prod_integrable_of_continuous_compactSupport_wsc {μ₀ : Measure ℝ}
    [IsFiniteMeasure μ₀] {K : ℝ → ℝ → ℝ} (hS : IsCompact μ₀.support)
    (hK : Continuous (Function.uncurry K)) :
    Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
  obtain ⟨M, hM⟩ := (hS.prod hS).exists_bound_of_continuousOn hK.continuousOn
  refine Integrable.mono' (integrable_const (max M 0)) hK.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_support_wsc (μ := μ₀)),
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_support_wsc (μ := μ₀))] with p hx hy
  exact (hM p ⟨hx, hy⟩).trans (le_max_left _ _)

private lemma double_integral_add_wsc {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀] {f g : ℝ → ℝ → ℝ}
    (hS : IsCompact μ₀.support) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) :
    ∫ x, ∫ y, (f x y + g x y) ∂μ₀ ∂μ₀ =
      (∫ x, ∫ y, f x y ∂μ₀ ∂μ₀) + (∫ x, ∫ y, g x y ∂μ₀ ∂μ₀) := by
  have hfi := prod_integrable_of_continuous_compactSupport_wsc hS hf
  have hgi := prod_integrable_of_continuous_compactSupport_wsc hS hg
  have hadd : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 + g p.1 p.2) (μ₀.prod μ₀) := hfi.add hgi
  have h1 := integral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2 + g p.1 p.2) hadd
  have h2 := integral_add hfi hgi
  rw [integral_prod _ hfi, integral_prod _ hgi] at h2
  dsimp only [Function.uncurry] at h1 h2
  linarith

private lemma continuous_uncurry_tildeEta_wsc {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) :
    Continuous (Function.uncurry (tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η)) := by
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have heq : Function.uncurry (tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η) =
      fun p : ℝ × ℝ ↦ η p.1 p.2 - (centerOfMass (densityMeasure ρ₀) +
        p.1 * asympVelocity (densityMeasure ρ₀) (v 0) + etaRef (densityMeasure ρ₀) p.2) := by
    ext p; simp only [Function.uncurry, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]
  rw [heq]
  exact h.eta_cont.sub
    ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (etaRef_continuous.comp continuous_snd))

private lemma continuous_uncurry_tildeOmega_wsc {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ) :
    Continuous (Function.uncurry (tildeOmegaCoulomb φ (densityMeasure ρ₀) η v)) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p y ↦
    psiPrimitive φ (η p.1 p.2 - η p.1 y) - psiPrimitive φ (etaRef μ₀ p.2 - etaRef μ₀ y)
  have hF_c : Continuous (Function.uncurry F) :=
    (hΨ_c.comp ((h.eta_cont.comp continuous_fst).sub
      (h.eta_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).sub
      (hΨ_c.comp ((etaRef_continuous.comp (continuous_snd.comp continuous_fst)).sub
        (etaRef_continuous.comp continuous_snd)))
  have heq : Function.uncurry (tildeOmegaCoulomb φ μ₀ η v) =
      fun p : ℝ × ℝ ↦ v p.1 p.2 + ∫ y, F p y ∂μ₀ := by
    ext p; simp only [Function.uncurry, tildeOmegaCoulomb_apply, F]
  rw [heq]
  exact h.v_cont.add (continuous_integral_of_continuous_compactSupport_wsc hS_comp hF_c)

private lemma mul_nonneg_of_strictMono_monotone {η ηr : ℝ → ℝ} (hη : StrictMono η)
    (hηr : Monotone ηr) (x z : ℝ) : 0 ≤ (η x - η z) * (ηr x - ηr z) := by
  rcases le_total z x with hzx | hxz
  · exact mul_nonneg (sub_nonneg.2 (hη.monotone hzx)) (sub_nonneg.2 (hηr hzx))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (hη.monotone hxz)) (sub_nonpos.2 (hηr hxz))

/-! ### Lemma 5.2: Weakly singular displacement bound -/

/-- Lemma 5.2: for any `δ > 0` and any `x ∈ ℝ`, the squared `L²(μ₀)` primitive
displacement error is controlled by `(Ψ(δ) / δ)² ‖η̃(x) - η̃(·)‖²_{L²(μ₀)} + Ψ(δ)² δ`. -/
theorem lem_wsc {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] {η : ℝ → ℝ} (hηc : Continuous η)
    (hηm : StrictMono η) (hS : IsCompact μ₀.support) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ z, (psiPrimitive φ (η x - η z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ ≤
      (psiPrimitive φ δ / δ) ^ 2 *
        ∫ z, ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ +
      (psiPrimitive φ δ) ^ 2 * δ := by
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  let f : ℝ → ℝ := fun z ↦
    (psiPrimitive φ (η x - η z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) ^ 2
  let G : Set ℝ := {z : ℝ | δ ≤ |η x - η z| ∨ δ ≤ |etaRef μ₀ x - etaRef μ₀ z|}
  have hG_m : MeasurableSet G :=
    ((isClosed_Ici.preimage (continuous_const.sub hηc).abs).union
      (isClosed_Ici.preimage (continuous_const.sub etaRef_continuous).abs)).measurableSet
  have hf_int : Integrable f μ₀ := integrable_of_continuous_compactSupport_wsc hS
    (((hΨ_c.comp (continuous_const.sub hηc)).sub
      (hΨ_c.comp (continuous_const.sub etaRef_continuous))).pow 2)
  have hdiff_int : Integrable (fun z ↦ ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2) μ₀ :=
    integrable_of_continuous_compactSupport_wsc hS
      (((continuous_const.sub hηc).sub (continuous_const.sub etaRef_continuous)).pow 2)
  have hsign : ∀ z, 0 ≤ (η x - η z) * (etaRef μ₀ x - etaRef μ₀ z) := fun z ↦
    mul_nonneg_of_strictMono_monotone hηm etaRef_mono x z
  have hG_le : ∫ z in G, f z ∂μ₀ ≤
      (psiPrimitive φ δ / δ) ^ 2 *
        ∫ z, ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ := by
    have hmono1 : ∫ z in G, f z ∂μ₀ ≤
        ∫ z in G, (psiPrimitive φ δ / δ) ^ 2 *
          ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ := by
      refine setIntegral_mono_on hf_int.integrableOn (hdiff_int.integrableOn.const_mul _) hG_m
        fun z hz ↦ ?_
      have havg := lem_psi_avg_of_nonneg_mul (psiPrimitive_neg φ)
        ((psiPrimitive_mono hφ).monotoneOn _) (psiPrimitive_concaveOn hφ) (hsign z) hδ hz
      simpa [f, mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) havg 2
    have hmono2 : ∫ z in G, (psiPrimitive φ δ / δ) ^ 2 *
          ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ ≤
        ∫ z, (psiPrimitive φ δ / δ) ^ 2 *
          ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ := by
      rw [← integral_indicator hG_m]
      exact integral_mono ((hdiff_int.const_mul _).indicator hG_m) (hdiff_int.const_mul _) fun z ↦
        by by_cases hz : z ∈ G
           · simp [hz]
           · simp only [Set.indicator_of_notMem hz]; positivity
    calc ∫ z in G, f z ∂μ₀
        ≤ ∫ z in G, (psiPrimitive φ δ / δ) ^ 2 *
            ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ := hmono1
      _ ≤ ∫ z, (psiPrimitive φ δ / δ) ^ 2 *
            ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ := hmono2
      _ = (psiPrimitive φ δ / δ) ^ 2 *
            ∫ z, ((η x - η z) - (etaRef μ₀ x - etaRef μ₀ z)) ^ 2 ∂μ₀ := integral_const_mul _ _
  have hGc_le : ∫ z in Gᶜ, f z ∂μ₀ ≤ (psiPrimitive φ δ) ^ 2 * δ := by
    have hmono_fn : ∫ z in Gᶜ, f z ∂μ₀ ≤ ∫ _ in Gᶜ, (psiPrimitive φ δ) ^ 2 ∂μ₀ := by
      refine setIntegral_mono_on hf_int.integrableOn (integrable_const _) hG_m.compl
        fun z hz ↦ ?_
      have hnot : ¬ (δ ≤ |η x - η z| ∨ δ ≤ |etaRef μ₀ x - etaRef μ₀ z|) := hz
      push Not at hnot
      have ha_le : |psiPrimitive φ (η x - η z)| ≤ psiPrimitive φ δ := by
        rw [abs_psiPrimitive hφ]; exact psiPrimitive_mono hφ hnot.1.le
      have hb_le : |psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)| ≤ psiPrimitive φ δ := by
        rw [abs_psiPrimitive hφ]; exact psiPrimitive_mono hφ hnot.2.le
      have hs_nn : 0 ≤ psiPrimitive φ (η x - η z) *
          psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) := by
        rcases mul_nonneg_iff.1 (hsign z) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_nonneg (psiPrimitive_nonneg hφ h1) (psiPrimitive_nonneg hφ h2)
        · have h1' : psiPrimitive φ (η x - η z) ≤ 0 := by
            have := psiPrimitive_mono hφ h1; rwa [psiPrimitive_zero] at this
          have h2' : psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) ≤ 0 := by
            have := psiPrimitive_mono hφ h2; rwa [psiPrimitive_zero] at this
          exact mul_nonneg_of_nonpos_of_nonpos h1' h2'
      have hdiff_le : |psiPrimitive φ (η x - η z) -
          psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)| ≤ psiPrimitive φ δ := by
        rcases mul_nonneg_iff.1 hs_nn with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]
          exact ⟨by linarith [(abs_le.1 hb_le).2], by linarith [(abs_le.1 ha_le).2]⟩
        · rw [abs_le]
          exact ⟨by linarith [(abs_le.1 ha_le).1], by linarith [(abs_le.1 hb_le).1]⟩
      simpa [f, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    have hmeas_Gc : μ₀.real Gᶜ ≤ δ := by
      have hsub : Gᶜ ⊆ etaRef μ₀ ⁻¹' Set.Ioo (etaRef μ₀ x - δ) (etaRef μ₀ x + δ) := fun z hz ↦ by
        have hnot : ¬ (δ ≤ |η x - η z| ∨ δ ≤ |etaRef μ₀ x - etaRef μ₀ z|) := hz
        push Not at hnot; have hlt := abs_lt.1 hnot.2; exact ⟨by linarith, by linarith⟩
      have hle_enn : μ₀ Gᶜ ≤ ENNReal.ofReal δ := calc
        μ₀ Gᶜ ≤ μ₀ (etaRef μ₀ ⁻¹' Set.Ioo (etaRef μ₀ x - δ) (etaRef μ₀ x + δ)) := measure_mono hsub
        _ = (μ₀.map (etaRef μ₀)) (Set.Ioo (etaRef μ₀ x - δ) (etaRef μ₀ x + δ)) :=
            (Measure.map_apply etaRef_continuous.measurable measurableSet_Ioo).symm
        _ = measureAsympCoulomb 0 (Set.Ioo (etaRef μ₀ x - δ) (etaRef μ₀ x + δ)) := by
            rw [map_etaRef_eq_measureAsympCoulomb]
        _ = (1 / 2 : ℝ≥0∞) * (volume.restrict (Set.Icc (0 - 1 : ℝ) (0 + 1)))
              (Set.Ioo (etaRef μ₀ x - δ) (etaRef μ₀ x + δ)) := by
            rw [measureAsympCoulomb_eq, smul_apply, smul_eq_mul]
        _ ≤ (1 / 2 : ℝ≥0∞) * volume (Set.Ioo (etaRef μ₀ x - δ) (etaRef μ₀ x + δ)) :=
            mul_le_mul_of_nonneg_left (Measure.restrict_le_self _) zero_le
        _ = ENNReal.ofReal δ := by
            rw [Real.volume_Ioo, show (etaRef μ₀ x + δ) - (etaRef μ₀ x - δ) = 2 * δ by ring,
              show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
        (ENNReal.toReal_ofReal hδ.le)
    rw [setIntegral_const, smul_eq_mul] at hmono_fn
    exact hmono_fn.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmeas_Gc (sq_nonneg _))
  rw [← integral_add_compl hG_m hf_int]
  exact add_le_add hG_le hGc_le

/-! ### Proposition 5.1(ii): Algebraic decay for weakly singular communication weights -/

private lemma integral_omega_sub_sq_bound {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    let μ₀ := densityMeasure ρ₀
    let tEta := tildeEtaCoulomb μ₀ (v 0) η
    let tOmega := tildeOmegaCoulomb φ μ₀ η v
    ∫ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ∂μ₀ ≤
      3 * ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀ +
      6 * (psiPrimitive φ δ / δ) ^ 2 * ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀ +
      6 * (psiPrimitive φ δ) ^ 2 * δ := by
  dsimp only
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set tOmega := tildeOmegaCoulomb φ μ₀ η v
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hvt_c : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
  have hec : Continuous (tEta t) :=
    (continuous_uncurry_tildeEta_wsc h).comp (continuous_const.prodMk continuous_id)
  have hoc : Continuous (tOmega t) :=
    (continuous_uncurry_tildeOmega_wsc h hcomp hφ).comp (continuous_const.prodMk continuous_id)
  let I : ℝ → ℝ := fun x ↦
    ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) ∂μ₀
  let J : ℝ → ℝ := fun x ↦ ∫ z, (tEta t x - tEta t z) ^ 2 ∂μ₀
  set K_lin : ℝ := (psiPrimitive φ δ / δ) ^ 2
  set K_err : ℝ := (psiPrimitive φ δ) ^ 2 * δ
  have hI_sq : ∀ x, (I x) ^ 2 ≤ K_lin * J x + K_err := fun x ↦ by
    have hf_c : Continuous fun z ↦
        psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) :=
      (hΨ_c.comp (continuous_const.sub hηt_c)).sub
        (hΨ_c.comp (continuous_const.sub etaRef_continuous))
    have hsq := sq_integral_le_integral_sq_wsc
      (memLp_two_of_continuous_compactSupport_wsc hS_comp hf_c)
    have hwsc := lem_wsc hφ hηt_c (h.strictMono_eta ht) hS_comp hδ x
    refine hsq.trans (hwsc.trans_eq ?_)
    have hdiff : ∀ z, (η t x - η t z) - (etaRef μ₀ x - etaRef μ₀ z) = tEta t x - tEta t z :=
      fun z ↦ by simp only [tEta, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]; ring
    simp_rw [hdiff]; rfl
  have hJ_int : Integrable J μ₀ := integrable_of_continuous_compactSupport_wsc hS_comp
    (continuous_integral_of_continuous_compactSupport_wsc hS_comp
      (((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2))
  have hinner : ∀ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ≤
      3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀ +
      3 * K_lin * J x + (3 * K_lin * ∫ u, J u ∂μ₀ + 6 * K_err) := fun x ↦ by
    have hiY : Integrable (fun y ↦ (tOmega t x - tOmega t y) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport_wsc hS_comp ((continuous_const.sub hoc).pow 2)
    have hiZ : Integrable (fun y ↦ (v t x - v t y) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport_wsc hS_comp ((continuous_const.sub hvt_c).pow 2)
    have ha1 := hiZ.const_mul 3
    have ha2 : Integrable (fun _ : ℝ ↦ 3 * K_lin * J x + 6 * K_err) μ₀ := integrable_const _
    have ha3 := hJ_int.const_mul (3 * K_lin)
    have ha_sum : Integrable (fun y ↦ 3 * (v t x - v t y) ^ 2 + (3 * K_lin * J x + 6 * K_err) +
        3 * K_lin * J y) μ₀ := (ha1.add ha2).add ha3
    have h1 : ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ≤
        ∫ y, (3 * (v t x - v t y) ^ 2 + (3 * K_lin * J x + 6 * K_err) +
          3 * K_lin * J y) ∂μ₀ :=
      integral_mono hiY ha_sum fun y ↦ by
        have hω_sub : tOmega t x - tOmega t y = (v t x - v t y) + I x - I y := by
          simp only [tOmega, tildeOmegaCoulomb_apply, I]; ring
        rw [hω_sub]
        nlinarith [hI_sq x, hI_sq y, sq_nonneg ((v t x - v t y) - I x),
          sq_nonneg ((v t x - v t y) + I y), sq_nonneg (I x + I y)]
    have h2 : ∫ y, (3 * (v t x - v t y) ^ 2 + (3 * K_lin * J x + 6 * K_err) +
        3 * K_lin * J y) ∂μ₀ =
        3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀ +
        3 * K_lin * J x + (3 * K_lin * ∫ u, J u ∂μ₀ + 6 * K_err) := by
      rw [integral_add (f := fun y ↦ 3 * (v t x - v t y) ^ 2 + (3 * K_lin * J x + 6 * K_err))
          (g := fun y ↦ 3 * K_lin * J y) (ha1.add ha2) ha3,
        integral_add (f := fun y ↦ 3 * (v t x - v t y) ^ 2)
          (g := fun _ ↦ 3 * K_lin * J x + 6 * K_err) ha1 ha2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    exact h1.trans_eq h2
  have hiY_out : Integrable (fun x ↦ ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀) μ₀ :=
    integrable_of_continuous_compactSupport_wsc hS_comp
      (continuous_integral_of_continuous_compactSupport_wsc hS_comp
        (((hoc.comp continuous_fst).sub (hoc.comp continuous_snd)).pow 2))
  have hiZ_out : Integrable (fun x ↦ ∫ y, (v t x - v t y) ^ 2 ∂μ₀) μ₀ :=
    integrable_of_continuous_compactSupport_wsc hS_comp
      (continuous_integral_of_continuous_compactSupport_wsc hS_comp
        (((hvt_c.comp continuous_fst).sub (hvt_c.comp continuous_snd)).pow 2))
  have hb1 := hiZ_out.const_mul 3
  have hb2 := hJ_int.const_mul (3 * K_lin)
  have hb3 : Integrable (fun _ : ℝ ↦ 3 * K_lin * ∫ u, J u ∂μ₀ + 6 * K_err) μ₀ :=
    integrable_const _
  have hb_sum : Integrable (fun x ↦ 3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀ +
      3 * K_lin * J x + (3 * K_lin * ∫ u, J u ∂μ₀ + 6 * K_err)) μ₀ := (hb1.add hb2).add hb3
  have hout := integral_mono hiY_out hb_sum hinner
  have hout_eq : ∫ x, (3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀ +
      3 * K_lin * J x + (3 * K_lin * ∫ u, J u ∂μ₀ + 6 * K_err)) ∂μ₀ =
      3 * ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀ +
      6 * K_lin * ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀ +
      6 * (psiPrimitive φ δ) ^ 2 * δ := by
    rw [integral_add (f := fun x ↦ 3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀ + 3 * K_lin * J x)
        (g := fun _ ↦ 3 * K_lin * ∫ u, J u ∂μ₀ + 6 * K_err) (hb1.add hb2) hb3,
      integral_add (f := fun x ↦ 3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀)
        (g := fun x ↦ 3 * K_lin * J x) hb1 hb2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [J, K_err]; ring
  exact hout.trans_eq hout_eq

private lemma prop_5_1_ii_ode_bound {α κ ψ_m T c₀ : ℝ} {L : ℝ → ℝ}
    (hα0 : 0 < α) (hψ_m : 0 < ψ_m)
    (hT_pos : 0 < T) (hc₀_pos : 0 < c₀)
    (hκc₀ : κ * c₀ ^ (2 * α) = 3 / (2 * α))
    (hL0_nn : 0 ≤ L 0) (hL_cont : ContinuousOn L (Ici 0))
    (hL_deriv_ineq : ∀ t > 0, ∃ L' : ℝ, HasDerivAt L L' t ∧
      L' ≤ -κ * (c₀ / (T + t) ^ (1 / (2 * α))) ^ (2 * α) * L t +
        ψ_m * (c₀ / (T + t) ^ (1 / (2 * α))) ^ 3) :
    ∀ t ≥ 0,
      L t ≤ (L 0 * T ^ (3 / (2 * α) - 1) + ψ_m * c₀ ^ 3) * (T + t) ^ (-(3 / (2 * α) - 1)) := by
  have h2α : 0 < 2 * α := by positivity
  set p_exp : ℝ := 3 / (2 * α)
  set A_c : ℝ := ψ_m * c₀ ^ 3
  have hA_c_pos : 0 < A_c := by positivity
  let F : ℝ → ℝ := fun t ↦ L t * (T + t) ^ p_exp - A_c * (T + t)
  have hF_anti : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (hL_cont.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (add_pos_of_pos_of_nonneg hT_pos ht).ne')).sub
          (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    · intro t ht; rw [interior_Ici] at ht
      obtain ⟨L', hL', _⟩ := hL_deriv_ineq t ht
      have hTt : 0 < T + t := by linarith [show 0 < t from ht]
      have hlin : HasDerivAt (fun s ↦ T + s) 1 t := (hasDerivAt_id t).const_add T
      have hp1 : HasDerivAt (fun s ↦ (T + s) ^ p_exp) (p_exp * (T + t) ^ (p_exp - 1)) t := by
        simpa [one_mul] using hlin.rpow_const (Or.inl hTt.ne')
      exact ((hL'.fun_mul hp1).fun_sub (hlin.const_mul A_c)).differentiableAt
        |>.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      obtain ⟨L', hL', hL'_le⟩ := hL_deriv_ineq t ht
      have hTt : 0 < T + t := by linarith [show 0 < t from ht]
      have hlin : HasDerivAt (fun s ↦ T + s) 1 t := (hasDerivAt_id t).const_add T
      have hp1 : HasDerivAt (fun s ↦ (T + s) ^ p_exp) (p_exp * (T + t) ^ (p_exp - 1)) t := by
        simpa [one_mul] using hlin.rpow_const (Or.inl hTt.ne')
      rw [((hL'.fun_mul hp1).fun_sub (hlin.const_mul A_c)).deriv]
      have hδ1 : (c₀ / (T + t) ^ (1 / (2 * α))) ^ (2 * α) = c₀ ^ (2 * α) / (T + t) := by
        rw [Real.div_rpow hc₀_pos.le (Real.rpow_nonneg hTt.le _),
          ← Real.rpow_mul hTt.le, one_div_mul_cancel h2α.ne', Real.rpow_one]
      have hδ3 : (c₀ / (T + t) ^ (1 / (2 * α))) ^ 3 = c₀ ^ 3 * (T + t) ^ (-p_exp) := by
        rw [div_pow, ← Real.rpow_natCast ((T + t) ^ (1 / (2 * α))) 3, ← Real.rpow_mul hTt.le,
          div_eq_mul_inv, ← Real.rpow_neg hTt.le]
        congr 2; dsimp only [p_exp]; push_cast; ring
      have hineq : L' ≤ -(p_exp / (T + t)) * L t + A_c * (T + t) ^ (-p_exp) := by
        rw [hδ1, hδ3] at hL'_le
        calc L' ≤ -κ * (c₀ ^ (2 * α) / (T + t)) * L t + ψ_m * (c₀ ^ 3 * (T + t) ^ (-p_exp)) :=
              hL'_le
          _ = -(p_exp / (T + t)) * L t + A_c * (T + t) ^ (-p_exp) := by
              rw [← hκc₀]; dsimp only [A_c, p_exp]; ring
      have hpow_pos : 0 < (T + t) ^ p_exp := Real.rpow_pos_of_pos hTt _
      have hrpow_sub : (T + t) ^ (p_exp - 1) = (T + t) ^ p_exp / (T + t) := by
        rw [Real.rpow_sub hTt, Real.rpow_one]
      have hrpow_canc : (T + t) ^ (-p_exp) * (T + t) ^ p_exp = 1 := by
        rw [← Real.rpow_add hTt, neg_add_cancel, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_right hineq hpow_pos.le
      rw [hrpow_sub]
      have h1 : A_c * (T + t) ^ (-p_exp) * (T + t) ^ p_exp = A_c := by
        rw [mul_assoc, hrpow_canc, mul_one]
      have h2 : L t * (p_exp * ((T + t) ^ p_exp / (T + t))) =
          p_exp / (T + t) * L t * (T + t) ^ p_exp := by ring
      linarith
  intro t ht
  have hTt : 0 < T + t := by linarith
  have hFle := hF_anti Set.self_mem_Ici ht ht
  dsimp only [F] at hFle; rw [add_zero] at hFle
  have hL_mul : L t * (T + t) ^ p_exp ≤ L 0 * T ^ p_exp + A_c * (T + t) := by
    linarith [mul_pos hA_c_pos hT_pos]
  have hdiv := mul_le_mul_of_nonneg_right hL_mul (Real.rpow_nonneg hTt.le (-p_exp))
  have hcancel : L t * (T + t) ^ p_exp * (T + t) ^ (-p_exp) = L t := by
    rw [mul_assoc, ← Real.rpow_add hTt, add_neg_cancel, Real.rpow_zero, mul_one]
  have hterm2 : A_c * (T + t) * (T + t) ^ (-p_exp) = A_c * (T + t) ^ (-(p_exp - 1)) := by
    rw [mul_assoc, mul_comm (T + t), ← Real.rpow_add_one hTt.ne']
    congr 2; ring
  have hterm1 : L 0 * T ^ p_exp * (T + t) ^ (-p_exp) ≤
      L 0 * T ^ (p_exp - 1) * (T + t) ^ (-(p_exp - 1)) := by
    have hfac : T ^ p_exp * (T + t) ^ (-p_exp) =
        T ^ (p_exp - 1) * (T / (T + t)) * (T + t) ^ (-(p_exp - 1)) := by
      have hT1 : T ^ p_exp = T ^ (p_exp - 1) * T := by
        rw [← Real.rpow_add_one hT_pos.ne', sub_add_cancel]
      have hTt1 : (T + t) ^ (-p_exp) = (T + t)⁻¹ * (T + t) ^ (-(p_exp - 1)) := by
        rw [mul_comm, ← div_eq_mul_inv, ← Real.rpow_sub_one hTt.ne']
        congr 1; ring
      rw [hT1, hTt1, div_eq_mul_inv]; ring
    have hle1 : T / (T + t) ≤ 1 := (div_le_one hTt).2 (by linarith)
    have hmid : T ^ (p_exp - 1) * (T / (T + t)) * (T + t) ^ (-(p_exp - 1)) ≤
        T ^ (p_exp - 1) * 1 * (T + t) ^ (-(p_exp - 1)) := by
      gcongr
    rw [mul_assoc, hfac]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmid hL0_nn
  rw [hcancel, add_mul, hterm2] at hdiv; linarith

private lemma prop_5_1_ii_deriv_step {α B ψ_m δ γ Ψδ x y z D₁ D₂ dγ : ℝ}
    (hα1 : α < 1) (hB : 0 < B) (hψ_m : 0 < ψ_m) (hδ : 0 < δ)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hγ_def : γ = (1 - α) ^ 2 * δ ^ (2 * α) / (2 * B ^ 2))
    (hΨδ_nn : 0 ≤ Ψδ) (hΨδ_le : Ψδ ≤ (B / (1 - α)) * δ ^ (1 - α))
    (hx_nn : 0 ≤ x) (hz_nn : 0 ≤ z)
    (hD₁ : D₁ ≤ -ψ_m * x) (hD₂ : D₂ ≤ -ψ_m * z) (hdγ : dγ ≤ 0)
    (hy_bd : y ≤ 3 * z + 6 * (Ψδ / δ) ^ 2 * x + 6 * Ψδ ^ 2 * δ) :
    2 * D₁ + (dγ + 2 * γ * D₂) ≤
      -(ψ_m * (1 - α) ^ 2 / (6 * B ^ 2)) * δ ^ (2 * α) * ((1 + γ) * x + y + γ * z) +
        ψ_m * δ ^ 3 := by
  have h2γ_nn : 0 ≤ 2 * γ := by linarith
  have hΨ_ratio : (Ψδ / δ) ^ 2 ≤ (B ^ 2 / (1 - α) ^ 2) * δ ^ (-(2 * α)) := by
    have hdiv : Ψδ / δ ≤ (B / (1 - α)) * δ ^ (-α) := by
      rw [div_le_iff₀ hδ]
      calc Ψδ ≤ (B / (1 - α)) * δ ^ (1 - α) := hΨδ_le
        _ = (B / (1 - α)) * (δ ^ (-α) * δ ^ (1 : ℝ)) := by
            rw [← Real.rpow_add hδ]; congr 2; ring
        _ = (B / (1 - α)) * δ ^ (-α) * δ := by rw [Real.rpow_one]; ring
    have hsq := pow_le_pow_left₀ (div_nonneg hΨδ_nn hδ.le) hdiv 2
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, ← Real.rpow_natCast (δ ^ (-α)) 2, ← Real.rpow_mul hδ.le]
    congr 2; push_cast; ring
  have hcons : 2 * γ * (Ψδ / δ) ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hΨ_ratio h2γ_nn
    refine hmul.trans_eq ?_
    rw [hγ_def]
    have hpow0 : δ ^ (2 * α) * δ ^ (-(2 * α)) = 1 := by
      rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
    calc 2 * ((1 - α) ^ 2 * δ ^ (2 * α) / (2 * B ^ 2)) *
          ((B ^ 2 / (1 - α) ^ 2) * δ ^ (-(2 * α)))
        = ((1 - α) ^ 2 / B ^ 2 * (B ^ 2 / (1 - α) ^ 2)) *
            (δ ^ (2 * α) * δ ^ (-(2 * α))) := by ring
      _ = 1 := by rw [hpow0, mul_one]; field_simp [hB.ne', sub_ne_zero.2 hα1.ne']
  have herr_le : 2 * γ * Ψδ ^ 2 * δ ≤ δ ^ 3 := by
    have hid : 2 * γ * Ψδ ^ 2 * δ = (2 * γ * (Ψδ / δ) ^ 2) * δ ^ 3 := by
      field_simp [hδ.ne']
    rw [hid]; exact mul_le_of_le_one_left (pow_nonneg hδ.le 3) hcons
  have hneg_z : -z ≤ -(1 / 3 : ℝ) * y + 2 * (Ψδ / δ) ^ 2 * x + 2 * Ψδ ^ 2 * δ := by linarith
  have hgam_z := mul_le_mul_of_nonneg_left hneg_z (mul_nonneg hγ_pos.le hψ_m.le)
  have h4 : (γ / 3) * ((1 + γ) * x + y + γ * z) ≤
      (2 - 2 * γ * (Ψδ / δ) ^ 2) * x + (γ / 3) * y + γ * z := by
    have h1 : γ * (1 + γ) / 3 ≤ 1 := by nlinarith
    have h2 : γ ^ 2 / 3 ≤ γ := by nlinarith
    have h3 : (1 : ℝ) ≤ 2 - 2 * γ * (Ψδ / δ) ^ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hx_nn,
      mul_le_mul_of_nonneg_right h2 hz_nn, mul_le_mul_of_nonneg_right h3 hx_nn]
  have hψ_m_4 := mul_le_mul_of_nonneg_left h4 hψ_m.le
  have hκ_eq : ψ_m * (γ / 3) = (ψ_m * (1 - α) ^ 2 / (6 * B ^ 2)) * δ ^ (2 * α) := by
    rw [hγ_def]; ring
  have hd1 : 2 * D₁ ≤ 2 * (-ψ_m * x) := mul_le_mul_of_nonneg_left hD₁ zero_le_two
  have hd2 : 2 * γ * D₂ ≤ 2 * γ * (-ψ_m * z) := mul_le_mul_of_nonneg_left hD₂ h2γ_nn
  have herr_ψ : 2 * γ * ψ_m * (Ψδ ^ 2 * δ) ≤ ψ_m * δ ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left herr_le hψ_m.le; linarith
  have hsplit_z : 2 * (-ψ_m * x) + 2 * γ * (-ψ_m * z) =
      -2 * ψ_m * x - γ * ψ_m * z + γ * ψ_m * (-z) := by ring
  have hcomb1 : 2 * D₁ + (dγ + 2 * γ * D₂) ≤
      -2 * ψ_m * x - γ * ψ_m * z +
        γ * ψ_m * (-(1 / 3 : ℝ) * y + 2 * (Ψδ / δ) ^ 2 * x + 2 * Ψδ ^ 2 * δ) := by linarith
  have hcomb2 : -2 * ψ_m * x - γ * ψ_m * z +
        γ * ψ_m * (-(1 / 3 : ℝ) * y + 2 * (Ψδ / δ) ^ 2 * x + 2 * Ψδ ^ 2 * δ) =
      -(ψ_m * ((2 - 2 * γ * (Ψδ / δ) ^ 2) * x + (γ / 3) * y + γ * z)) +
        2 * γ * ψ_m * (Ψδ ^ 2 * δ) := by ring
  have hcomb3 : -(ψ_m * (γ / 3 * ((1 + γ) * x + y + γ * z))) =
      -(ψ_m * (1 - α) ^ 2 / (6 * B ^ 2)) * δ ^ (2 * α) * ((1 + γ) * x + y + γ * z) := by
    rw [← mul_assoc, hκ_eq]; ring
  linarith

private lemma prop_5_1_ii_XY_decay {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {ψ_m α B : ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m ≤ φ r)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hφ_ub : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), φ r ≤ B * r ^ (-α)) :
    let μ₀ := densityMeasure ρ₀
    let tEta := tildeEtaCoulomb μ₀ (v 0) η
    let tOmega := tildeOmegaCoulomb φ μ₀ η v
    ∃ C₁ > 0, ∀ t ≥ 0,
      ∫ x, ∫ y, ((tEta t x - tEta t y) ^ 2 + (tOmega t x - tOmega t y) ^ 2) ∂μ₀ ∂μ₀ ≤
        C₁ * (1 + t) ^ (-(3 / (2 * α) - 1)) := by
  dsimp only
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set tOmega := tildeOmegaCoulomb φ μ₀ η v
  set Dbar : ℝ := coulombDiamBound φ ρ₀ η v
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have htEta_c : Continuous (Function.uncurry tEta) := continuous_uncurry_tildeEta_wsc h
  have htOmega_c : Continuous (Function.uncurry tOmega) :=
    continuous_uncurry_tildeOmega_wsc h hcomp hφ
  have hDbar_pos : 0 < Dbar := coulombDiamBound_pos φ ρ₀ η v
  let X : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀
  let Y : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ∂μ₀
  let Z : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀
  have hX_nn : ∀ t, 0 ≤ X t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hY_nn : ∀ t, 0 ≤ Y t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_nn : ∀ t, 0 ≤ Z t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hXY_cont, hXZ_cont, hXY_d, hXZ_d⟩ := lem_aux_energy h hcomp hφ hφ_lb
  have h2α : 0 < 2 * α := by positivity
  set κ : ℝ := ψ_m * (1 - α) ^ 2 / (6 * B ^ 2)
  have hκ_pos : 0 < κ := by positivity
  set p_exp : ℝ := 3 / (2 * α)
  have hp_gt1 : 1 < p_exp := by rw [one_lt_div h2α]; linarith
  set c₀ : ℝ := (p_exp / κ) ^ (1 / (2 * α))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hκc₀ : κ * c₀ ^ (2 * α) = p_exp := by
    dsimp only [c₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one,
      mul_div_cancel₀ _ hκ_pos.ne']
  set r_thr : ℝ := min Dbar ((2 * B ^ 2 / (1 - α) ^ 2) ^ (1 / (2 * α)))
  have hr_thr_pos : 0 < r_thr := lt_min hDbar_pos (Real.rpow_pos_of_pos (by positivity) _)
  set T : ℝ := max 1 ((c₀ / r_thr) ^ (2 * α))
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT_ge1
  let δ : ℝ → ℝ := fun t ↦ c₀ / (T + t) ^ (1 / (2 * α))
  let γ : ℝ → ℝ := fun t ↦ (1 - α) ^ 2 * (δ t) ^ (2 * α) / (2 * B ^ 2)
  have hδ_pos : ∀ t ≥ 0, 0 < δ t := fun t ht ↦
    div_pos hc₀_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hδ_le_thr : ∀ t ≥ 0, δ t ≤ r_thr := fun t ht ↦ by
    dsimp only [δ]
    have hpow_ge : (c₀ / r_thr) ^ (2 * α) ≤ T + t := (le_max_right 1 _).trans (by linarith)
    have hpow1 : c₀ / r_thr ≤ (T + t) ^ (1 / (2 * α)) := by
      calc c₀ / r_thr = ((c₀ / r_thr) ^ (2 * α)) ^ (1 / (2 * α)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h2α.ne', Real.rpow_one]
        _ ≤ (T + t) ^ (1 / (2 * α)) := Real.rpow_le_rpow (by positivity) hpow_ge (by positivity)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    calc c₀ = r_thr * (c₀ / r_thr) := by field_simp [hr_thr_pos.ne']
      _ ≤ r_thr * (T + t) ^ (1 / (2 * α)) := mul_le_mul_of_nonneg_left hpow1 hr_thr_pos.le
  have hδ_le_Dbar : ∀ t ≥ 0, δ t ≤ Dbar := fun t ht ↦ (hδ_le_thr t ht).trans (min_le_left _ _)
  have hγ_pos : ∀ t ≥ 0, 0 < γ t := fun t ht ↦ by
    dsimp only [γ]; exact div_pos (mul_pos (sq_pos_of_pos (by linarith))
      (Real.rpow_pos_of_pos (hδ_pos t ht) _)) (by positivity)
  have hγ_le1 : ∀ t ≥ 0, γ t ≤ 1 := fun t ht ↦ by
    have hδp : (δ t) ^ (2 * α) ≤ 2 * B ^ 2 / (1 - α) ^ 2 := by
      have hle := (hδ_le_thr t ht).trans (min_le_right _ _)
      calc (δ t) ^ (2 * α) ≤ ((2 * B ^ 2 / (1 - α) ^ 2) ^ (1 / (2 * α))) ^ (2 * α) :=
            Real.rpow_le_rpow (hδ_pos t ht).le hle h2α.le
        _ = 2 * B ^ 2 / (1 - α) ^ 2 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one]
    dsimp only [γ]; rw [div_le_one (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hδp (sq_nonneg (1 - α))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith
  set A_γ : ℝ := (1 - α) ^ 2 * c₀ ^ (2 * α) / (2 * B ^ 2)
  have hAγ_pos : 0 < A_γ := by positivity
  have hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (-A_γ / (T + t) ^ 2) t := fun t ht ↦ by
    have hTt : 0 < T + t := by linarith
    have hcongr : γ =ᶠ[𝓝 t] fun s ↦ A_γ / (T + s) := by
      filter_upwards [Ioi_mem_nhds (by linarith : -T / 2 < t)] with s hs
      have hs' : 0 < T + s := by linarith [show -T / 2 < s from hs]
      dsimp only [γ, δ, A_γ]
      rw [Real.div_rpow hc₀_pos.le (Real.rpow_nonneg hs'.le _), ← Real.rpow_mul hs'.le,
        one_div_mul_cancel h2α.ne', Real.rpow_one]; ring
    have hd : HasDerivAt (fun s ↦ A_γ / (T + s)) (-A_γ / (T + t) ^ 2) t := by
      have hlin : HasDerivAt (fun s ↦ T + s) 1 t := (hasDerivAt_id t).const_add T
      convert (hasDerivAt_const t A_γ).div hlin hTt.ne' using 1; ring
    exact hd.congr_of_eventuallyEq hcongr
  have hγ_cont : ContinuousOn γ (Ici 0) := fun t ht ↦
    (hγ_deriv t ht).continuousAt.continuousWithinAt
  let L : ℝ → ℝ := fun t ↦ (1 + γ t) * X t + Y t + γ t * Z t
  have hL_eq : ∀ t, L t = 2 * ((X t + Y t) / 2) + 2 * γ t * ((X t + Z t) / 2) := fun _ ↦ by
    dsimp only [L]; ring
  have hL_cont : ContinuousOn L (Ici 0) := by
    rw [show L = fun t ↦ 2 * ((X t + Y t) / 2) + 2 * γ t * ((X t + Z t) / 2) from funext hL_eq]
    exact (continuousOn_const.mul hXY_cont).add ((continuousOn_const.mul hγ_cont).mul hXZ_cont)
  have hL_deriv_ineq : ∀ t > 0, ∃ L' : ℝ, HasDerivAt L L' t ∧
      L' ≤ -κ * (δ t) ^ (2 * α) * L t + ψ_m * (δ t) ^ 3 := fun t ht ↦ by
    obtain ⟨D₁, hD₁, hD₁_le⟩ := hXY_d t ht
    obtain ⟨hD₂, hD₂_le⟩ := hXZ_d t ht
    set D₂ : ℝ := -(∫ x, ∫ y, φ |η t x - η t y| * (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀)
    have hLd : HasDerivAt L (2 * D₁ + (2 * (-A_γ / (T + t) ^ 2) * ((X t + Z t) / 2) +
        2 * γ t * D₂)) t := by
      rw [show L = fun s ↦ 2 * ((X s + Y s) / 2) + 2 * γ s * ((X s + Z s) / 2) from funext hL_eq]
      exact (hD₁.const_mul 2).fun_add (((hγ_deriv t ht.le).const_mul 2).fun_mul hD₂)
    have hγ'_nonpos : 2 * (-A_γ / (T + t) ^ 2) * ((X t + Z t) / 2) ≤ 0 := by
      have hXZ_nn : 0 ≤ (X t + Z t) / 2 := by linarith [hX_nn t, hZ_nn t]
      have hd_neg : -A_γ / (T + t) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hd_neg)
        hXZ_nn
    refine ⟨_, hLd, prop_5_1_ii_deriv_step hα1 hB hψ_m (hδ_pos t ht.le) (hγ_pos t ht.le)
      (hγ_le1 t ht.le) rfl (psiPrimitive_nonneg hφ (hδ_pos t ht.le).le)
      (psiPrimitive_le_rpow_of_le hφ hα1 hφ_ub ⟨(hδ_pos t ht.le).le, hδ_le_Dbar t ht.le⟩)
      (hX_nn t) (hZ_nn t) hD₁_le hD₂_le hγ'_nonpos
      (integral_omega_sub_sq_bound h hcomp hφ ht.le (hδ_pos t ht.le))⟩
  set A_c : ℝ := ψ_m * c₀ ^ 3
  have hA_c_pos : 0 < A_c := by positivity
  have hL0_nn : 0 ≤ L 0 :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith [hγ_pos 0 le_rfl]) (hX_nn 0)) (hY_nn 0))
      (mul_nonneg (hγ_pos 0 le_rfl).le (hZ_nn 0))
  have hL_bound := prop_5_1_ii_ode_bound hα0 hψ_m hT_pos hc₀_pos hκc₀ hL0_nn hL_cont
    hL_deriv_ineq
  set C₁ : ℝ := L 0 * T ^ (p_exp - 1) + A_c
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ L 0 * T ^ (p_exp - 1) := mul_nonneg hL0_nn (Real.rpow_nonneg hT_pos.le _)
    linarith
  refine ⟨C₁, hC₁_pos, fun t ht ↦ ?_⟩
  have hXY_le_L : X t + Y t ≤ L t := by
    dsimp only [L]
    linarith [mul_nonneg (hγ_pos t ht).le (hX_nn t), mul_nonneg (hγ_pos t ht).le (hZ_nn t)]
  have hpow_le : (T + t) ^ (-(p_exp - 1)) ≤ (1 + t) ^ (-(p_exp - 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hL_le := (hL_bound t ht).trans (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le)
  have hec : Continuous (tEta t) := htEta_c.comp (continuous_const.prodMk continuous_id)
  have hoc : Continuous (tOmega t) := htOmega_c.comp (continuous_const.prodMk continuous_id)
  have hsplit : ∫ x, ∫ y, ((tEta t x - tEta t y) ^ 2 + (tOmega t x - tOmega t y) ^ 2) ∂μ₀ ∂μ₀ =
      X t + Y t := double_integral_add_wsc hS_comp
    (((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2)
    (((hoc.comp continuous_fst).sub (hoc.comp continuous_snd)).pow 2)
  rw [hsplit]
  exact hXY_le_L.trans hL_le

/-- Proposition 5.1(ii) (`LT_hydro_final_v2.tex:1895-1916`): for a compactly supported 1D
Coulomb--quadratic Lagrangian solution with weakly singular weight `φ(r) ≤ B r^{-α}` (`0 < α < 1`)
and `φ(r) ≥ ψ_m > 0` on `(0, D̄]`, the spatial/auxiliary fluctuation decays as
`O((1 + t)^{-(3 / (2 α) - 1)})` and the velocity fluctuation decays as
`O((1 + t)^{-(1 - α)(3 / (2 α) - 1)})`. -/
theorem prop_5_1_ii {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {ψ_m α B : ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m ≤ φ r)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hφ_ub : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), φ r ≤ B * r ^ (-α)) :
    let μ₀ := densityMeasure ρ₀
    let tEta := tildeEtaCoulomb μ₀ (v 0) η
    let tOmega := tildeOmegaCoulomb φ μ₀ η v
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
      ∫ x, ∫ y, ((tEta t x - tEta t y) ^ 2 + (tOmega t x - tOmega t y) ^ 2) ∂μ₀ ∂μ₀ ≤
        C₁ * (1 + t) ^ (-(3 / (2 * α) - 1)) ∧
      ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀ ≤
        C₂ * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1))) := by
  dsimp only
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set tOmega := tildeOmegaCoulomb φ μ₀ η v
  set Dbar : ℝ := coulombDiamBound φ ρ₀ η v
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have htEta_c : Continuous (Function.uncurry tEta) := continuous_uncurry_tildeEta_wsc h
  have htOmega_c : Continuous (Function.uncurry tOmega) :=
    continuous_uncurry_tildeOmega_wsc h hcomp hφ
  have hDbar_ge2 : 2 ≤ Dbar := two_le_coulombDiamBound φ ρ₀ η v
  have hdiam_le : ∀ t ≥ 0, Metric.diam (η t '' S) ≤ Dbar :=
    diam_eta_le_coulombDiamBound h hcomp hφ
  obtain ⟨C₁, hC₁_pos, hXY_decay⟩ :=
    prop_5_1_ii_XY_decay h hcomp hφ hψ_m hφ_lb hα0 hα1 hB hφ_ub
  set K_s : ℝ := 6 * (B / (1 - α)) ^ 2
  set C₂ : ℝ := 3 * C₁ + K_s * C₁ ^ (1 - α)
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ K_s * C₁ ^ (1 - α) := mul_nonneg (by positivity) (Real.rpow_nonneg hC₁_pos.le _)
    linarith
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun t ht ↦ ⟨hXY_decay t ht, ?_⟩⟩
  have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hvt_c : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
  have hec : Continuous (tEta t) := htEta_c.comp (continuous_const.prodMk continuous_id)
  have hoc : Continuous (tOmega t) := htOmega_c.comp (continuous_const.prodMk continuous_id)
  let X_val : ℝ := ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀
  let Y_val : ℝ := ∫ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ∂μ₀
  have hXY_split : ∫ x, ∫ y, ((tEta t x - tEta t y) ^ 2 + (tOmega t x - tOmega t y) ^ 2) ∂μ₀ ∂μ₀ =
      X_val + Y_val := double_integral_add_wsc hS_comp
    (((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2)
    (((hoc.comp continuous_fst).sub (hoc.comp continuous_snd)).pow 2)
  have hX_nn : 0 ≤ X_val := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hY_nn : 0 ≤ Y_val := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hX_bd : X_val ≤ C₁ * (1 + t) ^ (-(3 / (2 * α) - 1)) := by
    have := hXY_decay t ht; linarith [hXY_split]
  have hY_bd : Y_val ≤ C₁ * (1 + t) ^ (-(3 / (2 * α) - 1)) := by
    have := hXY_decay t ht; linarith [hXY_split]
  let I : ℝ → ℝ := fun x ↦
    ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) ∂μ₀
  let K : ℝ → ℝ := fun x ↦ ∫ z, ((tEta t x - tEta t z) ^ 2) ^ (1 - α) ∂μ₀
  have hI_sq : ∀ x ∈ S, (I x) ^ 2 ≤ (B / (1 - α)) ^ 2 * K x := fun x hx ↦ by
    have hf_c : Continuous fun z ↦
        psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) :=
      (hΨ_c.comp (continuous_const.sub hηt_c)).sub
        (hΨ_c.comp (continuous_const.sub etaRef_continuous))
    have hf2_int := integrable_of_continuous_compactSupport_wsc hS_comp (hf_c.pow 2)
    have hK_int : Integrable (fun z ↦ ((tEta t x - tEta t z) ^ 2) ^ (1 - α)) μ₀ :=
      integrable_of_continuous_compactSupport_wsc hS_comp
        (((continuous_const.sub hec).pow 2).rpow_const fun _ ↦ Or.inr (by linarith))
    refine (sq_integral_le_integral_sq_wsc
      (memLp_two_of_continuous_compactSupport_wsc hS_comp hf_c)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hf2_int (hK_int.const_mul _) (ae_mem_support_wsc.mono fun z hz ↦ ?_)
    set a := η t x - η t z; set b := etaRef μ₀ x - etaRef μ₀ z
    have hsign : 0 ≤ a * b :=
      mul_nonneg_of_strictMono_monotone (h.strictMono_eta ht) etaRef_mono x z
    have ha_le : |a| ≤ Dbar := by
      have hdist := Metric.dist_le_diam_of_mem (hS_comp.image hηt_c).isBounded
        ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
      rw [Real.dist_eq] at hdist; exact hdist.trans (hdiam_le t ht)
    have hb_le : |b| ≤ Dbar := (abs_etaRef_sub_le x z).trans hDbar_ge2
    have hsub_le : |a - b| ≤ Dbar := by
      rcases mul_nonneg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_le]
        exact ⟨by linarith [(abs_le.1 hb_le).2], by linarith [(abs_le.1 ha_le).2]⟩
      · rw [abs_le]
        exact ⟨by linarith [(abs_le.1 ha_le).1], by linarith [(abs_le.1 hb_le).1]⟩
    have hdiff : a - b = tEta t x - tEta t z := by
      simp only [a, b, tEta, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]; ring
    have hpsi_bd : |psiPrimitive φ a - psiPrimitive φ b| ≤
        (B / (1 - α)) * |tEta t x - tEta t z| ^ (1 - α) := by
      calc |psiPrimitive φ a - psiPrimitive φ b|
          ≤ |psiPrimitive φ (a - b)| := psiPrimitive_sub_le_of_le_max hφ hsign
        _ = psiPrimitive φ |a - b| := abs_psiPrimitive hφ _
        _ ≤ (B / (1 - α)) * |a - b| ^ (1 - α) :=
            psiPrimitive_le_rpow_of_le hφ hα1 hφ_ub ⟨abs_nonneg _, hsub_le⟩
        _ = (B / (1 - α)) * |tEta t x - tEta t z| ^ (1 - α) := by rw [hdiff]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hpsi_bd 2
    have hrpow_sq : (|tEta t x - tEta t z| ^ (1 - α)) ^ 2 =
        ((tEta t x - tEta t z) ^ 2) ^ (1 - α) := by
      rw [← Real.rpow_natCast (|tEta t x - tEta t z| ^ (1 - α)) 2, ← Real.rpow_mul (abs_nonneg _),
        mul_comm, Real.rpow_mul (abs_nonneg _), Real.rpow_natCast, sq_abs]
    rw [sq_abs, mul_pow, hrpow_sq] at hsq
    exact hsq
  have hK_int : Integrable K μ₀ := integrable_of_continuous_compactSupport_wsc hS_comp
    (continuous_integral_of_continuous_compactSupport_wsc hS_comp
      ((((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2).rpow_const
        fun _ ↦ Or.inr (by linarith)))
  have hK_avg_le : ∫ x, K x ∂μ₀ ≤ X_val ^ (1 - α) := by
    let g : ℝ → ℝ := fun u ↦ u ^ (1 - α)
    let f : ℝ × ℝ → ℝ := fun p ↦ (tEta t p.1 - tEta t p.2) ^ 2
    have hf_c : Continuous f := ((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2
    have hf_int : Integrable f (μ₀.prod μ₀) :=
      prod_integrable_of_continuous_compactSupport_wsc hS_comp
        (show Continuous (Function.uncurry fun x y ↦ (tEta t x - tEta t y) ^ 2) from hf_c)
    have hgf_int : Integrable (g ∘ f) (μ₀.prod μ₀) :=
      prod_integrable_of_continuous_compactSupport_wsc hS_comp
        (show Continuous (Function.uncurry fun x y ↦ ((tEta t x - tEta t y) ^ 2) ^ (1 - α)) from
          hf_c.rpow_const fun _ ↦ Or.inr (by linarith))
    have hjens := (Real.concaveOn_rpow (by linarith) (by linarith)).le_map_integral
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
      (.of_forall fun p ↦ sq_nonneg _) hf_int hgf_int
    have hprod_gf : ∫ p, (g ∘ f) p ∂(μ₀.prod μ₀) = ∫ x, K x ∂μ₀ := integral_prod (g ∘ f) hgf_int
    have hprod_f : ∫ p, f p ∂(μ₀.prod μ₀) = X_val := integral_prod f hf_int
    change ∫ p, (g ∘ f) p ∂(μ₀.prod μ₀) ≤ g (∫ p, f p ∂(μ₀.prod μ₀)) at hjens
    rw [hprod_gf, hprod_f] at hjens; exact hjens
  have hZ_inner : ∀ x ∈ S, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ≤
      3 * ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ +
      3 * (B / (1 - α)) ^ 2 * K x + 3 * (B / (1 - α)) ^ 2 * ∫ u, K u ∂μ₀ := fun x hx ↦ by
    have hiZ : Integrable (fun y ↦ (v t x - v t y) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport_wsc hS_comp ((continuous_const.sub hvt_c).pow 2)
    have hiY : Integrable (fun y ↦ (tOmega t x - tOmega t y) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport_wsc hS_comp ((continuous_const.sub hoc).pow 2)
    have ha1 := hiY.const_mul 3
    have ha2 : Integrable (fun _ : ℝ ↦ 3 * (B / (1 - α)) ^ 2 * K x) μ₀ := integrable_const _
    have ha3 := hK_int.const_mul (3 * (B / (1 - α)) ^ 2)
    have h1 : ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ≤
        ∫ y, (3 * (tOmega t x - tOmega t y) ^ 2 + 3 * (B / (1 - α)) ^ 2 * K x +
          3 * (B / (1 - α)) ^ 2 * K y) ∂μ₀ := by
      refine integral_mono_ae hiZ ((ha1.add ha2).add ha3) (ae_mem_support_wsc.mono fun y hy ↦ ?_)
      dsimp only
      have hv_sub : v t x - v t y = (tOmega t x - tOmega t y) - I x + I y := by
        simp only [tOmega, tildeOmegaCoulomb_apply, I]; ring
      rw [hv_sub]
      nlinarith [hI_sq x hx, hI_sq y hy, sq_nonneg ((tOmega t x - tOmega t y) + I x),
        sq_nonneg ((tOmega t x - tOmega t y) - I y), sq_nonneg (I x - I y)]
    have h2 : ∫ y, (3 * (tOmega t x - tOmega t y) ^ 2 + 3 * (B / (1 - α)) ^ 2 * K x +
        3 * (B / (1 - α)) ^ 2 * K y) ∂μ₀ =
        3 * ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ +
        3 * (B / (1 - α)) ^ 2 * K x + 3 * (B / (1 - α)) ^ 2 * ∫ u, K u ∂μ₀ := by
      rw [integral_add (f := fun y ↦ 3 * (tOmega t x - tOmega t y) ^ 2 +
            3 * (B / (1 - α)) ^ 2 * K x) (g := fun y ↦ 3 * (B / (1 - α)) ^ 2 * K y)
          (ha1.add ha2) ha3,
        integral_add (f := fun y ↦ 3 * (tOmega t x - tOmega t y) ^ 2)
          (g := fun _ ↦ 3 * (B / (1 - α)) ^ 2 * K x) ha1 ha2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    exact h1.trans_eq h2
  have hiZ_out : Integrable (fun x ↦ ∫ y, (v t x - v t y) ^ 2 ∂μ₀) μ₀ :=
    integrable_of_continuous_compactSupport_wsc hS_comp
      (continuous_integral_of_continuous_compactSupport_wsc hS_comp
        (((hvt_c.comp continuous_fst).sub (hvt_c.comp continuous_snd)).pow 2))
  have hiY_out : Integrable (fun x ↦ ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀) μ₀ :=
    integrable_of_continuous_compactSupport_wsc hS_comp
      (continuous_integral_of_continuous_compactSupport_wsc hS_comp
        (((hoc.comp continuous_fst).sub (hoc.comp continuous_snd)).pow 2))
  have hb1 := hiY_out.const_mul 3
  have hb2 := hK_int.const_mul (3 * (B / (1 - α)) ^ 2)
  have hb3 : Integrable (fun _ : ℝ ↦ 3 * (B / (1 - α)) ^ 2 * ∫ u, K u ∂μ₀) μ₀ :=
    integrable_const _
  have hout := integral_mono_ae hiZ_out ((hb1.add hb2).add hb3)
    (ae_mem_support_wsc.mono hZ_inner)
  have hout_eq : ∫ x, (3 * ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ +
      3 * (B / (1 - α)) ^ 2 * K x + 3 * (B / (1 - α)) ^ 2 * ∫ u, K u ∂μ₀) ∂μ₀ =
      3 * Y_val + K_s * ∫ x, K x ∂μ₀ := by
    rw [integral_add (f := fun x ↦ 3 * ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ +
          3 * (B / (1 - α)) ^ 2 * K x) (g := fun _ ↦ 3 * (B / (1 - α)) ^ 2 * ∫ u, K u ∂μ₀)
        (hb1.add hb2) hb3,
      integral_add (f := fun x ↦ 3 * ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀)
        (g := fun x ↦ 3 * (B / (1 - α)) ^ 2 * K x) hb1 hb2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [Y_val, K_s]; ring
  have hZ_le_YX : ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀ ≤ 3 * Y_val + K_s * X_val ^ (1 - α) := by
    have h1 := hout.trans_eq hout_eq
    have h2 := mul_le_mul_of_nonneg_left hK_avg_le (by positivity : 0 ≤ K_s)
    linarith
  have hY_alg : Y_val ≤ C₁ * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1))) := by
    have hexp_le : -(3 / (2 * α) - 1) ≤ -((1 - α) * (3 / (2 * α) - 1)) := by
      have hp : 0 < 3 / (2 * α) - 1 := by
        have : 1 < 3 / (2 * α) := by rw [one_lt_div (by positivity)]; linarith
        linarith
      nlinarith
    exact hY_bd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + t) hexp_le) hC₁_pos.le)
  have hX_alg : X_val ^ (1 - α) ≤ C₁ ^ (1 - α) * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1))) := by
    have hpow := Real.rpow_le_rpow hX_nn hX_bd (by linarith : 0 ≤ 1 - α)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith)]
    congr 2; ring
  have h1 := mul_le_mul_of_nonneg_left hY_alg (by norm_num : (0 : ℝ) ≤ 3)
  have h2 := mul_le_mul_of_nonneg_left hX_alg (by positivity : 0 ≤ K_s)
  calc ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀
      ≤ 3 * Y_val + K_s * X_val ^ (1 - α) := hZ_le_YX
    _ ≤ 3 * (C₁ * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1)))) +
        K_s * (C₁ ^ (1 - α) * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1)))) := add_le_add h1 h2
    _ = C₂ * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1))) := by dsimp only [C₂]; ring

/-! ### Theorem 1.2: Eulerian convergence to the Coulomb--quadratic flock profile -/

/-- Theorem 1.2(i) (`LT_hydro_final_v2.tex:420-435`): for a compactly supported global classical 1D
Eulerian solution with Coulomb--quadratic interaction `W'(x) = x - sgn(x)` and a bounded
communication weight `φ` satisfying `ψ_m ≤ φ(r)` on `(0, R]` with either `∀ r > 0, 0 < φ r` or
`D̄ ≤ R`, `W_∞(ρ(t), ρ_∞(t)) + ‖u(t, ·) - u_∞‖_{L^∞(ρ(t))} → 0` exponentially fast as `t → ∞`. -/
theorem thm_1_2_i {φ : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {R ψ_m ψ_M : ℝ}
    (h : IsClassicalEulerAlignment1D coulombQuadDeriv φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hR : 0 < R) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 R, ψ_m ≤ φ r)
    (hφ_ext : (∀ r > 0, 0 < φ r) ∨ coulombDiamBoundEulerian φ (ρ 0) (u 0) ≤ R)
    (hφ_ub : ∀ r ≥ 0, φ r ≤ ψ_M) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    ∃ C > 0, ∃ γ > 0, ∀ t ≥ 0,
      TauCeti.wassersteinEDist ∞ (μ t) (measureAsympCoulomb (η_c t)) +
        eLpNorm (fun z ↦ u t z - u_inf) ∞ (μ t) ≤ ENNReal.ofReal (C * Real.exp (-γ * t)) := by
  dsimp only
  have _ := hR
  obtain ⟨η, hL, hmap, _, _, _, _⟩ :=
    h.exists_lagrangian hcomp hφ locallyIntegrable_coulombQuadDeriv
  set μ₀ : Measure ℝ := densityMeasure (ρ 0); set S : Set ℝ := μ₀.support
  set v : ℝ → ℝ → ℝ := fun t x ↦ u t (η t x)
  have hv0 : v 0 = u 0 := funext fun x ↦ by simp only [v, hL.eta_zero]
  set u_inf : ℝ := asympVelocity μ₀ (u 0)
  have hu_inf_eq : u_inf = asympVelocity μ₀ (v 0) := by rw [hv0]
  have := isProbabilityMeasure_densityMeasure hL.rho0_nonneg hL.rho0_mass
  have := noAtoms_densityMeasure (ρ 0)
  have hS_comp : IsCompact S := isCompact_support_densityMeasure hL.rho0_nonneg hL.rho0_cont hcomp
  have hDbar_pos : 0 < coulombDiamBound φ (ρ 0) η v := coulombDiamBound_pos φ (ρ 0) η v
  have hDbar_eq : coulombDiamBound φ (ρ 0) η v = coulombDiamBoundEulerian φ (ρ 0) (u 0) :=
    coulombDiamBound_eq_eulerian φ (ρ 0) (u 0) hL.eta_zero (fun x ↦ congrFun hv0 x)
  have hψm_Dbar : ∃ ψ_m' > 0, ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ (ρ 0) η v), ψ_m' ≤ φ r := by
    rcases hφ_ext with hpos | hDR
    · exact ⟨φ (coulombDiamBound φ (ρ 0) η v), hpos _ hDbar_pos, fun r hr ↦
        ((isCommWeight_iff φ).1 ((isCommWeight1D_iff φ).1 hφ).1).2 hr.1 hDbar_pos hr.2⟩
    · exact ⟨ψ_m, hψ_m, fun r hr ↦ hφ_lb r ⟨hr.1, hr.2.trans (hDbar_eq ▸ hDR)⟩⟩
  obtain ⟨ψ_m', hψ_m'_pos, hφ_lb'⟩ := hψm_Dbar
  obtain ⟨C, hC_pos, γ, hγ_pos, hdecay⟩ := prop_5_1_i hL hcomp hφ hψ_m'_pos hφ_lb' hφ_ub
  refine ⟨C, hC_pos, γ, hγ_pos, fun t ht ↦ ?_⟩
  have hηt_c : Continuous (η t) := hL.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hut_c : Continuous (u t) := h.u_contDiff.continuous.comp
    (continuous_const.prodMk continuous_id)
  have h_center_eq : centerOfMass (densityMeasure (ρ t)) =
      centerOfMass μ₀ + t * asympVelocity μ₀ (v 0) := by
    have him := integral_map (μ := μ₀) (f := fun z : ℝ ↦ z)
      hηt_c.measurable.aemeasurable aestronglyMeasurable_id
    rw [centerOfMass_def, hmap t ht, him]
    exact hL.centerOfMass_linear hcomp hφ coulombQuadDeriv_neg locallyIntegrable_coulombQuadDeriv
      t ht
  have hwst_le : TauCeti.wassersteinEDist ∞ (densityMeasure (ρ t))
      (measureAsympCoulomb (centerOfMass (densityMeasure (ρ t)))) ≤
      ENNReal.ofReal (Metric.diam (tildeEtaCoulomb μ₀ (v 0) η t '' S)) := by
    have hmap_inf : μ₀.map (etaAsympCoulomb μ₀ (v 0) t) =
        measureAsympCoulomb (centerOfMass (densityMeasure (ρ t))) := by
      rw [h_center_eq]; exact lem_rin_chr (v 0) t
    rw [← hmap_inf, hmap t ht]
    have htEta_c : Continuous (tildeEtaCoulomb μ₀ (v 0) η t) :=
      (continuous_uncurry_tildeEta_wsc hL).comp (continuous_const.prodMk continuous_id)
    have hη_asymp_m : Measurable (etaAsympCoulomb μ₀ (v 0) t) := by
      rw [show etaAsympCoulomb μ₀ (v 0) t =
          fun x ↦ centerOfMass μ₀ + t * asympVelocity μ₀ (v 0) + etaRef μ₀ x from
        funext fun _ ↦ etaAsympCoulomb_apply _ _ _ _]
      exact (continuous_const.add etaRef_continuous).measurable
    have heq_sub : (fun x ↦ η t x - etaAsympCoulomb μ₀ (v 0) t x) =
        fun x ↦ tildeEtaCoulomb μ₀ (v 0) η t x -
          ∫ y, tildeEtaCoulomb μ₀ (v 0) η t y ∂μ₀ := by
      ext x
      rw [hL.integral_tildeEtaCoulomb_eq_zero hcomp hφ coulombQuadDeriv_neg
        locallyIntegrable_coulombQuadDeriv ht, sub_zero, tildeEtaCoulomb_apply]
    have ⟨hdirac_eq, _, hdirac_le⟩ := lem_wst_dirac htEta_c hS_comp
    refine (lem_wst_le_eLpNorm hηt_c.measurable hη_asymp_m ∞).trans ?_
    rw [heq_sub, ← hdirac_eq]; exact hdirac_le
  have hvel_le : eLpNorm (fun z ↦ u t z - u_inf) ∞ (densityMeasure (ρ t)) ≤
      ENNReal.ofReal (Metric.diam (v t '' S)) := by
    rw [hu_inf_eq]
    exact eLpNorm_top_vel_sub_le_diam_1D (hmap t ht) hηt_c hut_c (fun _ ↦ rfl)
      (hL.momentum_conserved hcomp hφ coulombQuadDeriv_neg locallyIntegrable_coulombQuadDeriv t ht)
      hS_comp
  have hdiam_sum : Metric.diam (tildeEtaCoulomb μ₀ (v 0) η t '' S) + Metric.diam (v t '' S) ≤
      C * Real.exp (-γ * t) := by
    have hnn : 0 ≤ Metric.diam (tildeOmegaCoulomb φ μ₀ η v t '' S) := Metric.diam_nonneg
    linarith [hdecay t ht]
  calc TauCeti.wassersteinEDist ∞ (densityMeasure (ρ t))
          (measureAsympCoulomb (centerOfMass (densityMeasure (ρ t)))) +
        eLpNorm (fun z ↦ u t z - u_inf) ∞ (densityMeasure (ρ t))
      ≤ ENNReal.ofReal (Metric.diam (tildeEtaCoulomb μ₀ (v 0) η t '' S)) +
          ENNReal.ofReal (Metric.diam (v t '' S)) := add_le_add hwst_le hvel_le
    _ = ENNReal.ofReal (Metric.diam (tildeEtaCoulomb μ₀ (v 0) η t '' S) +
          Metric.diam (v t '' S)) :=
        (ENNReal.ofReal_add Metric.diam_nonneg Metric.diam_nonneg).symm
    _ ≤ ENNReal.ofReal (C * Real.exp (-γ * t)) := ENNReal.ofReal_le_ofReal hdiam_sum

/-- Theorem 1.2(ii) (`LT_hydro_final_v2.tex:420-446`): for a compactly supported global classical 1D
Eulerian solution with Coulomb--quadratic interaction `W'(x) = x - sgn(x)` and a weakly singular
communication weight satisfying `ψ_m ≤ φ(r) ≤ B r^{-α}` on `(0, R]` (`0 < α < 1`) with either
`∀ r > 0, 0 < φ r` or `D̄ ≤ R`, `W_2(ρ(t), ρ_∞(t))` decays as `O((1 + t)^{-(3 / (4 α) - 1 / 2)})`
and `‖u(t, ·) - u_∞‖_{L²(ρ(t))}` decays as `O((1 + t)^{-(1 - α)(3 / (4 α) - 1 / 2)})`. -/
theorem thm_1_2_ii {φ : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {α R ψ_m B : ℝ}
    (h : IsClassicalEulerAlignment1D coulombQuadDeriv φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hR : 0 < R) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 R, ψ_m ≤ φ r)
    (hφ_ext : (∀ r > 0, 0 < φ r) ∨ coulombDiamBoundEulerian φ (ρ 0) (u 0) ≤ R)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hφ_ub : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
      TauCeti.wassersteinEDist 2 (μ t) (measureAsympCoulomb (η_c t)) ≤
        ENNReal.ofReal (C₁ * (1 + t) ^ (-(3 / (4 * α) - 1 / 2))) ∧
      eLpNorm (fun z ↦ u t z - u_inf) 2 (μ t) ≤
        ENNReal.ofReal (C₂ * (1 + t) ^ (-((1 - α) * (3 / (4 * α) - 1 / 2)))) := by
  dsimp only
  obtain ⟨η, hL, hmap, _, _, _, _⟩ :=
    h.exists_lagrangian hcomp hφ locallyIntegrable_coulombQuadDeriv
  set μ₀ : Measure ℝ := densityMeasure (ρ 0); set S : Set ℝ := μ₀.support
  set v : ℝ → ℝ → ℝ := fun t x ↦ u t (η t x)
  have hv0 : v 0 = u 0 := funext fun x ↦ by simp only [v, hL.eta_zero]
  set u_inf : ℝ := asympVelocity μ₀ (u 0)
  have hu_inf_eq : u_inf = asympVelocity μ₀ (v 0) := by rw [hv0]
  have := isProbabilityMeasure_densityMeasure hL.rho0_nonneg hL.rho0_mass
  have := noAtoms_densityMeasure (ρ 0)
  have hS_comp : IsCompact S := isCompact_support_densityMeasure hL.rho0_nonneg hL.rho0_cont hcomp
  set Dbar : ℝ := coulombDiamBound φ (ρ 0) η v
  have hDbar_pos : 0 < Dbar := coulombDiamBound_pos φ (ρ 0) η v
  have hDbar_eq : Dbar = coulombDiamBoundEulerian φ (ρ 0) (u 0) :=
    coulombDiamBound_eq_eulerian φ (ρ 0) (u 0) hL.eta_zero (fun x ↦ congrFun hv0 x)
  have hψm_Dbar : ∃ ψ_m' > 0, ∀ r ∈ Set.Ioc 0 Dbar, ψ_m' ≤ φ r := by
    rcases hφ_ext with hpos | hDR
    · exact ⟨φ Dbar, hpos Dbar hDbar_pos, fun r hr ↦
        ((isCommWeight_iff φ).1 ((isCommWeight1D_iff φ).1 hφ).1).2 hr.1 hDbar_pos hr.2⟩
    · exact ⟨ψ_m, hψ_m, fun r hr ↦ hφ_lb r ⟨hr.1, hr.2.trans (hDbar_eq ▸ hDR)⟩⟩
  obtain ⟨ψ_m', hψ_m'_pos, hφ_lb'⟩ := hψm_Dbar
  set B' : ℝ := B * max 1 ((Dbar / R) ^ α)
  have hB'_pos : 0 < B' := mul_pos hB (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hφ_ub' : ∀ r ∈ Set.Ioc 0 Dbar, φ r ≤ B' * r ^ (-α) := fun r hr ↦ by
    rcases le_or_gt r R with hrR | hrR
    · have h1 := hφ_ub r ⟨hr.1, hrR⟩
      have hB_le : B ≤ B' := by
        simpa using mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) ((Dbar / R) ^ α)) hB.le
      exact h1.trans (mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hr.1.le _))
    · have hanti : φ r ≤ φ R := ((isCommWeight_iff φ).1 ((isCommWeight1D_iff φ).1 hφ).1).2
        hR hr.1 hrR.le
      have hR_le := hφ_ub R ⟨hR, le_rfl⟩
      have hpow_le : r ^ α ≤ Dbar ^ α := Real.rpow_le_rpow hr.1.le hr.2 hα0.le
      have hratio : R ^ (-α) ≤ (Dbar / R) ^ α * r ^ (-α) := by
        have hpos_r : 0 < r ^ α := Real.rpow_pos_of_pos hr.1 _
        have hpos_R : 0 < R ^ α := Real.rpow_pos_of_pos hR _
        rw [Real.div_rpow hDbar_pos.le hR.le, Real.rpow_neg hR.le, Real.rpow_neg hr.1.le,
          div_eq_mul_inv, mul_comm (Dbar ^ α), mul_assoc, ← div_eq_mul_inv]
        exact le_mul_of_one_le_right (inv_pos.2 hpos_R).le ((one_le_div hpos_r).2 hpow_le)
      calc φ r ≤ φ R := hanti
        _ ≤ B * R ^ (-α) := hR_le
        _ ≤ B * ((Dbar / R) ^ α * r ^ (-α)) := mul_le_mul_of_nonneg_left hratio hB.le
        _ ≤ B' * r ^ (-α) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hB.le) (Real.rpow_nonneg hr.1.le _)
  obtain ⟨K₁, hK₁_pos, K₂, hK₂_pos, hdecay⟩ :=
    prop_5_1_ii hL hcomp hφ hψ_m'_pos hφ_lb' hα0 hα1 hB'_pos hφ_ub'
  refine ⟨Real.sqrt (K₁ / 2), Real.sqrt_pos.2 (half_pos hK₁_pos),
    Real.sqrt (K₂ / 2), Real.sqrt_pos.2 (half_pos hK₂_pos), fun t ht ↦ ?_⟩
  have hηt_c : Continuous (η t) := hL.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hvt_c : Continuous (v t) := hL.v_cont.comp (continuous_const.prodMk continuous_id)
  have hut_c : Continuous (u t) := h.u_contDiff.continuous.comp
    (continuous_const.prodMk continuous_id)
  have htEta_c : Continuous (tildeEtaCoulomb μ₀ (v 0) η t) :=
    (continuous_uncurry_tildeEta_wsc hL).comp (continuous_const.prodMk continuous_id)
  have htOmega_c : Continuous (tildeOmegaCoulomb φ μ₀ η v t) :=
    (continuous_uncurry_tildeOmega_wsc hL hcomp hφ).comp (continuous_const.prodMk continuous_id)
  have hY_nn : 0 ≤ ∫ x, ∫ y, (tildeOmegaCoulomb φ μ₀ η v t x -
      tildeOmegaCoulomb φ μ₀ η v t y) ^ 2 ∂μ₀ ∂μ₀ :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hX_bd : ∫ x, ∫ y, (tildeEtaCoulomb μ₀ (v 0) η t x -
      tildeEtaCoulomb μ₀ (v 0) η t y) ^ 2 ∂μ₀ ∂μ₀ ≤ K₁ * (1 + t) ^ (-(3 / (2 * α) - 1)) := by
    have hsplit : ∫ x, ∫ y, ((tildeEtaCoulomb μ₀ (v 0) η t x - tildeEtaCoulomb μ₀ (v 0) η t y) ^ 2 +
        (tildeOmegaCoulomb φ μ₀ η v t x - tildeOmegaCoulomb φ μ₀ η v t y) ^ 2) ∂μ₀ ∂μ₀ =
        (∫ x, ∫ y, (tildeEtaCoulomb μ₀ (v 0) η t x - tildeEtaCoulomb μ₀ (v 0) η t y) ^ 2 ∂μ₀ ∂μ₀) +
        (∫ x, ∫ y, (tildeOmegaCoulomb φ μ₀ η v t x - tildeOmegaCoulomb φ μ₀ η v t y) ^ 2 ∂μ₀ ∂μ₀) :=
      double_integral_add_wsc hS_comp
        (((htEta_c.comp continuous_fst).sub (htEta_c.comp continuous_snd)).pow 2)
        (((htOmega_c.comp continuous_fst).sub (htOmega_c.comp continuous_snd)).pow 2)
    linarith [(hdecay t ht).1]
  have hZ_bd : ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀ ≤
      K₂ * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1))) := (hdecay t ht).2
  constructor
  · have h_center_eq : centerOfMass (densityMeasure (ρ t)) =
        centerOfMass μ₀ + t * asympVelocity μ₀ (v 0) := by
      have him := integral_map (μ := μ₀) (f := fun z : ℝ ↦ z)
        hηt_c.measurable.aemeasurable aestronglyMeasurable_id
      rw [centerOfMass_def, hmap t ht, him]
      exact hL.centerOfMass_linear hcomp hφ coulombQuadDeriv_neg locallyIntegrable_coulombQuadDeriv
        t ht
    have hmap_inf : μ₀.map (etaAsympCoulomb μ₀ (v 0) t) =
        measureAsympCoulomb (centerOfMass (densityMeasure (ρ t))) := by
      rw [h_center_eq]; exact lem_rin_chr (v 0) t
    have hη_asymp_c : Continuous (etaAsympCoulomb μ₀ (v 0) t) := by
      rw [show etaAsympCoulomb μ₀ (v 0) t =
          fun x ↦ centerOfMass μ₀ + t * asympVelocity μ₀ (v 0) + etaRef μ₀ x from
        funext fun _ ↦ etaAsympCoulomb_apply _ _ _ _]
      exact continuous_const.add etaRef_continuous
    have htEta_eq : (fun x ↦ η t x - etaAsympCoulomb μ₀ (v 0) t x) =
        tildeEtaCoulomb μ₀ (v 0) η t := funext fun x ↦ (tildeEtaCoulomb_apply _ _ _ _ _).symm
    have hLp : MemLp (fun x ↦ η t x - etaAsympCoulomb μ₀ (v 0) t x) 2 μ₀ :=
      htEta_eq ▸ memLp_two_of_continuous_compactSupport_wsc hS_comp htEta_c
    have hmean : ∫ x, (η t x - etaAsympCoulomb μ₀ (v 0) t x) ∂μ₀ = 0 := by
      rw [show (fun x ↦ η t x - etaAsympCoulomb μ₀ (v 0) t x) =
          tildeEtaCoulomb μ₀ (v 0) η t from htEta_eq]
      exact hL.integral_tildeEtaCoulomb_eq_zero hcomp hφ coulombQuadDeriv_neg
        locallyIntegrable_coulombQuadDeriv ht
    have hwst := lem_wst_two_symm hηt_c.measurable hη_asymp_c.measurable hLp hmean
    rw [← hmap_inf, hmap t ht]
    refine hwst.trans (ENNReal.ofReal_le_ofReal ?_)
    have heq_sub : ∀ x y, (η t x - etaAsympCoulomb μ₀ (v 0) t x) -
        (η t y - etaAsympCoulomb μ₀ (v 0) t y) =
        tildeEtaCoulomb μ₀ (v 0) η t x - tildeEtaCoulomb μ₀ (v 0) η t y := fun _ _ ↦ by
      simp only [tildeEtaCoulomb_apply]
    simp only [Real.norm_eq_abs, sq_abs, heq_sub]
    have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * ∫ x, ∫ y, (tildeEtaCoulomb μ₀ (v 0) η t x -
        tildeEtaCoulomb μ₀ (v 0) η t y) ^ 2 ∂μ₀ ∂μ₀) ≤
        Real.sqrt ((K₁ / 2) * (1 + t) ^ (-(3 / (2 * α) - 1))) :=
      Real.sqrt_le_sqrt (by linarith)
    refine hsqrt_le.trans_eq ?_
    rw [Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((1 + t) ^ (-(3 / (2 * α) - 1))), ← Real.rpow_mul (by linarith)]
    congr 2; ring
  · have hLp_v : MemLp (v t) 2 μ₀ := memLp_two_of_continuous_compactSupport_wsc hS_comp hvt_c
    have heq_lp := eLpNorm_two_vel_sub_eq (hmap t ht) hηt_c.measurable hut_c.measurable
      (fun _ ↦ rfl) hLp_v (hu_inf_eq ▸ hL.momentum_conserved hcomp hφ coulombQuadDeriv_neg
        locallyIntegrable_coulombQuadDeriv t ht)
    rw [heq_lp]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀) ≤
        Real.sqrt ((K₂ / 2) * (1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1)))) :=
      Real.sqrt_le_sqrt (by linarith)
    refine hsqrt_le.trans_eq ?_
    rw [Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((1 + t) ^ (-((1 - α) * (3 / (2 * α) - 1)))),
      ← Real.rpow_mul (by linarith)]
    congr 2; ring

/-- Counterexample to Remark 5.2 (`LT_hydro_final_v2.tex:1936-1938`,
`arXiv:2510.14123v2`): `φ = 1_{[0, 1]}` satisfies `IsCommWeight1D φ` and Theorem 1.2's local
lower bound `1 ≤ φ r` on `[0, 1]`, yet for every `(ρ₀, η, v)` we have
`2 ≤ coulombDiamBound φ ρ₀ η v` and `φ 2 = 0`, so no `ψ_m' > 0` bounds `φ` below on
`(0, coulombDiamBound φ ρ₀ η v]`. -/
theorem rmk_5_2_counterexample :
    ∃ (φ : ℝ → ℝ) (R ψ_m : ℝ),
      IsCommWeight1D φ ∧ 0 < R ∧ 0 < ψ_m ∧
      (∀ r ∈ Set.Icc 0 R, ψ_m ≤ φ r) ∧
      ∀ (ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ),
        ¬ (∃ ψ_m' > 0, ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m' ≤ φ r) := by
  let φ : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hφ : IsCommWeight1D φ := by
    rw [isCommWeight1D_iff, isCommWeight_iff]
    refine ⟨⟨fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) r, ?_⟩, fun R hR ↦ ?_⟩
    · intro a ha b hb hab
      dsimp only [φ]
      by_cases hb1 : b ≤ 1
      · have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, le_trans hab hb1⟩
        have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.le, hb1⟩
        rw [Set.indicator_of_mem ha_mem, Set.indicator_of_mem hb_mem]
      · rw [Set.indicator_of_notMem (fun h : b ∈ Set.Icc (0 : ℝ) 1 ↦ hb1 h.2)]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) a
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
        intervalIntegrable_const).indicator measurableSet_Icc
  refine ⟨φ, 1, 1, hφ, zero_lt_one, zero_lt_one,
    fun r hr ↦ by simp only [φ, Set.indicator_of_mem hr, le_rfl],
    fun ρ₀ η v ⟨ψ_m', hψ_m', hlb⟩ ↦ ?_⟩
  have h2_mem : (2 : ℝ) ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v) :=
    ⟨two_pos, two_le_coulombDiamBound φ ρ₀ η v⟩
  have hle := hlb 2 h2_mem
  have hzero : φ 2 = 0 := Set.indicator_of_notMem (by norm_num : ¬ (2 : ℝ) ∈ Set.Icc 0 1) _
  linarith

end Papers.arxiv_2510_14123

end
