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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2510_14123.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2510_14123.LagrangianBridge1D
import Papers.arxiv_2510_14123.ODEBounds
import Papers.arxiv_2510_14123.PrimitiveEstimates
import Papers.arxiv_2510_14123.WassersteinBridge

/-!
# One-Dimensional Coulomb--Quadratic Dynamics: Energy Dissipation and Bounded Weights

Dissipation inequalities and exponential flocking estimates for the one-dimensional
Euler--alignment system with the repulsive--attractive Coulomb--quadratic interaction potential
`W(x) = -|x| + x² / 2` and bounded radial communication weights, following Section 5.0–5.1 of
José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in
Euler--alignment system with nonlocal interaction forces* (`arXiv:2510.14123v2`).

## Main declarations

- `coulombDiamBound`: the uniform-in-time support-diameter upper bound `D̄` for 1D
  Coulomb--quadratic Lagrangian solutions (Proposition 3.1(ii) / Proposition 5.1).
- `diam_eta_le_coulombDiamBound`: proof that `D_η(t) ≤ coulombDiamBound φ ρ₀ η v` for all `t ≥ 0`.
- `lem_aux_energy`: Lemma 5.1, establishing the two fundamental `L²`
  dissipation inequalities `(5.2)` and `(5.3)` (and the exact energy identity `(5.5)`) for the
  perturbation variables `(η̃, ω̃, v)`.
- `prop_5_1_i`: Proposition 5.1(i) (`LT_hydro_final_v2.tex:1895-1916`), establishing
  exponential decay of the relative diameters `D_{η̃}(t) + D_{ω̃}(t) + D_v(t)` for bounded
  communication weights via the two-step `L²`-to-`L^∞` hypocoercivity upgrade.

## Source correspondence

- `arXiv:2510.14123v2`, Proposition 3.1(ii): `coulombDiamBound`,
  `diam_eta_le_coulombDiamBound`.
- `arXiv:2510.14123v2`, Lemma 5.1: `lem_aux_energy`.
- `arXiv:2510.14123v2`, Proposition 5.1(i): `prop_5_1_i`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2510_14123

/-! ### Uniform-in-time support diameter bound `D̄` -/

/-- The explicit uniform-in-time support-diameter upper bound `D̄` for 1D Coulomb--quadratic
Lagrangian solutions (Proposition 3.1(ii) / Proposition 5.1). -/
noncomputable def coulombDiamBound (φ ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) : ℝ :=
  let S := (densityMeasure ρ₀).support
  let ω₀ := auxOmega φ (densityMeasure ρ₀) η v 0
  2 + max (Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω₀ '' S) ^ 2))
    (max (Metric.diam (ω₀ '' S)) (2 * psiPrimitive φ 1 + 1) + 2)

/-- Unfolding identity for `coulombDiamBound`. -/
theorem coulombDiamBound_def (φ ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) :
    coulombDiamBound φ ρ₀ η v =
      2 + max
        (Real.sqrt ((Metric.diam (densityMeasure ρ₀).support - 2) ^ 2 +
          Metric.diam (auxOmega φ (densityMeasure ρ₀) η v 0 '' (densityMeasure ρ₀).support) ^ 2))
        (max (Metric.diam (auxOmega φ (densityMeasure ρ₀) η v 0 '' (densityMeasure ρ₀).support))
          (2 * psiPrimitive φ 1 + 1) + 2) := by
  rfl

/-- `coulombDiamBound` is bounded below by `2`. -/
theorem two_le_coulombDiamBound (φ ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) :
    2 ≤ coulombDiamBound φ ρ₀ η v := by
  rw [coulombDiamBound_def]
  have h1 : 0 ≤ Real.sqrt ((Metric.diam (densityMeasure ρ₀).support - 2) ^ 2 +
      Metric.diam (auxOmega φ (densityMeasure ρ₀) η v 0 '' (densityMeasure ρ₀).support) ^ 2) :=
    Real.sqrt_nonneg _
  linarith [le_max_left
    (Real.sqrt ((Metric.diam (densityMeasure ρ₀).support - 2) ^ 2 +
      Metric.diam (auxOmega φ (densityMeasure ρ₀) η v 0 '' (densityMeasure ρ₀).support) ^ 2))
    (max (Metric.diam (auxOmega φ (densityMeasure ρ₀) η v 0 '' (densityMeasure ρ₀).support))
      (2 * psiPrimitive φ 1 + 1) + 2)]

/-- `coulombDiamBound` is strictly positive. -/
theorem coulombDiamBound_pos (φ ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) :
    0 < coulombDiamBound φ ρ₀ η v :=
  lt_of_lt_of_le two_pos (two_le_coulombDiamBound φ ρ₀ η v)

/-- Eulerian initial-data support-diameter bound `D̄`, depending only on `(φ, ρ₀, u₀)`. -/
noncomputable def coulombDiamBoundEulerian (φ ρ₀ u₀ : ℝ → ℝ) : ℝ :=
  coulombDiamBound φ ρ₀ (fun _ x ↦ x) (fun _ x ↦ u₀ x)

/-- Unfolding identity for `coulombDiamBoundEulerian`. -/
theorem coulombDiamBoundEulerian_def (φ ρ₀ u₀ : ℝ → ℝ) :
    coulombDiamBoundEulerian φ ρ₀ u₀ =
      coulombDiamBound φ ρ₀ (fun _ x ↦ x) (fun _ x ↦ u₀ x) := by
  rfl

/-- `coulombDiamBound` agrees with `coulombDiamBoundEulerian` whenever `η 0 = id` and
`v 0 = u₀`. -/
theorem coulombDiamBound_eq_eulerian (φ ρ₀ u₀ : ℝ → ℝ) {η v : ℝ → ℝ → ℝ}
    (hη0 : ∀ x, η 0 x = x) (hv0 : ∀ x, v 0 x = u₀ x) :
    coulombDiamBound φ ρ₀ η v = coulombDiamBoundEulerian φ ρ₀ u₀ := by
  have hω : auxOmega φ (densityMeasure ρ₀) η v 0 =
      auxOmega φ (densityMeasure ρ₀) (fun _ x ↦ x) (fun _ x ↦ u₀ x) 0 := by
    ext x; simp only [auxOmega_apply, hη0, hv0]
  simp only [coulombDiamBoundEulerian, coulombDiamBound, hω]

/-- `coulombDiamBoundEulerian` is bounded below by `2`. -/
theorem two_le_coulombDiamBoundEulerian (φ ρ₀ u₀ : ℝ → ℝ) :
    2 ≤ coulombDiamBoundEulerian φ ρ₀ u₀ :=
  two_le_coulombDiamBound φ ρ₀ _ _

/-! ### Internal continuity, measurability, and integration helpers -/

private lemma ae_mem_support' {μ : Measure ℝ} : ∀ᵐ x ∂μ, x ∈ μ.support :=
  Measure.support_mem_ae

private lemma integrable_of_continuous_compactSupport' {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {f : ℝ → ℝ} (hS : IsCompact μ₀.support) (hf : Continuous f) : Integrable f μ₀ := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const (max M 0)) hf.aestronglyMeasurable
    (ae_mem_support'.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))

private lemma memLp_two_of_continuous_compactSupport {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {f : ℝ → ℝ} (hS : IsCompact μ₀.support) (hf : Continuous f) : MemLp f 2 μ₀ := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable (max M 0)
    (ae_mem_support'.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))

private lemma prod_integrable_of_continuous_compactSupport {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {K : ℝ → ℝ → ℝ} (hS : IsCompact μ₀.support) (hK : Continuous (Function.uncurry K)) :
    Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
  obtain ⟨M, hM⟩ := (hS.prod hS).exists_bound_of_continuousOn hK.continuousOn
  refine Integrable.mono' (integrable_const (max M 0)) hK.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_support' (μ := μ₀)),
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_support' (μ := μ₀))] with p hx hy
  exact (hM p ⟨hx, hy⟩).trans (le_max_left _ _)

private lemma integrable_swap_prod {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀] {K : ℝ → ℝ → ℝ}
    (hK : Integrable (Function.uncurry K) (μ₀.prod μ₀)) :
    Integrable (Function.uncurry fun x y ↦ K y x) (μ₀.prod μ₀) :=
  (Measure.measurePreserving_swap (μ := μ₀) (ν := μ₀)).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding |>.2 hK

private lemma integral_symm_double {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀] {K : ℝ → ℝ → ℝ}
    (hK : Integrable (Function.uncurry K) (μ₀.prod μ₀)) :
    2 * ∫ x, ∫ y, K x y ∂μ₀ ∂μ₀ = ∫ x, ∫ y, (K x y + K y x) ∂μ₀ ∂μ₀ := by
  have hK' : Integrable (Function.uncurry fun x y ↦ K y x) (μ₀.prod μ₀) := integrable_swap_prod hK
  have hadd : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 + K p.2 p.1) (μ₀.prod μ₀) := hK.add hK'
  have hswap : ∫ x, ∫ y, K y x ∂μ₀ ∂μ₀ = ∫ x, ∫ y, K x y ∂μ₀ ∂μ₀ := integral_integral_swap hK'
  have h1 := integral_prod (fun p : ℝ × ℝ ↦ K p.1 p.2 + K p.2 p.1) hadd
  have h2 := integral_add hK hK'
  rw [integral_prod _ hK, integral_prod _ hK'] at h2
  dsimp only [Function.uncurry] at h1 h2
  rw [hswap] at h2
  linarith

private lemma sq_integral_le_integral_sq {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {f : ℝ → ℝ}
    (hf : MemLp f 2 μ₀) : (∫ x, f x ∂μ₀) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ₀ := by
  have hid := integral_norm_sq_eq_half_double_integral_add_norm_integral_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at hid
  have hnn : 0 ≤ ∫ x, ∫ y, (f x - f y) ^ 2 ∂μ₀ ∂μ₀ :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  have h := (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  simpa [Function.comp_def, mul_one] using h

private lemma measurable_real_sign' : Measurable (Real.sign : ℝ → ℝ) := by
  have heq : (Real.sign : ℝ → ℝ) = fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
    ext x; rcases lt_trichotomy x 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h, not_lt.2 h.le]
    · simp
    · simp [Real.sign_of_pos h, h]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma abs_real_sign_le_one' (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h]
  · simp
  · simp [Real.sign_of_pos h]

private lemma measurable_phi_abs' {φ : ℝ → ℝ} (hφ : IsCommWeight φ) :
    Measurable fun r : ℝ ↦ φ |r| := by
  have hφ' := (isCommWeight_iff φ).1 hφ
  refine measurable_of_Iio fun c ↦ ?_
  have hpos_m : MeasurableSet {r : ℝ | 0 < r ∧ φ r < c} :=
    Set.OrdConnected.measurableSet ⟨fun x hx _ _ z hz ↦
      ⟨hx.1.trans_le hz.1, (hφ'.2 hx.1 (hx.1.trans_le hz.1) hz.1).trans_lt hx.2⟩⟩
  have hneg_m : MeasurableSet (Neg.neg ⁻¹' {r : ℝ | 0 < r ∧ φ r < c}) := measurable_neg hpos_m
  have h0_m : MeasurableSet (if φ 0 < c then ({0} : Set ℝ) else ∅) := by split_ifs <;> simp
  have heq : (fun r : ℝ ↦ φ |r|) ⁻¹' Set.Iio c =
      ({r : ℝ | 0 < r ∧ φ r < c} ∪ Neg.neg ⁻¹' {r : ℝ | 0 < r ∧ φ r < c}) ∪
        (if φ 0 < c then ({0} : Set ℝ) else ∅) := by
    ext r; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_trichotomy r 0 with h | rfl | h
    · have h0 : r ≠ 0 := h.ne
      rw [abs_of_neg h]; split_ifs <;> simp [h, h0, not_lt.2 h.le]
    · split_ifs with hc <;> simp [hc]
    · have h0 : r ≠ 0 := h.ne'
      rw [abs_of_pos h]; split_ifs <;> simp [h, h0, not_lt.2 h.le]
  rw [heq]; exact (hpos_m.union hneg_m).union h0_m

private lemma integrableOn_phi_abs_Icc' {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (R : ℝ) :
    IntegrableOn (fun r : ℝ ↦ φ |r|) (Set.Icc (-R) R) volume := by
  have hφ' := (isCommWeight1D_iff φ).1 hφ
  by_cases hR : 0 < R
  · have hpos : IntegrableOn (fun r : ℝ ↦ φ |r|) (Set.Icc 0 R) volume := by
      have hi : IntegrableOn φ (Set.Icc 0 R) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact (hφ'.2 R hR).1
      exact hi.congr_fun (fun r hr ↦ by rw [abs_of_nonneg hr.1]) measurableSet_Icc
    have hneg : IntegrableOn (fun r : ℝ ↦ φ |r|) (Set.Icc (-R) 0) volume := by
      have hpre : Neg.neg ⁻¹' Set.Icc (0 : ℝ) R = Set.Icc (-R) 0 := by
        ext r; simp only [Set.mem_preimage, Set.mem_Icc]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hi : IntegrableOn (fun r : ℝ ↦ φ |-r|) (Set.Icc (-R) 0) volume := by
        rw [← hpre]
        exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hpos
      exact hi.congr_fun (fun r _ ↦ by dsimp only; rw [abs_neg]) measurableSet_Icc
    rw [← Set.Icc_union_Icc_eq_Icc (by linarith : -R ≤ 0) hR.le]; exact hneg.union hpos
  · push Not at hR
    have h0 : volume (Set.Icc (-R) R) = 0 :=
      measure_mono_null (fun r hr ↦ by simp only [Set.mem_singleton_iff]; linarith [hr.1, hr.2])
        (measure_singleton 0)
    rw [IntegrableOn, Measure.restrict_eq_zero.2 h0]; exact integrable_zero_measure

private lemma continuous_integral_of_continuous_compactSupport {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X] {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hS : IsCompact μ₀.support) {F : X → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x ↦ ∫ y, F x y ∂μ₀ := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x₀
  obtain ⟨M, hM⟩ := (hK_comp.prod hS).exists_bound_of_continuousOn hF.continuousOn
  have hc : ContinuousOn (fun x ↦ ∫ y, F x y ∂μ₀) K :=
    continuousOn_of_dominated (bound := fun _ ↦ max M 0)
      (fun x _ ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x hx ↦ ae_mem_support'.mono fun y hy ↦ (hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _))
      (integrable_const _)
      (.of_forall fun y ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
  exact hc.continuousAt hK_mem

private lemma continuous_uncurry_tildeEta {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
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

private lemma continuous_uncurry_tildeOmega {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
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
  exact h.v_cont.add (continuous_integral_of_continuous_compactSupport hS_comp hF_c)

private lemma integral_coulombQuadDeriv_eq {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ y, coulombQuadDeriv (η t x - η t y) ∂(densityMeasure ρ₀) =
      tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η t x := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hη_int : Integrable (η t) μ₀ := integrable_of_continuous_compactSupport' hS_comp
    (h.eta_cont.comp (continuous_const.prodMk continuous_id))
  have hdiff_int : Integrable (fun y ↦ η t x - η t y) μ₀ := (integrable_const _).sub hη_int
  have hsgn_eq : ∀ y, Real.sign (η t x - η t y) = Real.sign (x - y) := fun y ↦ by
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · rw [Real.sign_of_pos (sub_pos.2 (h.strictMono_eta ht hlt)),
        Real.sign_of_pos (sub_pos.2 hlt)]
    · simp
    · rw [Real.sign_of_neg (sub_neg.2 (h.strictMono_eta ht hgt)),
        Real.sign_of_neg (sub_neg.2 hgt)]
  have hsgn_int : Integrable (fun y ↦ Real.sign (x - y)) μ₀ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_real_sign'.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact abs_real_sign_le_one' _)
  rw [show (fun y ↦ coulombQuadDeriv (η t x - η t y)) =
      fun y ↦ (η t x - η t y) - Real.sign (x - y) from
        funext fun y ↦ by rw [coulombQuadDeriv_apply, hsgn_eq y],
    integral_sub hdiff_int hsgn_int,
    integral_sub (integrable_const _) hη_int, integral_const, probReal_univ, one_smul,
    h.centerOfMass_linear hcomp hφ coulombQuadDeriv_neg locallyIntegrable_coulombQuadDeriv t ht,
    integral_sign_sub_eq_etaRef, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]
  ring

private lemma integral_tildeOmegaCoulomb_eq_asympVelocity {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW'_odd : ∀ r, W' (-r) = -W' r) (hW'_loc : LocallyIntegrable W' volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, tildeOmegaCoulomb φ (densityMeasure ρ₀) η v t x ∂(densityMeasure ρ₀) =
      asympVelocity (densityMeasure ρ₀) (v 0) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have hη_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hv_c : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
  let K : ℝ → ℝ → ℝ := fun x y ↦
    psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)
  have hK_int : Integrable (Function.uncurry K) (μ₀.prod μ₀) :=
    prod_integrable_of_continuous_compactSupport hS_comp
      ((hΨ_c.comp ((hη_c.comp continuous_fst).sub (hη_c.comp continuous_snd))).sub
        (hΨ_c.comp ((etaRef_continuous.comp continuous_fst).sub
          (etaRef_continuous.comp continuous_snd))))
  have hK_zero : ∫ x, ∫ y, K x y ∂μ₀ ∂μ₀ = 0 := by
    have hsym := integral_symm_double hK_int
    have h0 : ∀ x y, K x y + K y x = 0 := fun x y ↦ by
      dsimp only [K]
      rw [show η t y - η t x = -(η t x - η t y) by ring,
        show etaRef μ₀ y - etaRef μ₀ x = -(etaRef μ₀ x - etaRef μ₀ y) by ring,
        psiPrimitive_neg, psiPrimitive_neg]; ring
    simp_rw [h0, integral_zero] at hsym; linarith
  have hv_int : Integrable (v t) μ₀ := integrable_of_continuous_compactSupport' hS_comp hv_c
  have hI_int : Integrable (fun x ↦ ∫ y, K x y ∂μ₀) μ₀ := hK_int.integral_prod_left
  have hsplit : (fun x ↦ tildeOmegaCoulomb φ μ₀ η v t x) = fun x ↦ v t x + ∫ y, K x y ∂μ₀ := by
    ext x; simp only [tildeOmegaCoulomb_apply, K]
  rw [hsplit, integral_add hv_int hI_int, hK_zero, add_zero,
    h.momentum_conserved hcomp hφ hW'_odd hW'_loc t ht]

private lemma lagrangian_double_sq_eq_two_single {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {f : ℝ → ℝ} {c : ℝ} (hf : MemLp f 2 μ₀) (hmean : ∫ x, f x ∂μ₀ = c) :
    ∫ x, ∫ y, (f x - f y) ^ 2 ∂μ₀ ∂μ₀ = 2 * ∫ x, (f x - c) ^ 2 ∂μ₀ := by
  have hsub : MemLp (fun x ↦ f x - c) 2 μ₀ := hf.sub (memLp_const c)
  have h0 : ∫ x, (f x - c) ∂μ₀ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hid := integral_norm_sq_eq_half_double_integral_add_norm_integral_sq hsub
  rw [h0, norm_zero, zero_pow two_ne_zero, add_zero] at hid
  simp only [Real.norm_eq_abs, sq_abs, sub_sub_sub_cancel_right] at hid
  linarith

private lemma bound_on_compact_slice {S : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hS : IsCompact S) {a b : ℝ} :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, ∀ x ∈ S, |f t x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M₀ 0, le_max_right _ _, fun t ht x hx ↦
    (by simpa [Real.norm_eq_abs] using hM₀ (t, x) ⟨ht, hx⟩ : |f t x| ≤ M₀).trans
      (le_max_left _ _)⟩

private lemma compact_bounds_1D {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ A > 0, ∃ Mρ ≥ 0, ∃ Mv ≥ 0, ∃ R ≥ 0, ∃ c₀ > 0,
      (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A ∧ (∀ y, ρ₀ y ≤ Mρ) ∧
      (∀ t ∈ Set.Icc a b, ∀ y ∈ (densityMeasure ρ₀).support, |v t y| ≤ Mv) ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ (densityMeasure ρ₀).support,
        ∀ y ∈ (densityMeasure ρ₀).support, |η t x - η t y| ≤ R) ∧
      (∀ t ∈ Set.Icc a b, ∀ y ∈ Set.Icc (-A) A, c₀ ≤ deriv (η t) y) := by
  have hS := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  obtain ⟨Mρ0, hMρ0⟩ := hS.exists_bound_of_continuousOn h.rho0_cont.continuousOn
  have hρ_le : ∀ y, ρ₀ y ≤ max Mρ0 0 := fun y ↦ by
    by_cases hy : y ∈ (densityMeasure ρ₀).support
    · exact (le_abs_self _).trans
        ((by simpa [Real.norm_eq_abs] using hMρ0 y hy : |ρ₀ y| ≤ Mρ0).trans (le_max_left _ _))
    · have h0 : ρ₀ y = 0 := by_contra fun hne ↦ hy (by
        rw [densityMeasure_support_eq_closure h.rho0_nonneg h.rho0_cont]
        exact subset_closure (lt_of_le_of_ne (h.rho0_nonneg y) (Ne.symm hne)))
      rw [h0]; exact le_max_right _ _
  obtain ⟨A₀, hA₀⟩ := hS.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max A₀ 0 + 1
  have hA_pos : 0 < A := by positivity
  have hS_sub : (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A := fun y hy ↦
    abs_le.1 ((by simpa [Metric.mem_closedBall, Real.dist_eq] using hA₀ hy : |y| ≤ A₀).trans
      (by linarith [le_max_left A₀ 0]))
  obtain ⟨Mv, hMv_nn, hMv⟩ := bound_on_compact_slice h.v_cont hS (a := a) (b := b)
  obtain ⟨Mη, hMη_nn, hMη⟩ := bound_on_compact_slice h.eta_cont hS (a := a) (b := b)
  obtain ⟨ηx, hηx_c, hηx_pos, hηx_d⟩ := h.eta_deriv_x
  obtain ⟨⟨t₀, y₀⟩, ⟨ht₀, _⟩, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (⟨(a, 0), ⟨le_rfl, hab⟩, ⟨neg_nonpos.2 hA_pos.le, hA_pos.le⟩⟩ :
      (Set.Icc a b ×ˢ Set.Icc (-A) A).Nonempty) hηx_c.continuousOn
  refine ⟨A, hA_pos, max Mρ0 0, le_max_right _ _, Mv, hMv_nn, 2 * Mη, by positivity,
    ηx t₀ y₀, hηx_pos t₀ (ha.trans ht₀.1) y₀, hS_sub, hρ_le, hMv,
    fun t ht x hx y hy ↦ (abs_sub _ _).trans (by linarith [hMη t ht x hx, hMη t ht y hy]),
    fun t ht y hy ↦ by
      rw [(hηx_d t (ha.trans ht.1) y).deriv]
      exact hmin (show (t, y) ∈ Set.Icc a b ×ˢ Set.Icc (-A) A from ⟨ht, hy⟩)⟩

private lemma pullback_lintegral_phi_abs {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t x A Mρ R c₀ : ℝ} (ht : 0 ≤ t)
    (hS_sub : (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A)
    (hMρ : ∀ y, ρ₀ y ≤ Mρ) (hMρ_nn : 0 ≤ Mρ) (hc₀ : 0 < c₀)
    (hR : ∀ y ∈ (densityMeasure ρ₀).support, |η t x - η t y| ≤ R)
    (hderiv_ge : ∀ y ∈ Set.Icc (-A) A, c₀ ≤ deriv (η t) y) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ y, ψ (η t x - η t y) ∂(densityMeasure ρ₀) ≤
      ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ψ w := by
  set S : Set ℝ := (densityMeasure ρ₀).support
  have hS_m : MeasurableSet S := Measure.isClosed_support.measurableSet
  obtain ⟨_, _, _, hηx_d⟩ := h.eta_deriv_x
  set f : ℝ → ℝ := fun y ↦ η t x - η t y
  set f' : ℝ → ℝ := fun y ↦ -deriv (η t) y
  have hf_m : Measurable f :=
    (continuous_const.sub (h.eta_cont.comp (continuous_const.prodMk continuous_id))).measurable
  have hf_d : ∀ y ∈ S, HasDerivWithinAt f (f' y) S y := fun y _ ↦
    let hd := hηx_d t ht y; ((hd.deriv ▸ hd).const_sub (η t x)).hasDerivWithinAt
  have hf_inj : Set.InjOn f S := fun _ _ _ _ heq ↦
    (h.strictMono_eta ht).injective (by dsimp only [f] at heq; linarith)
  have hf_img : f '' S ⊆ Set.Icc (-R) R := by rintro _ ⟨y, hy, rfl⟩; exact abs_le.1 (hR y hy)
  have hf'_ge : ∀ y ∈ S, c₀ ≤ |f' y| := fun y hy ↦ by
    dsimp only [f']
    rw [abs_neg, abs_of_pos (hc₀.trans_le (hderiv_ge y (hS_sub hy)))]
    exact hderiv_ge y (hS_sub hy)
  calc ∫⁻ y, ψ (f y) ∂(densityMeasure ρ₀)
      = ∫⁻ y in S, ψ (f y) ∂(densityMeasure ρ₀) := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_support' (μ := densityMeasure ρ₀))]
    _ = ∫⁻ y in S, ENNReal.ofReal (ρ₀ y) * ψ (f y) := by
        rw [densityMeasure_def, restrict_withDensity hS_m,
          lintegral_withDensity_eq_lintegral_mul₀
            h.rho0_cont.measurable.ennreal_ofReal.aemeasurable
            (g := fun y ↦ ψ (f y)) (hψ.comp hf_m).aemeasurable]; rfl
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (Mρ / c₀) * (ENNReal.ofReal |f' y| * ψ (f y)) := by
        refine setLIntegral_mono_ae' hS_m (.of_forall fun y hy ↦ ?_)
        have hle : ρ₀ y ≤ (Mρ / c₀) * |f' y| := calc
          ρ₀ y ≤ Mρ := hMρ y
          _ = (Mρ / c₀) * c₀ := by field_simp
          _ ≤ (Mρ / c₀) * |f' y| := mul_le_mul_of_nonneg_left (hf'_ge y hy) (by positivity)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr
    _ = ENNReal.ofReal (Mρ / c₀) * ∫⁻ y in S, ENNReal.ofReal |f' y| * ψ (f y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in f '' S, ψ w := by
        rw [← lintegral_image_eq_lintegral_abs_deriv_mul hS_m hf_d hf_inj ψ]
    _ ≤ ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ψ w := by gcongr

/-! ### Uniform-in-time diameter bound for 1D Coulomb--quadratic flow -/

/-- Uniform-in-time support-diameter bound for 1D Coulomb--quadratic Lagrangian solutions
(Proposition 3.1(ii)). -/
theorem diam_eta_le_coulombDiamBound {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) :
    ∀ t ≥ 0, Metric.diam (η t '' (densityMeasure ρ₀).support) ≤ coulombDiamBound φ ρ₀ η v := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  set S : Set ℝ := μ₀.support
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hS_ne : S.Nonempty := nonempty_support_densityMeasure h.rho0_nonneg h.rho0_mass
  let a : ℝ := sInf S; let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  have hb_mem : b ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
  have hab : a ≤ b := csInf_le_csSup hS_ne hS_comp.bddBelow hS_comp.bddAbove
  have hdiam_eq : ∀ t ≥ 0, Metric.diam (η t '' S) = η t b - η t a := fun t ht ↦ by
    have hη_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hmono : StrictMono (η t) := h.strictMono_eta ht
    refine le_antisymm
        (Metric.diam_le_of_forall_dist_le (sub_nonneg.2 (hmono.monotone hab)) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [Real.dist_eq, abs_le]
      have hxa := hmono.monotone (csInf_le hS_comp.bddBelow hx)
      have hxb := hmono.monotone (le_csSup hS_comp.bddAbove hx)
      have hya := hmono.monotone (csInf_le hS_comp.bddBelow hy)
      have hyb := hmono.monotone (le_csSup hS_comp.bddAbove hy)
      exact ⟨by linarith, by linarith⟩
    · have hdist := Metric.dist_le_diam_of_mem (hS_comp.image hη_c).isBounded
        ⟨b, hb_mem, rfl⟩ ⟨a, ha_mem, rfl⟩
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono.monotone hab))] at hdist
  set X : ℝ → ℝ := fun t ↦ η t b - η t a
  set Y : ℝ → ℝ := fun t ↦ auxOmega φ μ₀ η v t b - auxOmega φ μ₀ η v t a
  set f : ℝ → ℝ := fun r ↦ 2 * psiPrimitive φ (r / 2)
  have hf_mono : MonotoneOn f (Ici 0) := fun _ _ _ _ hle ↦
    mul_le_mul_of_nonneg_left (psiPrimitive_mono hφ (by linarith)) (by norm_num)
  have hf_nn : ∀ r ≥ 0, 0 ≤ f r := fun r hr ↦
    mul_nonneg (by norm_num) (psiPrimitive_nonneg hφ (by linarith))
  have hX_nn : ∀ t ≥ 0, 0 ≤ X t := fun t ht ↦ sub_nonneg.2 ((h.strictMono_eta ht).monotone hab)
  have hX_deriv : ∀ t ≥ 0, HasDerivAt X (v t b - v t a) t := fun t ht ↦
    (h.hasDerivAt_eta t ht b).fun_sub (h.hasDerivAt_eta t ht a)
  have hY_deriv : ∀ t > 0, HasDerivAt Y (-(X t - 2)) t := fun t ht ↦ by
    have hdsub := (h.hasDerivAt_auxOmega hcomp hφ ht hb_mem).fun_sub
      (h.hasDerivAt_auxOmega hcomp hφ ht ha_mem)
    rw [integral_coulombQuadDeriv_eq h hcomp hφ ht.le b,
      integral_coulombQuadDeriv_eq h hcomp hφ ht.le a] at hdsub
    convert hdsub using 1
    simp only [X, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]
    rw [etaRef_eq_one_of_ge hS_comp le_rfl, etaRef_eq_neg_one_of_le hS_comp le_rfl]; ring
  have hX_diff_bounds : ∀ t ≥ 0, Y t - f (X t) ≤ v t b - v t a ∧ v t b - v t a ≤ Y t :=
    fun t ht ↦ by
      have hΨ_c := psiPrimitive_continuous hφ
      have hη_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
      have hib : Integrable (fun y ↦ psiPrimitive φ (η t b - η t y)) μ₀ :=
        integrable_of_continuous_compactSupport' hS_comp (hΨ_c.comp (continuous_const.sub hη_c))
      have hia : Integrable (fun y ↦ psiPrimitive φ (η t a - η t y)) μ₀ :=
        integrable_of_continuous_compactSupport' hS_comp (hΨ_c.comp (continuous_const.sub hη_c))
      have hY_eq : Y t - (v t b - v t a) =
          ∫ y, (psiPrimitive φ (η t b - η t y) - psiPrimitive φ (η t a - η t y)) ∂μ₀ := by
        dsimp only [Y]; simp only [auxOmega_apply]; rw [integral_sub hib hia]; ring
      have hlb_int : 0 ≤ ∫ y, (psiPrimitive φ (η t b - η t y) -
          psiPrimitive φ (η t a - η t y)) ∂μ₀ :=
        integral_nonneg fun y ↦ sub_nonneg.2
          (psiPrimitive_mono hφ (sub_le_sub_right ((h.strictMono_eta ht).monotone hab) _))
      have hub_int : ∫ y, (psiPrimitive φ (η t b - η t y) -
          psiPrimitive φ (η t a - η t y)) ∂μ₀ ≤ f (X t) := by
        calc ∫ y, (psiPrimitive φ (η t b - η t y) - psiPrimitive φ (η t a - η t y)) ∂μ₀
            ≤ ∫ _, f (X t) ∂μ₀ :=
              integral_mono (hib.sub hia) (integrable_const _) fun y ↦ by
                have hle : η t a - η t y ≤ η t b - η t y :=
                  sub_le_sub_right ((h.strictMono_eta ht).monotone hab) _
                simpa [f, X, sub_sub_sub_cancel_right] using psiPrimitive_sub_le hφ hle
          _ = f (X t) := by rw [integral_const, probReal_univ, one_smul]
      exact ⟨by linarith, by linarith⟩
  have hY0_le : |Y 0| ≤ Metric.diam (auxOmega φ μ₀ η v 0 '' S) := by
    have hω0_c : Continuous (auxOmega φ μ₀ η v 0) := by
      have hΨ_c := psiPrimitive_continuous hφ
      have hv0_c : Continuous (v 0) := h.v_cont.comp (continuous_const.prodMk continuous_id)
      have hη0_c : Continuous (η 0) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
      rw [show auxOmega φ μ₀ η v 0 = fun x ↦ v 0 x + ∫ y, psiPrimitive φ (η 0 x - η 0 y) ∂μ₀ from
        funext fun x ↦ auxOmega_apply _ _ _ _ 0 x]
      exact hv0_c.add (continuous_integral_of_continuous_compactSupport hS_comp
        (hΨ_c.comp ((hη0_c.comp continuous_fst).sub (hη0_c.comp continuous_snd))))
    simpa [Y, Real.dist_eq] using Metric.dist_le_diam_of_mem (hS_comp.image hω0_c).isBounded
      ⟨b, hb_mem, rfl⟩ ⟨a, ha_mem, rfl⟩
  have hX0_eq : X 0 = Metric.diam S := by
    have h0 := hdiam_eq 0 le_rfl
    rw [show η 0 '' S = S by ext z; simp [h.eta_zero]] at h0; exact h0.symm
  intro t ht
  rw [hdiam_eq t ht, coulombDiamBound_def]
  have hshift : ∀ ε > 0, X (ε + t) ≤ 2 + max (Real.sqrt ((X ε - 2) ^ 2 + Y ε ^ 2))
      (max (Y ε) (f 2 + 1) + 2 ^ 2 / 2) := fun ε hε ↦ by
    simpa [add_zero] using lem_aux_flock (r := 2) (f := f)
      (X := fun s ↦ X (ε + s)) (Y := fun s ↦ Y (ε + s))
      (X' := fun s ↦ v (ε + s) b - v (ε + s) a) (Y' := fun s ↦ -(X (ε + s) - 2))
      two_pos hf_mono hf_nn (fun s hs ↦ hX_nn (ε + s) (by linarith))
      (fun s hs ↦ by simpa [Function.comp_def, mul_one] using
        (hX_deriv (ε + s) (by linarith)).comp s ((hasDerivAt_id s).const_add ε))
      (fun s hs ↦ by simpa [Function.comp_def, mul_one] using
        (hY_deriv (ε + s) (by linarith)).comp s ((hasDerivAt_id s).const_add ε))
      (fun s hs ↦ (hX_diff_bounds (ε + s) (by linarith)).1)
      (fun s hs ↦ (hX_diff_bounds (ε + s) (by linarith)).2) (fun _ _ ↦ rfl) t ht
  have hX_cont : Continuous X :=
    (h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
      (h.eta_cont.comp (continuous_id.prodMk continuous_const))
  have hY_contOn : ContinuousOn Y (Ici 0) :=
    (h.continuousOn_auxOmega hcomp hφ hb_mem).sub (h.continuousOn_auxOmega hcomp hφ ha_mem)
  have h_tendsto_lhs : Tendsto (fun ε ↦ X (ε + t)) (𝓝[>] 0) (𝓝 (X t)) := by
    have hc : Continuous fun ε : ℝ ↦ X (ε + t) :=
      hX_cont.comp (continuous_id.add continuous_const)
    simpa [zero_add] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h_tendsto_X0 : Tendsto X (𝓝[>] 0) (𝓝 (X 0)) :=
    hX_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_tendsto_Y0 : Tendsto Y (𝓝[>] 0) (𝓝 (Y 0)) :=
    (hY_contOn 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hbound0 : X t ≤ 2 + max (Real.sqrt ((X 0 - 2) ^ 2 + Y 0 ^ 2))
      (max (Y 0) (f 2 + 1) + 2 ^ 2 / 2) :=
    le_of_tendsto_of_tendsto h_tendsto_lhs (tendsto_const_nhds.add (Tendsto.max
      (((h_tendsto_X0.sub tendsto_const_nhds).pow 2).add (h_tendsto_Y0.pow 2)).sqrt
      ((h_tendsto_Y0.max tendsto_const_nhds).add tendsto_const_nhds)))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ hshift ε hε)
  have hY0_sq : Y 0 ^ 2 ≤ Metric.diam (auxOmega φ μ₀ η v 0 '' S) ^ 2 := by
    rw [← sq_abs (Y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hY0_le 2
  have hY0_le' : Y 0 ≤ Metric.diam (auxOmega φ μ₀ η v 0 '' S) := (le_abs_self _).trans hY0_le
  rw [hX0_eq, show f 2 = 2 * psiPrimitive φ 1 by simp [f],
    show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] at hbound0
  exact hbound0.trans (by gcongr)

/-! ### Lemma 5.1: `L²` dissipation inequalities for `(η̃, ω̃, v)` -/

/-- Lemma 5.1: fundamental `L²` dissipation inequalities for the 1D
Coulomb--quadratic perturbation variables `(η̃, ω̃, v)`.
On `[0, ∞)`, both `t ↦ (1/2)(X(t) + Y(t))` and `t ↦ (1/2)(X(t) + Z(t))` are continuous,
differentiable on `(0, ∞)` with explicit dissipation rates bounded above by `-ψ_m X(t)` and
`-ψ_m Z(t)` respectively (and the exact alignment-dissipation identity `(5.5)` holds for
`(1/2)(X(t) + Z(t))`). -/
theorem lem_aux_energy {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {ψ_m : ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m ≤ φ r) :
    let μ₀ := densityMeasure ρ₀
    let tEta := tildeEtaCoulomb μ₀ (v 0) η
    let tOmega := tildeOmegaCoulomb φ μ₀ η v
    let X := fun t ↦ ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀
    let Y := fun t ↦ ∫ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ∂μ₀
    let Z := fun t ↦ ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀
    ContinuousOn (fun t ↦ (X t + Y t) / 2) (Ici 0) ∧
    ContinuousOn (fun t ↦ (X t + Z t) / 2) (Ici 0) ∧
    (∀ t > 0, ∃ D₁ : ℝ, HasDerivAt (fun s ↦ (X s + Y s) / 2) D₁ t ∧ D₁ ≤ -ψ_m * X t) ∧
    (∀ t > 0,
      HasDerivAt (fun s ↦ (X s + Z s) / 2)
        (-(∫ x, ∫ y, φ |η t x - η t y| * (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀)) t ∧
      -(∫ x, ∫ y, φ |η t x - η t y| * (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀) ≤ -ψ_m * Z t) := by
  dsimp only
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set tOmega := tildeOmegaCoulomb φ μ₀ η v
  set u_inf : ℝ := asympVelocity μ₀ (v 0); set Dbar : ℝ := coulombDiamBound φ ρ₀ η v
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hφw : IsCommWeight φ := ((isCommWeight1D_iff φ).1 hφ).1
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have htEta_c : Continuous (Function.uncurry tEta) := continuous_uncurry_tildeEta h
  have htOmega_c : Continuous (Function.uncurry tOmega) :=
    continuous_uncurry_tildeOmega h hcomp hφ
  have hDbar_ge2 : 2 ≤ Dbar := two_le_coulombDiamBound φ ρ₀ η v
  have hDbar_pos : 0 < Dbar := coulombDiamBound_pos φ ρ₀ η v
  have hdiam_le : ∀ t ≥ 0, Metric.diam (η t '' S) ≤ Dbar :=
    diam_eta_le_coulombDiamBound h hcomp hφ
  have hXY_eq : ∀ t ≥ 0,
      ((∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀) +
        (∫ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ∂μ₀)) / 2 =
      ∫ x, ((tEta t x) ^ 2 + (tOmega t x - u_inf) ^ 2) ∂μ₀ := fun t ht ↦ by
    have hec : Continuous (tEta t) := htEta_c.comp (continuous_const.prodMk continuous_id)
    have hoc : Continuous (tOmega t) := htOmega_c.comp (continuous_const.prodMk continuous_id)
    have hX1 := lagrangian_double_sq_eq_two_single
      (memLp_two_of_continuous_compactSupport hS_comp hec)
      (h.integral_tildeEtaCoulomb_eq_zero hcomp hφ coulombQuadDeriv_neg
        locallyIntegrable_coulombQuadDeriv ht)
    have hY1 := lagrangian_double_sq_eq_two_single
      (memLp_two_of_continuous_compactSupport hS_comp hoc)
      (integral_tildeOmegaCoulomb_eq_asympVelocity h hcomp hφ coulombQuadDeriv_neg
        locallyIntegrable_coulombQuadDeriv ht)
    have hi1 : Integrable (fun x ↦ (tEta t x) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport' hS_comp (hec.pow 2)
    have hi2 : Integrable (fun x ↦ (tOmega t x - u_inf) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport' hS_comp ((hoc.sub continuous_const).pow 2)
    simp only [sub_zero] at hX1; rw [hX1, hY1, integral_add hi1 hi2]
    change (2 * ∫ x, (tEta t x) ^ 2 ∂μ₀ + 2 * ∫ x, (tOmega t x - u_inf) ^ 2 ∂μ₀) / 2 = _; ring
  have hXZ_eq : ∀ t ≥ 0,
      ((∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀) +
        (∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀)) / 2 =
      ∫ x, ((tEta t x) ^ 2 + (v t x - u_inf) ^ 2) ∂μ₀ := fun t ht ↦ by
    have hec : Continuous (tEta t) := htEta_c.comp (continuous_const.prodMk continuous_id)
    have hvc : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
    have hX1 := lagrangian_double_sq_eq_two_single
      (memLp_two_of_continuous_compactSupport hS_comp hec)
      (h.integral_tildeEtaCoulomb_eq_zero hcomp hφ coulombQuadDeriv_neg
        locallyIntegrable_coulombQuadDeriv ht)
    have hZ1 := lagrangian_double_sq_eq_two_single
      (memLp_two_of_continuous_compactSupport hS_comp hvc)
      (h.momentum_conserved hcomp hφ coulombQuadDeriv_neg locallyIntegrable_coulombQuadDeriv t ht)
    have hi1 : Integrable (fun x ↦ (tEta t x) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport' hS_comp (hec.pow 2)
    have hi2 : Integrable (fun x ↦ (v t x - u_inf) ^ 2) μ₀ :=
      integrable_of_continuous_compactSupport' hS_comp ((hvc.sub continuous_const).pow 2)
    simp only [sub_zero] at hX1; rw [hX1, hZ1, integral_add hi1 hi2]
    change (2 * ∫ x, (tEta t x) ^ 2 ∂μ₀ + 2 * ∫ x, (v t x - u_inf) ^ 2 ∂μ₀) / 2 = _; ring
  refine ⟨(continuous_integral_of_continuous_compactSupport hS_comp
      ((htEta_c.pow 2).add ((htOmega_c.sub continuous_const).pow 2))).continuousOn.congr
      (fun t ht ↦ hXY_eq t ht),
    (continuous_integral_of_continuous_compactSupport hS_comp
      ((htEta_c.pow 2).add ((h.v_cont.sub continuous_const).pow 2))).continuousOn.congr
      (fun t ht ↦ hXZ_eq t ht), ?_, ?_⟩
  · intro t ht
    have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hec : Continuous (tEta t) := htEta_c.comp (continuous_const.prodMk continuous_id)
    have hoc : Continuous (tOmega t) := htOmega_c.comp (continuous_const.prodMk continuous_id)
    let D₁ : ℝ := -(∫ x, ∫ y, (tEta t x - tEta t y) *
      (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)) ∂μ₀ ∂μ₀)
    refine ⟨D₁, ?_, ?_⟩
    · have hcongr : (fun s ↦ ((∫ x, ∫ y, (tEta s x - tEta s y) ^ 2 ∂μ₀ ∂μ₀) +
          (∫ x, ∫ y, (tOmega s x - tOmega s y) ^ 2 ∂μ₀ ∂μ₀)) / 2) =ᶠ[𝓝 t]
          (fun s ↦ ∫ x, ((tEta s x) ^ 2 + (tOmega s x - u_inf) ^ 2) ∂μ₀) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; exact hXY_eq s hs.le
      refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      have hball_sub : Metric.ball t (t / 2) ⊆ Set.Icc (t / 2) (3 * t / 2) := fun s hs ↦ by
        have habs : |s - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        exact ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
      obtain ⟨M1, hM1_nn, hM1⟩ :=
        bound_on_compact_slice htEta_c hS_comp (a := t / 2) (b := 3 * t / 2)
      obtain ⟨M2, hM2_nn, hM2⟩ :=
        bound_on_compact_slice htOmega_c hS_comp (a := t / 2) (b := 3 * t / 2)
      obtain ⟨Mv, hMv_nn, hMv⟩ :=
        bound_on_compact_slice h.v_cont hS_comp (a := t / 2) (b := 3 * t / 2)
      let F : ℝ → ℝ → ℝ := fun s x ↦ (tEta s x) ^ 2 + (tOmega s x - u_inf) ^ 2
      let F' : ℝ → ℝ → ℝ := fun s x ↦ 2 * tEta s x * (v s x - tOmega s x)
      have hF'_c : Continuous (Function.uncurry F') :=
        (continuous_const.mul htEta_c).mul (h.v_cont.sub htOmega_c)
      have hderiv_single : HasDerivAt (fun s ↦ ∫ x, F s x ∂μ₀) (∫ x, F' t x ∂μ₀) t :=
        (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
          (bound := fun _ ↦ 2 * M1 * (Mv + M2)) (Metric.ball_mem_nhds t (half_pos ht))
          (.of_forall fun s ↦ ((htEta_c.comp (continuous_const.prodMk continuous_id)).pow 2 |>.add
            (((htOmega_c.comp
              (continuous_const.prodMk continuous_id)).sub continuous_const).pow 2))
            |>.aestronglyMeasurable)
          (integrable_of_continuous_compactSupport' hS_comp
            ((hec.pow 2).add ((hoc.sub continuous_const).pow 2)))
          (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_mem_support'.mono fun x hx s hs ↦ by
            have hs' := hball_sub hs; dsimp only [F']
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have hmul := mul_le_mul (hM1 s hs' x hx)
              ((abs_sub _ _).trans (add_le_add (hMv s hs' x hx) (hM2 s hs' x hx)))
              (abs_nonneg _) hM1_nn
            linarith)
          (integrable_const _)
          (ae_mem_support'.mono fun x hx s hs ↦ by
            have hs_pos : 0 < s := by linarith [(hball_sub hs).1]
            have hd1 : HasDerivAt (fun u ↦ (tEta u x) ^ 2)
                (2 * tEta s x * (v s x - u_inf)) s := by
              convert (h.hasDerivAt_tildeEtaCoulomb hs_pos.le x).pow 2 using 1; ring
            have hd2 : HasDerivAt (fun u ↦ (tOmega u x - u_inf) ^ 2)
                (2 * (tOmega s x - u_inf) * (-tEta s x)) s := by
              convert ((h.hasDerivAt_tildeOmegaCoulomb hcomp hφ hs_pos hx).sub_const u_inf).pow 2
                using 1; ring
            convert hd1.add hd2 using 1; dsimp only [F']; ring)).2
      let K : ℝ → ℝ → ℝ := fun x y ↦
        tEta t x * (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y))
      have hK_int : Integrable (Function.uncurry K) (μ₀.prod μ₀) :=
        prod_integrable_of_continuous_compactSupport hS_comp
          ((hec.comp continuous_fst).mul
            ((hΨ_c.comp ((hηt_c.comp continuous_fst).sub (hηt_c.comp continuous_snd))).sub
              (hΨ_c.comp ((etaRef_continuous.comp continuous_fst).sub
                (etaRef_continuous.comp continuous_snd)))))
      have hF'_eq : ∀ x, F' t x = -2 * ∫ y, K x y ∂μ₀ := fun x ↦ by
        dsimp only [F', K, tOmega]; rw [tildeOmegaCoulomb_apply, integral_const_mul]; ring
      have hval : ∫ x, F' t x ∂μ₀ = D₁ := by
        simp_rw [hF'_eq]; rw [integral_const_mul]
        have hsym := integral_symm_double hK_int
        have hsum_eq : ∀ x y, K x y + K y x = (tEta t x - tEta t y) *
            (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)) :=
          fun x y ↦ by
            dsimp only [K]
            rw [show η t y - η t x = -(η t x - η t y) by ring,
              show etaRef μ₀ y - etaRef μ₀ x = -(etaRef μ₀ x - etaRef μ₀ y) by ring,
              psiPrimitive_neg, psiPrimitive_neg]; ring
        simp_rw [hsum_eq] at hsym; dsimp only [D₁]; linarith
      rwa [hval] at hderiv_single
    · have hφ_Dbar : ψ_m ≤ φ Dbar := hφ_lb Dbar ⟨hDbar_pos, le_rfl⟩
      let G : ℝ → ℝ → ℝ := fun x y ↦ (tEta t x - tEta t y) *
        (psiPrimitive φ (η t x - η t y) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y))
      let H : ℝ → ℝ → ℝ := fun x y ↦ ψ_m * (tEta t x - tEta t y) ^ 2
      have hG_int : Integrable (Function.uncurry G) (μ₀.prod μ₀) :=
        prod_integrable_of_continuous_compactSupport hS_comp
          (((hec.comp continuous_fst).sub (hec.comp continuous_snd)).mul
            ((hΨ_c.comp ((hηt_c.comp continuous_fst).sub (hηt_c.comp continuous_snd))).sub
              (hΨ_c.comp ((etaRef_continuous.comp continuous_fst).sub
                (etaRef_continuous.comp continuous_snd)))))
      have hH_int : Integrable (Function.uncurry H) (μ₀.prod μ₀) :=
        prod_integrable_of_continuous_compactSupport hS_comp
          (continuous_const.mul (((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2))
      have hle_prod : ∫ p, Function.uncurry H p ∂(μ₀.prod μ₀) ≤
          ∫ p, Function.uncurry G p ∂(μ₀.prod μ₀) := by
        refine integral_mono_ae hH_int hG_int ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_support' (μ := μ₀)),
          Measure.quasiMeasurePreserving_snd.ae (ae_mem_support' (μ := μ₀))] with p hx hy
        have ha_le : |η t p.1 - η t p.2| ≤ Dbar := by
          have hdist := Metric.dist_le_diam_of_mem (hS_comp.image hηt_c).isBounded
            ⟨p.1, hx, rfl⟩ ⟨p.2, hy, rfl⟩
          rw [Real.dist_eq] at hdist; exact hdist.trans (hdiam_le t ht.le)
        have hdiff : (η t p.1 - η t p.2) - (etaRef μ₀ p.1 - etaRef μ₀ p.2) =
            tEta t p.1 - tEta t p.2 := by
          simp only [tEta, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]; ring
        have hcoer := sub_mul_psiPrimitive_sub_ge hφ hDbar_pos ha_le
          ((abs_etaRef_sub_le (μ₀ := μ₀) p.1 p.2).trans hDbar_ge2)
        rw [hdiff] at hcoer; exact (mul_le_mul_of_nonneg_right hφ_Dbar (sq_nonneg _)).trans hcoer
      rw [integral_prod _ hH_int, integral_prod _ hG_int] at hle_prod
      dsimp only [Function.uncurry] at hle_prod
      have hH_pull : ∫ x, ∫ y, H x y ∂μ₀ ∂μ₀ =
          ψ_m * ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀ := by simp_rw [H, integral_const_mul]
      dsimp only [D₁]
      change -(∫ x, ∫ y, G x y ∂μ₀ ∂μ₀) ≤ -ψ_m * ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀
      linarith
  · intro t ht
    have hcongr : (fun s ↦ ((∫ x, ∫ y, (tEta s x - tEta s y) ^ 2 ∂μ₀ ∂μ₀) +
        (∫ x, ∫ y, (v s x - v s y) ^ 2 ∂μ₀ ∂μ₀)) / 2) =ᶠ[𝓝 t]
        (fun s ↦ ∫ x, ((tEta s x) ^ 2 + (v s x - u_inf) ^ 2) ∂μ₀) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact hXZ_eq s hs.le
    have hball_sub : Metric.ball t (t / 2) ⊆ Set.Icc (t / 2) (3 * t / 2) := fun s hs ↦ by
      have habs : |s - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      exact ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
    obtain ⟨A, _, Mρ, hMρ_nn, Mv, _, R, _, c₀, hc₀, hS_sub, hMρ, hMv, hR, hderiv_ge⟩ :=
      compact_bounds_1D h hcomp (a := t / 2) (b := 3 * t / 2) (by positivity) (by linarith)
    have hφ_intR : IntegrableOn (fun w ↦ φ |w|) (Set.Icc (-R) R) volume :=
      integrableOn_phi_abs_Icc' hφ R
    have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hvt_c : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
    have hφ_enorm : ∀ s ∈ Set.Icc (t / 2) (3 * t / 2), ∀ x ∈ S,
        ∫⁻ y, ‖φ |η s x - η s y| * (v s x - v s y)‖ₑ ∂μ₀ ≤
          ENNReal.ofReal (2 * Mv) * (ENNReal.ofReal (Mρ / c₀) *
            ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ) := fun s hs x hx ↦ by
      have hlin := pullback_lintegral_phi_abs h (by linarith [hs.1]) hS_sub hMρ hMρ_nn hc₀
        (hR s hs x hx) (hderiv_ge s hs) (measurable_phi_abs' hφw).eNorm
      calc ∫⁻ y, ‖φ |η s x - η s y| * (v s x - v s y)‖ₑ ∂μ₀
          ≤ ∫⁻ y, ENNReal.ofReal (2 * Mv) * ‖φ |η s x - η s y|‖ₑ ∂μ₀ :=
            lintegral_mono_ae (ae_mem_support'.mono fun y hy ↦ by
              rw [eNorm_mul, mul_comm]
              have hdv : ‖v s x - v s y‖ₑ ≤ ENNReal.ofReal (2 * Mv) := by
                rw [← ofReal_norm, Real.norm_eq_abs]
                exact ENNReal.ofReal_le_ofReal
                  ((abs_sub _ _).trans (by linarith [hMv s hs x hx, hMv s hs y hy]))
              gcongr)
        _ = ENNReal.ofReal (2 * Mv) * ∫⁻ y, ‖φ |η s x - η s y|‖ₑ ∂μ₀ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * Mv) * (ENNReal.ofReal (Mρ / c₀) *
              ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ) := by gcongr
    set Cφ : ℝ := (2 * Mv) * ((Mρ / c₀) * (∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ).toReal)
    have hφ_bd : ∀ s ∈ Set.Icc (t / 2) (3 * t / 2), ∀ x ∈ S,
        |∫ y, φ |η s x - η s y| * (v s x - v s y) ∂μ₀| ≤ Cφ := fun s hs x hx ↦ by
      have h1 := (eNorm_integral_le_lintegral_eNorm _).trans (hφ_enorm s hs x hx)
      rw [← Real.norm_eq_abs, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      refine (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_intR.2)).ne h1).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
    have ht_Icc : t ∈ Set.Icc (t / 2) (3 * t / 2) := ⟨by linarith, by linarith⟩
    let K : ℝ → ℝ → ℝ := fun x y ↦ (v t x - u_inf) * (φ |η t x - η t y| * (v t x - v t y))
    have hK_int : Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry K) (μ₀.prod μ₀) :=
        (((hvt_c.measurable.comp measurable_fst).sub measurable_const).mul
          (((measurable_phi_abs' hφw).comp
            ((hηt_c.measurable.comp measurable_fst).sub
              (hηt_c.measurable.comp measurable_snd))).mul
            ((hvt_c.measurable.comp measurable_fst).sub
              (hvt_c.measurable.comp measurable_snd)))).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
      have hK_inner : ∀ x ∈ S, ∫⁻ y, ‖K x y‖ₑ ∂μ₀ ≤
          ENNReal.ofReal (Mv + |u_inf|) * (ENNReal.ofReal (2 * Mv) *
            (ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ)) := fun x hx ↦ calc
        ∫⁻ y, ‖K x y‖ₑ ∂μ₀
            ≤ ∫⁻ y, ENNReal.ofReal (Mv + |u_inf|) *
                ‖φ |η t x - η t y| * (v t x - v t y)‖ₑ ∂μ₀ := by
              refine lintegral_mono fun y ↦ ?_; dsimp only [K]; rw [eNorm_mul]
              have hvx : ‖v t x - u_inf‖ₑ ≤ ENNReal.ofReal (Mv + |u_inf|) := by
                rw [← ofReal_norm, Real.norm_eq_abs]
                exact ENNReal.ofReal_le_ofReal
                  ((abs_sub _ _).trans (by linarith [hMv t ht_Icc x hx]))
              gcongr
          _ = ENNReal.ofReal (Mv + |u_inf|) *
                ∫⁻ y, ‖φ |η t x - η t y| * (v t x - v t y)‖ₑ ∂μ₀ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (Mv + |u_inf|) * (ENNReal.ofReal (2 * Mv) *
                (ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ)) := by
              gcongr; exact hφ_enorm t ht_Icc x hx
      calc ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ ∂μ₀ ∂μ₀
          ≤ ∫⁻ _, ENNReal.ofReal (Mv + |u_inf|) * (ENNReal.ofReal (2 * Mv) *
              (ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ)) ∂μ₀ :=
            lintegral_mono_ae (ae_mem_support'.mono hK_inner)
        _ < ⊤ := by
            rw [lintegral_const, measure_univ, mul_one]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_intR.2))
    let G : ℝ → ℝ → ℝ := fun x y ↦ φ |η t x - η t y| * (v t x - v t y) ^ 2
    have hG_eq : ∀ x y, K x y + K y x = G x y := fun x y ↦ by
      dsimp only [K, G]; rw [abs_sub_comm (η t y) (η t x)]; ring
    have hG_int : Integrable (Function.uncurry G) (μ₀.prod μ₀) := by
      convert hK_int.add (integrable_swap_prod hK_int) using 1
      ext ⟨x, y⟩; exact (hG_eq x y).symm
    constructor
    · refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      let F : ℝ → ℝ → ℝ := fun s x ↦ (tEta s x) ^ 2 + (v s x - u_inf) ^ 2
      let F' : ℝ → ℝ → ℝ := fun s x ↦
        -2 * (v s x - u_inf) * ∫ y, φ |η s x - η s y| * (v s x - v s y) ∂μ₀
      have hF't_eq : F' t = fun x ↦ -2 * ∫ y, K x y ∂μ₀ := by
        ext x; dsimp only [F', K]; rw [integral_const_mul]; ring
      have hderiv_single : HasDerivAt (fun s ↦ ∫ x, F s x ∂μ₀) (∫ x, F' t x ∂μ₀) t :=
        (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
          (bound := fun _ ↦ 2 * (Mv + |u_inf|) * Cφ) (Metric.ball_mem_nhds t (half_pos ht))
          (.of_forall fun s ↦ ((htEta_c.comp (continuous_const.prodMk continuous_id)).pow 2 |>.add
            (((h.v_cont.comp
              (continuous_const.prodMk continuous_id)).sub continuous_const).pow 2))
            |>.aestronglyMeasurable)
          (integrable_of_continuous_compactSupport' hS_comp
            (((htEta_c.comp (continuous_const.prodMk continuous_id)).pow 2).add
              ((hvt_c.sub continuous_const).pow 2)))
          (by rw [hF't_eq]; exact (hK_int.integral_prod_left.const_mul (-2)).aestronglyMeasurable)
          (ae_mem_support'.mono fun x hx s hs ↦ by
            have hs' := hball_sub hs; dsimp only [F']
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have h1 : |v s x - u_inf| ≤ Mv + |u_inf| :=
              (abs_sub _ _).trans (by linarith [hMv s hs' x hx])
            have h3 := mul_le_mul h1 (hφ_bd s hs' x hx) (abs_nonneg _) (by positivity)
            linarith)
          (integrable_const _)
          (ae_mem_support'.mono fun x hx s hs ↦ by
            have hs_pos : 0 ≤ s := by linarith [(hball_sub hs).1]
            have hd1 : HasDerivAt (fun u ↦ (tEta u x) ^ 2)
                (2 * tEta s x * (v s x - u_inf)) s := by
              convert (h.hasDerivAt_tildeEtaCoulomb hs_pos x).pow 2 using 1; ring
            have hd_v := h.hasDerivAt_v s hs_pos x hx
            rw [integral_coulombQuadDeriv_eq h hcomp hφ hs_pos x] at hd_v
            have hd2 : HasDerivAt (fun u ↦ (v u x - u_inf) ^ 2)
                (2 * (v s x - u_inf) *
                  (-tEta s x - ∫ y, φ |η s x - η s y| * (v s x - v s y) ∂μ₀)) s := by
              convert (hd_v.sub_const u_inf).pow 2 using 1; ring
            convert hd1.add hd2 using 1; dsimp only [F']; ring)).2
      have hval : ∫ x, F' t x ∂μ₀ = -(∫ x, ∫ y, G x y ∂μ₀ ∂μ₀) := by
        rw [hF't_eq, integral_const_mul]
        have hsym := integral_symm_double hK_int
        simp_rw [hG_eq] at hsym; linarith
      rwa [hval] at hderiv_single
    · let H : ℝ → ℝ → ℝ := fun x y ↦ ψ_m * (v t x - v t y) ^ 2
      have hH_int : Integrable (Function.uncurry H) (μ₀.prod μ₀) :=
        prod_integrable_of_continuous_compactSupport hS_comp (continuous_const.mul
          (((hvt_c.comp continuous_fst).sub (hvt_c.comp continuous_snd)).pow 2))
      have hle_prod : ∫ p, Function.uncurry H p ∂(μ₀.prod μ₀) ≤
          ∫ p, Function.uncurry G p ∂(μ₀.prod μ₀) := by
        refine integral_mono_ae hH_int hG_int ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_support' (μ := μ₀)),
          Measure.quasiMeasurePreserving_snd.ae (ae_mem_support' (μ := μ₀))] with p hx hy
        dsimp only [Function.uncurry, H, G]
        by_cases heq : p.1 = p.2
        · rw [heq]; simp
        · have hpos : 0 < |η t p.1 - η t p.2| :=
            abs_pos.2 (sub_ne_zero.2 fun hη ↦ heq ((h.strictMono_eta ht.le).injective hη))
          have hle : |η t p.1 - η t p.2| ≤ Dbar := by
            have hdist := Metric.dist_le_diam_of_mem (hS_comp.image hηt_c).isBounded
              ⟨p.1, hx, rfl⟩ ⟨p.2, hy, rfl⟩
            rw [Real.dist_eq] at hdist; exact hdist.trans (hdiam_le t ht.le)
          exact mul_le_mul_of_nonneg_right (hφ_lb _ ⟨hpos, hle⟩) (sq_nonneg _)
      rw [integral_prod _ hH_int, integral_prod _ hG_int] at hle_prod
      dsimp only [Function.uncurry] at hle_prod
      have hH_pull : ∫ x, ∫ y, H x y ∂μ₀ ∂μ₀ = ψ_m * ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀ :=
        by simp_rw [H, integral_const_mul]
      change -(∫ x, ∫ y, G x y ∂μ₀ ∂μ₀) ≤ -ψ_m * ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀
      linarith

/-! ### Proposition 5.1(i): Exponential decay for bounded communication weights -/

private lemma psiPrimitive_lipschitz_of_le {φ : ℝ → ℝ} {ψ_M : ℝ} (hφ : IsCommWeight1D φ)
    (hφ_ub : ∀ r ≥ 0, φ r ≤ ψ_M) (a b : ℝ) :
    |psiPrimitive φ a - psiPrimitive φ b| ≤ ψ_M * |a - b| := by
  have haux : ∀ u v : ℝ, v ≤ u → psiPrimitive φ u - psiPrimitive φ v ≤ ψ_M * (u - v) := by
    intro u v hvu; rw [psiPrimitive_sub_eq_integral hφ v u]
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hvu (intervalIntegrable_phi_abs hφ v u)
        intervalIntegrable_const (fun s _ ↦ hφ_ub |s| (abs_nonneg s))
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.2 (psiPrimitive_mono hφ hba)),
      abs_of_nonneg (sub_nonneg.2 hba)]; exact haux a b hba
  · rw [abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.2 (psiPrimitive_mono hφ hab)),
      abs_of_nonneg (sub_nonneg.2 hab)]; exact haux b a hab

private lemma prop_5_1_i_L2_decay {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {ψ_m ψ_M : ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m ≤ φ r)
    (hφ_ub : ∀ r ≥ 0, φ r ≤ ψ_M) :
    ∃ C_Z > 0, ∃ μ_rate > 0, ∀ t ≥ 0,
      ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂(densityMeasure ρ₀) ∂(densityMeasure ρ₀) ≤
        C_Z * Real.exp (-μ_rate * t) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set tOmega := tildeOmegaCoulomb φ μ₀ η v
  set Dbar : ℝ := coulombDiamBound φ ρ₀ η v
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have htEta_c : Continuous (Function.uncurry tEta) := continuous_uncurry_tildeEta h
  have htOmega_c : Continuous (Function.uncurry tOmega) :=
    continuous_uncurry_tildeOmega h hcomp hφ
  have hDbar_pos : 0 < Dbar := coulombDiamBound_pos φ ρ₀ η v
  have hψM_pos : 0 < ψ_M :=
    hψ_m.trans_le ((hφ_lb Dbar ⟨hDbar_pos, le_rfl⟩).trans (hφ_ub Dbar hDbar_pos.le))
  let X : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (tEta t x - tEta t y) ^ 2 ∂μ₀ ∂μ₀
  let Y : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ∂μ₀
  let Z : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀
  have hX_nn : ∀ t, 0 ≤ X t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hY_nn : ∀ t, 0 ≤ Y t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_nn : ∀ t, 0 ≤ Z t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hY_le : ∀ t ≥ 0, Y t ≤ 3 * Z t + 6 * ψ_M ^ 2 * X t := fun t _ ↦ by
    have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hvt_c : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
    have hec : Continuous (tEta t) := htEta_c.comp (continuous_const.prodMk continuous_id)
    have hoc : Continuous (tOmega t) := htOmega_c.comp (continuous_const.prodMk continuous_id)
    let I : ℝ → ℝ := fun x ↦
      ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) ∂μ₀
    let J : ℝ → ℝ := fun x ↦ ∫ z, (tEta t x - tEta t z) ^ 2 ∂μ₀
    have hI_sq : ∀ x, (I x) ^ 2 ≤ ψ_M ^ 2 * J x := fun x ↦ by
      have hf_c : Continuous fun z ↦
          psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) :=
        (hΨ_c.comp (continuous_const.sub hηt_c)).sub
          (hΨ_c.comp (continuous_const.sub etaRef_continuous))
      have hf2_int := integrable_of_continuous_compactSupport' hS_comp (hf_c.pow 2)
      refine (sq_integral_le_integral_sq
        (memLp_two_of_continuous_compactSupport hS_comp hf_c)).trans ?_
      rw [← integral_const_mul]
      refine integral_mono hf2_int ((integrable_of_continuous_compactSupport' hS_comp
        ((continuous_const.sub hec).pow 2)).const_mul _) fun z ↦ ?_
      have hdiff : (η t x - η t z) - (etaRef μ₀ x - etaRef μ₀ z) = tEta t x - tEta t z := by
        simp only [tEta, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]; ring
      have hlip := psiPrimitive_lipschitz_of_le hφ hφ_ub
        (η t x - η t z) (etaRef μ₀ x - etaRef μ₀ z)
      rw [hdiff] at hlip
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
    have hJ_int : Integrable J μ₀ := integrable_of_continuous_compactSupport' hS_comp
      (continuous_integral_of_continuous_compactSupport hS_comp
        (((hec.comp continuous_fst).sub (hec.comp continuous_snd)).pow 2))
    have hinner : ∀ x, ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ≤
        3 * (∫ y, (v t x - v t y) ^ 2 ∂μ₀) + 3 * ψ_M ^ 2 * J x + 3 * ψ_M ^ 2 * X t := fun x ↦ by
      have hiY : Integrable (fun y ↦ (tOmega t x - tOmega t y) ^ 2) μ₀ :=
        integrable_of_continuous_compactSupport' hS_comp ((continuous_const.sub hoc).pow 2)
      have hiZ : Integrable (fun y ↦ (v t x - v t y) ^ 2) μ₀ :=
        integrable_of_continuous_compactSupport' hS_comp ((continuous_const.sub hvt_c).pow 2)
      have ha1 := hiZ.const_mul 3; have ha2 : Integrable (fun _ : ℝ ↦ 3 * ψ_M ^ 2 * J x) μ₀ :=
        integrable_const _
      have ha3 := hJ_int.const_mul (3 * ψ_M ^ 2)
      have h1 : ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀ ≤
          ∫ y, (3 * (v t x - v t y) ^ 2 + 3 * ψ_M ^ 2 * J x + 3 * ψ_M ^ 2 * J y) ∂μ₀ :=
        integral_mono hiY ((ha1.add ha2).add ha3) fun y ↦ by
          have hω_sub : tOmega t x - tOmega t y = (v t x - v t y) + I x - I y := by
            simp only [tOmega, tildeOmegaCoulomb_apply, I]; ring
          rw [hω_sub]
          nlinarith [hI_sq x, hI_sq y, sq_nonneg ((v t x - v t y) - I x),
            sq_nonneg ((v t x - v t y) + I y), sq_nonneg (I x + I y)]
      have h2 : ∫ y, (3 * (v t x - v t y) ^ 2 + 3 * ψ_M ^ 2 * J x + 3 * ψ_M ^ 2 * J y) ∂μ₀ =
          3 * (∫ y, (v t x - v t y) ^ 2 ∂μ₀) + 3 * ψ_M ^ 2 * J x + 3 * ψ_M ^ 2 * X t := by
        rw [integral_add (f := fun y ↦ 3 * (v t x - v t y) ^ 2 + 3 * ψ_M ^ 2 * J x)
            (g := fun y ↦ 3 * ψ_M ^ 2 * J y) (ha1.add ha2) ha3,
          integral_add (f := fun y ↦ 3 * (v t x - v t y) ^ 2)
            (g := fun _ ↦ 3 * ψ_M ^ 2 * J x) ha1 ha2,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, one_smul]
      exact h1.trans_eq h2
    have hiY_out : Integrable (fun x ↦ ∫ y, (tOmega t x - tOmega t y) ^ 2 ∂μ₀) μ₀ :=
      integrable_of_continuous_compactSupport' hS_comp
        (continuous_integral_of_continuous_compactSupport hS_comp
          (((hoc.comp continuous_fst).sub (hoc.comp continuous_snd)).pow 2))
    have hiZ_out : Integrable (fun x ↦ ∫ y, (v t x - v t y) ^ 2 ∂μ₀) μ₀ :=
      integrable_of_continuous_compactSupport' hS_comp
        (continuous_integral_of_continuous_compactSupport hS_comp
          (((hvt_c.comp continuous_fst).sub (hvt_c.comp continuous_snd)).pow 2))
    have hb1 := hiZ_out.const_mul 3; have hb2 := hJ_int.const_mul (3 * ψ_M ^ 2)
    have hb3 : Integrable (fun _ : ℝ ↦ 3 * ψ_M ^ 2 * X t) μ₀ := integrable_const _
    have hout := integral_mono hiY_out ((hb1.add hb2).add hb3) hinner
    have hout_eq : ∫ x, (3 * (∫ y, (v t x - v t y) ^ 2 ∂μ₀) + 3 * ψ_M ^ 2 * J x +
          3 * ψ_M ^ 2 * X t) ∂μ₀ = 3 * Z t + 6 * ψ_M ^ 2 * X t := by
      rw [integral_add (f := fun x ↦ 3 * (∫ y, (v t x - v t y) ^ 2 ∂μ₀) + 3 * ψ_M ^ 2 * J x)
          (g := fun _ ↦ 3 * ψ_M ^ 2 * X t) (hb1.add hb2) hb3,
        integral_add (f := fun x ↦ 3 * ∫ y, (v t x - v t y) ^ 2 ∂μ₀)
          (g := fun x ↦ 3 * ψ_M ^ 2 * J x) hb1 hb2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [Z, X, J]; ring
    exact hout.trans_eq hout_eq
  obtain ⟨hXY_cont, hXZ_cont, hXY_d, hXZ_d⟩ := lem_aux_energy h hcomp hφ hφ_lb
  set γ₁ : ℝ := 1 / (1 + 2 * ψ_M ^ 2)
  have hγ₁_pos : 0 < γ₁ := by positivity
  have hγ₁_lt : γ₁ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hψM_pos]
  set μ_rate : ℝ := ψ_m * γ₁ / 3
  have hμ_pos : 0 < μ_rate := by positivity
  let L : ℝ → ℝ := fun t ↦ (1 + γ₁) * X t + Y t + γ₁ * Z t
  have hL_eq : ∀ t, L t = 2 * ((X t + Y t) / 2) + 2 * γ₁ * ((X t + Z t) / 2) := fun _ ↦ by
    dsimp only [L]; ring
  have hL_cont : ContinuousOn L (Ici 0) := by
    rw [show L = fun t ↦ 2 * ((X t + Y t) / 2) + 2 * γ₁ * ((X t + Z t) / 2) from funext hL_eq]
    exact (continuousOn_const.mul hXY_cont).add (continuousOn_const.mul hXZ_cont)
  have hL_decay : ∀ t ≥ 0, L t ≤ L 0 * Real.exp (-μ_rate * t) := by
    have hF_anti : AntitoneOn (fun t ↦ Real.exp (μ_rate * t) * L t) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hL_cont)
        ?_ ?_
      · intro t ht; rw [interior_Ici] at ht
        obtain ⟨D₁, hD₁, _⟩ := hXY_d t ht; obtain ⟨hD₂, _⟩ := hXZ_d t ht
        have hLd : HasDerivAt L (2 * D₁ + 2 * γ₁ *
            (-(∫ x, ∫ y, φ |η t x - η t y| * (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀))) t := by
          rw [show L = fun s ↦ 2 * ((X s + Y s) / 2) + 2 * γ₁ * ((X s + Z s) / 2) from
            funext hL_eq]
          exact (hD₁.const_mul 2).add (hD₂.const_mul (2 * γ₁))
        exact ((hasDerivAt_exp_mul μ_rate t).fun_mul hLd).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        obtain ⟨D₁, hD₁, hD₁_le⟩ := hXY_d t ht; obtain ⟨hD₂, hD₂_le⟩ := hXZ_d t ht
        set D₂ : ℝ := -(∫ x, ∫ y, φ |η t x - η t y| * (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀)
        have hLd : HasDerivAt L (2 * D₁ + 2 * γ₁ * D₂) t := by
          rw [show L = fun s ↦ 2 * ((X s + Y s) / 2) + 2 * γ₁ * ((X s + Z s) / 2) from
            funext hL_eq]
          exact (hD₁.const_mul 2).add (hD₂.const_mul (2 * γ₁))
        rw [((hasDerivAt_exp_mul μ_rate t).fun_mul hLd).deriv]
        have h3 : 2 * ψ_M ^ 2 * γ₁ ≤ 1 := by
          dsimp only [γ₁]; rw [mul_one_div, div_le_one (by positivity)]; linarith
        have hL'_le : 2 * D₁ + 2 * γ₁ * D₂ ≤ -μ_rate * L t := by
          have h2 := hY_le t ht.le
          have h4 : γ₁ * (1 + γ₁) / 3 ≤ 1 := by nlinarith
          have h5 : γ₁ ^ 2 / 3 ≤ γ₁ := by nlinarith
          have h7 : -2 * ψ_m * X t - 2 * γ₁ * ψ_m * Z t ≤
              -ψ_m * ((2 - 2 * ψ_M ^ 2 * γ₁) * X t + (γ₁ / 3) * Y t + γ₁ * Z t) := by
            have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ψ_m * (γ₁ / 3))
            linarith
          have h8 : (γ₁ / 3) * L t ≤
              (2 - 2 * ψ_M ^ 2 * γ₁) * X t + (γ₁ / 3) * Y t + γ₁ * Z t := by
            dsimp only [L]
            have hx_term := mul_le_mul_of_nonneg_right h4 (hX_nn t)
            have hz_term := mul_le_mul_of_nonneg_right h5 (hZ_nn t)
            have hx2 := mul_le_mul_of_nonneg_right h3 (hX_nn t); linarith
          have h9 := mul_le_mul_of_nonneg_left h8 hψ_m.le
          have hd2 := mul_le_mul_of_nonneg_left hD₂_le (by positivity : 0 ≤ 2 * γ₁)
          dsimp only [μ_rate]; linarith
        have hprod := mul_le_mul_of_nonneg_left hL'_le (Real.exp_pos (μ_rate * t)).le; linarith
    intro t ht
    have hle := hF_anti Set.self_mem_Ici ht ht
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-μ_rate * t)).le
    rw [← mul_assoc, ← Real.exp_add, show -μ_rate * t + μ_rate * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul; linarith
  refine ⟨max (L 0 / γ₁) 1, lt_of_lt_of_le one_pos (le_max_right _ _), μ_rate, hμ_pos,
    fun t ht ↦ ?_⟩
  have h1 : γ₁ * Z t ≤ L t := by
    dsimp only [L]
    have hx_nn : 0 ≤ (1 + γ₁) * X t := mul_nonneg (by linarith) (hX_nn t)
    linarith [hY_nn t]
  have h2 : Z t ≤ (L 0 / γ₁) * Real.exp (-μ_rate * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ₁_pos]; linarith [hL_decay t ht]
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma prop_5_1_i_pt_decay {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {ψ_m ψ_M C_Z μ_rate : ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m ≤ φ r)
    (hφ_ub : ∀ r ≥ 0, φ r ≤ ψ_M) (hC_Z_pos : 0 < C_Z) (hμ_pos : 0 < μ_rate)
    (hZ_decay : ∀ t ≥ 0,
      ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂(densityMeasure ρ₀) ∂(densityMeasure ρ₀) ≤
        C_Z * Real.exp (-μ_rate * t)) :
    let μ₀ := densityMeasure ρ₀; let u_inf := asympVelocity μ₀ (v 0)
    ∃ C₁ > 0, ∃ r > 0, ∀ t ≥ 0, ∀ x ∈ μ₀.support,
      |tildeEtaCoulomb μ₀ (v 0) η t x| ≤ C₁ * Real.exp (-r * t) ∧
      |v t x - u_inf| ≤ C₁ * Real.exp (-r * t) := by
  dsimp only
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set u_inf : ℝ := asympVelocity μ₀ (v 0)
  set Dbar : ℝ := coulombDiamBound φ ρ₀ η v
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hφw : IsCommWeight φ := ((isCommWeight1D_iff φ).1 hφ).1
  have htEta_c : Continuous (Function.uncurry tEta) := continuous_uncurry_tildeEta h
  have hDbar_pos : 0 < Dbar := coulombDiamBound_pos φ ρ₀ η v
  have hdiam_le : ∀ t ≥ 0, Metric.diam (η t '' S) ≤ Dbar :=
    diam_eta_le_coulombDiamBound h hcomp hφ
  have hψM_pos : 0 < ψ_M :=
    hψ_m.trans_le ((hφ_lb Dbar ⟨hDbar_pos, le_rfl⟩).trans (hφ_ub Dbar hDbar_pos.le))
  let Z : ℝ → ℝ := fun t ↦ ∫ x, ∫ y, (v t x - v t y) ^ 2 ∂μ₀ ∂μ₀
  have hZ_nn : ∀ t, 0 ≤ Z t := fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  set ζ : ℝ := min ((ψ_m / 4) / (ψ_M ^ 2 + 1)) (1 / 4)
  have hζ_pos : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ_le1 : ζ ≤ (ψ_m / 4) / (ψ_M ^ 2 + 1) := min_le_left _ _
  have hζ_le2 : ζ ≤ 1 / 4 := min_le_right _ _
  set c_ζ : ℝ := min (ψ_m / 4) (ζ / 2)
  have hc_ζ_pos : 0 < c_ζ := lt_min (by positivity) (by positivity)
  set C_ζ : ℝ := ψ_M ^ 2 * (1 / (2 * ψ_m) + ζ)
  have hC_ζ_pos : 0 < C_ζ := by positivity
  set r : ℝ := min (c_ζ / 2) (μ_rate / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_c : r ≤ c_ζ := (min_le_left _ _).trans (by linarith)
  have hr_lt_μ : r < μ_rate := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨M0_η, _, hM0_η⟩ := bound_on_compact_slice htEta_c hS_comp (a := 0) (b := 0)
  obtain ⟨M0_v, _, hM0_v⟩ := bound_on_compact_slice (f := fun t x ↦ v t x - u_inf)
    (h.v_cont.sub continuous_const) hS_comp (a := 0) (b := 0)
  set E₀_sup : ℝ := M0_η ^ 2 + M0_v ^ 2
  have hpt_decay : ∀ x ∈ S, ∀ t ≥ 0,
      (tEta t x) ^ 2 + (v t x - u_inf) ^ 2 ≤
        4 * (E₀_sup + C_ζ * C_Z / (μ_rate - r)) * Real.exp (-r * t) := fun x hx ↦ by
    let E : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * ((tEta t x) ^ 2 + (v t x - u_inf) ^ 2) + ζ * tEta t x * (v t x - u_inf)
    have hE_lb : ∀ t, (1 / 4 : ℝ) * ((tEta t x) ^ 2 + (v t x - u_inf) ^ 2) ≤ E t := fun t ↦ by
      dsimp only [E]
      nlinarith [sq_nonneg (tEta t x + (v t x - u_inf)), sq_nonneg (tEta t x - (v t x - u_inf))]
    have hE_ub : ∀ t, E t ≤ (tEta t x) ^ 2 + (v t x - u_inf) ^ 2 := fun t ↦ by
      dsimp only [E]
      nlinarith [sq_nonneg (tEta t x + (v t x - u_inf)), sq_nonneg (tEta t x - (v t x - u_inf))]
    have hE0_le : E 0 ≤ E₀_sup := (hE_ub 0).trans (add_le_add
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0_η 0 ⟨le_rfl, le_rfl⟩ x hx) 2)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0_v 0 ⟨le_rfl, le_rfl⟩ x hx) 2))
    have hE_deriv : ∀ t ≥ 0, ∃ E' : ℝ, HasDerivAt E E' t ∧
        E' ≤ -c_ζ * E t + C_ζ * Z t := fun t ht ↦ by
      have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
      have hvt_c : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
      set A_align : ℝ := ∫ z, φ |η t x - η t z| * (v t x - v t z) ∂μ₀
      have hd_η := h.hasDerivAt_tildeEtaCoulomb ht x
      have hd_v : HasDerivAt (fun s ↦ v s x - u_inf) (-tEta t x - A_align) t := by
        have hv := h.hasDerivAt_v t ht x hx
        rw [integral_coulombQuadDeriv_eq h hcomp hφ ht x] at hv; exact hv.sub_const u_inf
      have hd_E : HasDerivAt E (-(v t x - u_inf) * A_align +
          ζ * ((v t x - u_inf) ^ 2 - (tEta t x) ^ 2 - tEta t x * A_align)) t := by
        have ha : HasDerivAt (fun s ↦ (tEta s x) ^ 2) (2 * tEta t x * (v t x - u_inf)) t := by
          convert hd_η.pow 2 using 1; ring
        have hb : HasDerivAt (fun s ↦ (v s x - u_inf) ^ 2)
            (2 * (v t x - u_inf) * (-tEta t x - A_align)) t := by
          convert hd_v.pow 2 using 1; ring
        have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ((tEta s x) ^ 2 + (v s x - u_inf) ^ 2))
            (-(v t x - u_inf) * A_align) t := by
          convert (ha.add hb).const_mul (1 / 2 : ℝ) using 1; ring
        have h2 : HasDerivAt (fun s ↦ ζ * tEta s x * (v s x - u_inf))
            (ζ * ((v t x - u_inf) ^ 2 - (tEta t x) ^ 2 - tEta t x * A_align)) t := by
          convert ((hd_η.const_mul ζ).mul hd_v) using 1; ring
        exact h1.add h2
      refine ⟨_, hd_E, ?_⟩
      have hφ_meas : Measurable fun z ↦ φ |η t x - η t z| :=
        (measurable_phi_abs' hφw).comp (measurable_const.sub hηt_c.measurable)
      have hφ_int : Integrable (fun z ↦ φ |η t x - η t z|) μ₀ :=
        Integrable.mono' (integrable_const ψ_M) hφ_meas.aestronglyMeasurable
          (.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (((isCommWeight_iff φ).1 hφw).1 _ (abs_nonneg _))]
            exact hφ_ub _ (abs_nonneg _))
      have hvsub_c : Continuous fun z ↦ v t z - u_inf := hvt_c.sub continuous_const
      have hfluc_int : Integrable (fun z ↦ φ |η t x - η t z| * (v t z - u_inf)) μ₀ := by
        obtain ⟨Mv, hMv⟩ := hS_comp.exists_bound_of_continuousOn hvsub_c.continuousOn
        refine Integrable.mono' (integrable_const (ψ_M * max Mv 0))
          (hφ_meas.mul hvsub_c.measurable).aestronglyMeasurable
          (ae_mem_support'.mono fun z hz ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (((isCommWeight_iff φ).1 hφw).1 _ (abs_nonneg _))]
            exact mul_le_mul (hφ_ub _ (abs_nonneg _))
              ((by simpa [Real.norm_eq_abs] using hMv z hz : |v t z - u_inf| ≤ Mv).trans
                (le_max_left _ _)) (abs_nonneg _) hψM_pos.le)
      set I_φ : ℝ := ∫ z, φ |η t x - η t z| ∂μ₀
      set I_fluc : ℝ := ∫ z, φ |η t x - η t z| * (v t z - u_inf) ∂μ₀
      have hA_decomp : A_align = I_φ * (v t x - u_inf) - I_fluc := by
        dsimp only [A_align, I_φ, I_fluc]
        rw [show (fun z ↦ φ |η t x - η t z| * (v t x - v t z)) =
            fun z ↦ (φ |η t x - η t z| * (v t x - u_inf)) -
              (φ |η t x - η t z| * (v t z - u_inf)) from funext fun _ ↦ by ring,
          integral_sub (hφ_int.mul_const _) hfluc_int, integral_mul_const]
      have hIφ_lb : ψ_m ≤ I_φ := by
        have hae : ∀ᵐ z ∂μ₀, ψ_m ≤ φ |η t x - η t z| := by
          filter_upwards [ae_mem_support' (μ := μ₀), show ∀ᵐ z ∂μ₀, z ≠ x by rw [ae_iff]; simp]
            with z hz hzx
          have hpos : 0 < |η t x - η t z| :=
            abs_pos.2 (sub_ne_zero.2 fun heq ↦ hzx ((h.strictMono_eta ht).injective heq).symm)
          have hle : |η t x - η t z| ≤ Dbar := by
            have hdist := Metric.dist_le_diam_of_mem (hS_comp.image hηt_c).isBounded
              ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
            rw [Real.dist_eq] at hdist; exact hdist.trans (hdiam_le t ht)
          exact hφ_lb _ ⟨hpos, hle⟩
        calc ψ_m = ∫ _, ψ_m ∂μ₀ := by rw [integral_const, probReal_univ, one_smul]
          _ ≤ I_φ := integral_mono_ae (integrable_const _) hφ_int hae
      have hIφ_ub : I_φ ≤ ψ_M := calc
        I_φ ≤ ∫ _, ψ_M ∂μ₀ :=
          integral_mono hφ_int (integrable_const _) fun z ↦ hφ_ub _ (abs_nonneg _)
        _ = ψ_M := by rw [integral_const, probReal_univ, one_smul]
      set g : ℝ := Real.sqrt (Z t)
      have hg_sq : g ^ 2 = Z t := Real.sq_sqrt (hZ_nn t)
      have hIfluc_le : |I_fluc| ≤ ψ_M * g := by
        have hvsub_int := integrable_of_continuous_compactSupport' hS_comp hvsub_c.abs
        have h2 : ∫ z, |φ |η t x - η t z| * (v t z - u_inf)| ∂μ₀ ≤
            ψ_M * ∫ z, |v t z - u_inf| ∂μ₀ := by
          rw [← integral_const_mul]
          refine integral_mono hfluc_int.abs (hvsub_int.const_mul ψ_M) fun z ↦ ?_
          rw [abs_mul, abs_of_nonneg (((isCommWeight_iff φ).1 hφw).1 _ (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hφ_ub _ (abs_nonneg _)) (abs_nonneg _)
        have h3 : (∫ z, |v t z - u_inf| ∂μ₀) ^ 2 ≤ Z t := by
          have hjens := sq_integral_le_integral_sq
            (memLp_two_of_continuous_compactSupport hS_comp hvsub_c.abs)
          have hZ1 := lagrangian_double_sq_eq_two_single
            (memLp_two_of_continuous_compactSupport hS_comp hvt_c)
            (h.momentum_conserved hcomp hφ coulombQuadDeriv_neg
              locallyIntegrable_coulombQuadDeriv t ht)
          simp only [sq_abs] at hjens; dsimp only [Z]; linarith [hZ_nn t]
        have h4 : ∫ z, |v t z - u_inf| ∂μ₀ ≤ g := by
          rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]; exact Real.sqrt_le_sqrt h3
        exact abs_integral_le_integral_abs.trans
          (h2.trans (mul_le_mul_of_nonneg_left h4 hψM_pos.le))
      have hA_abs : |A_align| ≤ ψ_M * (|v t x - u_inf| + g) := by
        rw [hA_decomp]
        calc |I_φ * (v t x - u_inf) - I_fluc|
            ≤ I_φ * |v t x - u_inf| + |I_fluc| := by
              have := abs_sub (I_φ * (v t x - u_inf)) I_fluc
              rwa [abs_mul, abs_of_nonneg (hψ_m.le.trans hIφ_lb)] at this
          _ ≤ ψ_M * |v t x - u_inf| + ψ_M * g :=
              add_le_add (mul_le_mul_of_nonneg_right hIφ_ub (abs_nonneg _)) hIfluc_le
          _ = ψ_M * (|v t x - u_inf| + g) := by ring
      set a := tEta t x; set b := v t x - u_inf
      have hterm1 : -b * A_align ≤ -(ψ_m / 2) * b ^ 2 + (ψ_M ^ 2 / (2 * ψ_m)) * g ^ 2 := by
        have hsub_eq : -b * A_align = -I_φ * b ^ 2 + b * I_fluc := by rw [hA_decomp]; ring
        have hbi : b * I_fluc ≤ |b| * (ψ_M * g) :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left hIfluc_le (abs_nonneg _)))
        have hyoung : |b| * (ψ_M * g) ≤ (ψ_m / 2) * b ^ 2 + (ψ_M ^ 2 / (2 * ψ_m)) * g ^ 2 := by
          have hdiv : 0 ≤ (ψ_m * |b| - ψ_M * g) ^ 2 / (2 * ψ_m) := by positivity
          have hid : (ψ_m * |b| - ψ_M * g) ^ 2 / (2 * ψ_m) =
              (ψ_m / 2) * b ^ 2 + (ψ_M ^ 2 / (2 * ψ_m)) * g ^ 2 - |b| * (ψ_M * g) := by
            rw [show b ^ 2 = |b| ^ 2 from (sq_abs b).symm]; field_simp [hψ_m.ne']; ring
          linarith
        have hI_b2 : -I_φ * b ^ 2 ≤ -ψ_m * b ^ 2 := by
          have := mul_le_mul_of_nonneg_right hIφ_lb (sq_nonneg b); linarith
        linarith
      have hterm2 : b ^ 2 - a ^ 2 - a * A_align ≤
          -(1 / 2) * a ^ 2 + (ψ_M ^ 2 + 1) * b ^ 2 + ψ_M ^ 2 * g ^ 2 := by
        have haA : -a * A_align ≤ |a| * (ψ_M * |b|) + |a| * (ψ_M * g) := by
          have h1 : -a * A_align ≤ |a| * |A_align| :=
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
          linarith [mul_le_mul_of_nonneg_left hA_abs (abs_nonneg a)]
        have hy1 : |a| * (ψ_M * |b|) ≤ (1 / 4) * a ^ 2 + ψ_M ^ 2 * b ^ 2 := by
          have hsq : 0 ≤ ((1 / 2 : ℝ) * |a| - ψ_M * |b|) ^ 2 := sq_nonneg _
          rw [show ((1 / 2 : ℝ) * |a| - ψ_M * |b|) ^ 2 =
              (1 / 4) * a ^ 2 + ψ_M ^ 2 * b ^ 2 - |a| * (ψ_M * |b|) from by
            rw [← sq_abs a, ← sq_abs b]; ring] at hsq; linarith
        have hy2 : |a| * (ψ_M * g) ≤ (1 / 4) * a ^ 2 + ψ_M ^ 2 * g ^ 2 := by
          have hsq : 0 ≤ ((1 / 2 : ℝ) * |a| - ψ_M * g) ^ 2 := sq_nonneg _
          rw [show ((1 / 2 : ℝ) * |a| - ψ_M * g) ^ 2 =
              (1 / 4) * a ^ 2 + ψ_M ^ 2 * g ^ 2 - |a| * (ψ_M * g) from by
            rw [← sq_abs a]; ring] at hsq; linarith
        linarith
      have hζ_coeff : ζ * (ψ_M ^ 2 + 1) ≤ ψ_m / 4 :=
        (mul_le_mul_of_nonneg_right hζ_le1 (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by positivity))
      have hc1 : c_ζ ≤ ψ_m / 4 := min_le_left _ _; have hc2 : c_ζ ≤ ζ / 2 := min_le_right _ _
      have hCeq : (ψ_M ^ 2 / (2 * ψ_m) + ζ * ψ_M ^ 2) * g ^ 2 = C_ζ * Z t := by
        rw [hg_sq]; dsimp only [C_ζ]; ring
      have hζ_term2 := mul_le_mul_of_nonneg_left hterm2 hζ_pos.le
      have ha_c : -c_ζ * a ^ 2 ≥ -(ζ / 2) * a ^ 2 := by
        have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg a); linarith
      have hb_c : -c_ζ * b ^ 2 ≥ -(ψ_m / 2 - ζ * (ψ_M ^ 2 + 1)) * b ^ 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : c_ζ ≤ ψ_m / 2 - ζ * (ψ_M ^ 2 + 1))
          (sq_nonneg b); linarith
      have hE_c : -c_ζ * (a ^ 2 + b ^ 2) ≤ -c_ζ * E t := by
        have := mul_le_mul_of_nonneg_left (hE_ub t) hc_ζ_pos.le; linarith
      linarith
    set K_err : ℝ := C_ζ * C_Z / (μ_rate - r)
    let G : ℝ → ℝ := fun t ↦ Real.exp (r * t) * E t + K_err * Real.exp (-(μ_rate - r) * t)
    have hG_anti : AntitoneOn G (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · intro t ht; obtain ⟨E', hE', _⟩ := hE_deriv t ht
        exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
          hE'.continuousAt).add (continuousAt_const.mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).continuousAt)).continuousWithinAt
      · intro t ht; obtain ⟨E', hE', _⟩ := hE_deriv t (interior_subset ht)
        exact (((hasDerivAt_exp_mul r t).fun_mul hE').fun_add
          ((hasDerivAt_exp_mul (-(μ_rate - r)) t).const_mul
            K_err)).differentiableAt.differentiableWithinAt
      · intro t ht; have ht0 : 0 ≤ t := interior_subset ht
        obtain ⟨E', hE', hE'_le⟩ := hE_deriv t ht0
        rw [(((hasDerivAt_exp_mul r t).fun_mul hE').fun_add
          ((hasDerivAt_exp_mul (-(μ_rate - r)) t).const_mul K_err)).deriv]
        have hE_nn : 0 ≤ E t :=
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hE_lb t)
        have hK_cancel : K_err * (-(μ_rate - r)) = -(C_ζ * C_Z) := by
          dsimp only [K_err]; field_simp [sub_ne_zero.2 hr_lt_μ.ne']
        have hterm_err : Real.exp (r * t) * (C_ζ * Z t) ≤
            C_ζ * C_Z * Real.exp (-(μ_rate - r) * t) := by
          have h1 := mul_le_mul_of_nonneg_left (hZ_decay t ht0)
            (mul_nonneg (Real.exp_pos (r * t)).le hC_ζ_pos.le)
          calc Real.exp (r * t) * (C_ζ * Z t)
              = Real.exp (r * t) * C_ζ * Z t := (mul_assoc _ _ _).symm
            _ ≤ Real.exp (r * t) * C_ζ * (C_Z * Real.exp (-μ_rate * t)) := h1
            _ = C_ζ * C_Z * (Real.exp (r * t) * Real.exp (-μ_rate * t)) := by ring
            _ = C_ζ * C_Z * Real.exp (-(μ_rate - r) * t) := by
                rw [← Real.exp_add]; congr 2; ring
        have hexp_pos : 0 < Real.exp (r * t) := Real.exp_pos _
        have h2 : Real.exp (r * t) * ((r - c_ζ) * E t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hexp_pos.le
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr_le_c) hE_nn)
        have h3 : K_err * (Real.exp (-(μ_rate - r) * t) * -(μ_rate - r)) =
            -(C_ζ * C_Z * Real.exp (-(μ_rate - r) * t)) := by
          calc K_err * (Real.exp (-(μ_rate - r) * t) * -(μ_rate - r))
              = (K_err * -(μ_rate - r)) * Real.exp (-(μ_rate - r) * t) := by ring
            _ = -(C_ζ * C_Z * Real.exp (-(μ_rate - r) * t)) := by rw [hK_cancel]; ring
        have h1_mul := mul_le_mul_of_nonneg_left hE'_le hexp_pos.le; linarith
    intro t ht
    have hle := hG_anti Set.self_mem_Ici ht ht
    dsimp only [G] at hle; simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hle
    have hK_nn : 0 ≤ K_err * Real.exp (-(μ_rate - r) * t) :=
      mul_nonneg (div_pos (mul_pos hC_ζ_pos hC_Z_pos) (sub_pos.2 hr_lt_μ)).le (Real.exp_pos _).le
    have hE_mul : Real.exp (r * t) * E t ≤ E₀_sup + K_err := by linarith [hE0_le, hK_nn]
    have hmul := mul_le_mul_of_nonneg_left hE_mul (Real.exp_pos (-r * t)).le
    rw [← mul_assoc, ← Real.exp_add, show -r * t + r * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    linarith [hE_lb t]
  set M_sq : ℝ := 4 * (E₀_sup + C_ζ * C_Z / (μ_rate - r))
  have hM_sq_pos : 0 < M_sq := by
    have : 0 ≤ E₀_sup := by positivity
    have : 0 < C_ζ * C_Z / (μ_rate - r) := div_pos (mul_pos hC_ζ_pos hC_Z_pos) (sub_pos.2 hr_lt_μ)
    linarith
  set C₁ : ℝ := Real.sqrt M_sq
  refine ⟨C₁, Real.sqrt_pos.2 hM_sq_pos, r / 2, half_pos hr_pos, fun t ht x hx ↦ ?_⟩
  have hsq := hpt_decay x hx t ht
  have hexp_sq : (C₁ * Real.exp (-(r / 2) * t)) ^ 2 = M_sq * Real.exp (-r * t) := by
    rw [mul_pow, Real.sq_sqrt hM_sq_pos.le, ← Real.exp_nat_mul]; congr 2; ring
  have h1 : |tEta t x| ^ 2 ≤ (C₁ * Real.exp (-(r / 2) * t)) ^ 2 := by
    rw [sq_abs, hexp_sq]; linarith [sq_nonneg (v t x - u_inf)]
  have h2 : |v t x - u_inf| ^ 2 ≤ (C₁ * Real.exp (-(r / 2) * t)) ^ 2 := by
    rw [sq_abs, hexp_sq]; linarith [sq_nonneg (tEta t x)]
  have hrhs_nn : 0 ≤ C₁ * Real.exp (-(r / 2) * t) :=
    mul_nonneg (Real.sqrt_pos.2 hM_sq_pos).le (Real.exp_pos _).le
  exact ⟨by nlinarith [abs_nonneg (tEta t x)], by nlinarith [abs_nonneg (v t x - u_inf)]⟩

/-- Proposition 5.1(i) (`LT_hydro_final_v2.tex:1895-1916`): for a compactly supported 1D
Coulomb--quadratic Lagrangian solution with a bounded communication weight `ψ_m ≤ φ ≤ ψ_M` on
`(0, D̄]`, the relative position, auxiliary velocity, and velocity diameters decay exponentially
as `t → ∞`. -/
theorem prop_5_1_i {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {ψ_m ψ_M : ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hψ_m : 0 < ψ_m)
    (hφ_lb : ∀ r ∈ Set.Ioc 0 (coulombDiamBound φ ρ₀ η v), ψ_m ≤ φ r)
    (hφ_ub : ∀ r ≥ 0, φ r ≤ ψ_M) :
    let μ₀ := densityMeasure ρ₀; let S := μ₀.support
    ∃ C > 0, ∃ γ > 0, ∀ t ≥ 0,
      Metric.diam (tildeEtaCoulomb μ₀ (v 0) η t '' S) +
      Metric.diam (tildeOmegaCoulomb φ μ₀ η v t '' S) +
      Metric.diam (v t '' S) ≤ C * Real.exp (-γ * t) := by
  dsimp only
  set μ₀ : Measure ℝ := densityMeasure ρ₀; set S : Set ℝ := μ₀.support
  set tEta := tildeEtaCoulomb μ₀ (v 0) η; set tOmega := tildeOmegaCoulomb φ μ₀ η v
  set u_inf : ℝ := asympVelocity μ₀ (v 0)
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have hDbar_pos : 0 < coulombDiamBound φ ρ₀ η v := coulombDiamBound_pos φ ρ₀ η v
  have hψM_pos : 0 < ψ_M :=
    hψ_m.trans_le ((hφ_lb _ ⟨hDbar_pos, le_rfl⟩).trans (hφ_ub _ hDbar_pos.le))
  obtain ⟨C_Z, hC_Z_pos, μ_rate, hμ_pos, hZ_decay⟩ :=
    prop_5_1_i_L2_decay h hcomp hφ hψ_m hφ_lb hφ_ub
  obtain ⟨C₁, hC₁_pos, γ, hγ_pos, hpt_abs⟩ :=
    prop_5_1_i_pt_decay h hcomp hφ hψ_m hφ_lb hφ_ub hC_Z_pos hμ_pos hZ_decay
  refine ⟨(6 + 4 * ψ_M) * C₁, by positivity, γ, hγ_pos, fun t ht ↦ ?_⟩
  have hdiam_η : Metric.diam (tEta t '' S) ≤ 2 * C₁ * Real.exp (-γ * t) :=
    Metric.diam_le_of_forall_dist_le (by positivity) fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ by
      rw [← hxe, ← hye, Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [(hpt_abs t ht x hx).1, (hpt_abs t ht y hy).1])
  have hdiam_v : Metric.diam (v t '' S) ≤ 2 * C₁ * Real.exp (-γ * t) :=
    Metric.diam_le_of_forall_dist_le (by positivity) fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ by
      rw [← hxe, ← hye, Real.dist_eq,
        show v t x - v t y = (v t x - u_inf) - (v t y - u_inf) by ring]
      exact (abs_sub _ _).trans (by linarith [(hpt_abs t ht x hx).2, (hpt_abs t ht y hy).2])
  have hdiam_ω : Metric.diam (tOmega t '' S) ≤ (2 + 4 * ψ_M) * C₁ * Real.exp (-γ * t) := by
    have hηt_c : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    let I_fn : ℝ → ℝ := fun x ↦ ∫ z,
      (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) ∂μ₀
    have hI_bd : ∀ x ∈ S, |I_fn x| ≤ 2 * ψ_M * C₁ * Real.exp (-γ * t) := fun x hx ↦ by
      have hf_int : Integrable (fun z ↦ psiPrimitive φ (η t x - η t z) -
          psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) μ₀ :=
        integrable_of_continuous_compactSupport' hS_comp
          ((hΨ_c.comp (continuous_const.sub hηt_c)).sub
            (hΨ_c.comp (continuous_const.sub (etaRef_continuous (μ₀ := μ₀)))))
      calc |I_fn x|
          ≤ ∫ z, |psiPrimitive φ (η t x - η t z) -
              psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)| ∂μ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ _, 2 * ψ_M * C₁ * Real.exp (-γ * t) ∂μ₀ :=
            integral_mono_ae hf_int.abs (integrable_const _) (ae_mem_support'.mono fun z hz ↦ by
              have hdiff : (η t x - η t z) - (etaRef μ₀ x - etaRef μ₀ z) =
                  tEta t x - tEta t z := by
                simp only [tEta, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]; ring
              have hlip := psiPrimitive_lipschitz_of_le hφ hφ_ub
                (η t x - η t z) (etaRef μ₀ x - etaRef μ₀ z)
              rw [hdiff] at hlip
              have hsub : |tEta t x - tEta t z| ≤ 2 * C₁ * Real.exp (-γ * t) :=
                (abs_sub _ _).trans (by linarith [(hpt_abs t ht x hx).1, (hpt_abs t ht z hz).1])
              linarith [mul_le_mul_of_nonneg_left hsub hψM_pos.le])
        _ = 2 * ψ_M * C₁ * Real.exp (-γ * t) := by rw [integral_const, probReal_univ, one_smul]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ ?_
    rw [← hxe, ← hye, Real.dist_eq,
      show tOmega t x - tOmega t y = (v t x - v t y) + I_fn x - I_fn y from by
        simp only [tOmega, tildeOmegaCoulomb_apply, I_fn]; ring]
    have hvxy : |v t x - v t y| ≤ 2 * C₁ * Real.exp (-γ * t) := by
      rw [show v t x - v t y = (v t x - u_inf) - (v t y - u_inf) by ring]
      exact (abs_sub _ _).trans (by linarith [(hpt_abs t ht x hx).2, (hpt_abs t ht y hy).2])
    have htri : |v t x - v t y + I_fn x - I_fn y| ≤ |v t x - v t y| + |I_fn x| + |I_fn y| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith [hI_bd x hx, hI_bd y hy]
  linarith

end Papers.arxiv_2510_14123

end
