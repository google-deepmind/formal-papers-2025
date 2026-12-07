module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2510_14123.Defs
public import Papers.arxiv_2510_14123.WassersteinBridge

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Monotone

/-!
# 1D Eulerian--Lagrangian Bridge, Conservation Laws, and Auxiliary Variables

One-dimensional Eulerian-to-Lagrangian correspondence, momentum conservation, center-of-mass
linearity, and time-derivative formulas for the auxiliary variables `ω` and `ω̃` for
José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in
Euler--alignment system with nonlocal interaction forces* (`arXiv:2510.14123`, Sections 2.1--2.2).

## Main declarations

- `IsLagrangianSol1D.strictMono_eta`: strict spatial monotonicity of 1D Lagrangian characteristics.
- `locallyIntegrable_coulombQuadDeriv`: local integrability of `W'(x) = x - sgn(x)`.
- `IsClassicalEulerAlignment1D.exists_lagrangian`: classical 1D Eulerian-to-Lagrangian bridge
  yielding a global 1D Lagrangian solution with `ρ(t) = η(t, ·)#ρ₀`.
- `IsLagrangianSol1D.momentum_conserved`, `IsLagrangianSol1D.centerOfMass_linear`: conservation of
  total momentum and linear evolution of the center of mass.
- `IsLagrangianSol1D.hasDerivWithinAt_auxOmega`, `IsLagrangianSol1D.hasDerivAt_auxOmega`,
  `IsLagrangianSol1D.continuousOn_auxOmega`: evolution equations for the auxiliary variable `ω`.
- `IsLagrangianSol1D.hasDerivAt_tildeEtaCoulomb`,
  `IsLagrangianSol1D.hasDerivWithinAt_tildeOmegaCoulomb`,
  `IsLagrangianSol1D.hasDerivAt_tildeOmegaCoulomb`,
  `IsLagrangianSol1D.continuousOn_tildeOmegaCoulomb`,
  `IsLagrangianSol1D.integral_tildeEtaCoulomb_eq_zero`: evolution and zero-mean identities for the
  Coulomb--quadratic perturbation variables `(η̃, ω̃)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2510_14123

private theorem ae_mem_support {μ : Measure ℝ} : ∀ᵐ x ∂μ, x ∈ μ.support :=
  Measure.support_mem_ae

/-- A 1D Lagrangian solution has a strictly increasing flow map `η(t, ·)` for every `t ≥ 0`. -/
theorem IsLagrangianSol1D.strictMono_eta {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) : StrictMono (η t) := by
  obtain ⟨_, _, hpos, hderiv⟩ := h.eta_deriv_x
  exact strictMono_of_deriv_pos fun x ↦ (hderiv t ht x).deriv ▸ hpos t ht x

private theorem contDiff_uncurry_hasDerivAt_snd_val {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (f t) ((fderiv ℝ (Function.uncurry f) (t, x)) (0, 1)) x := by
  have h := ((hf.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)).hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    using h

private theorem contDiff_uncurry_hasDerivAt_fst_val {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ f s x) ((fderiv ℝ (Function.uncurry f) (t, x)) (1, 0)) t := by
  have h := ((hf.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    using h

private theorem contDiff_uncurry_hasDerivAt_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (f t) (deriv (f t) x) x := by
  have hd := contDiff_uncurry_hasDerivAt_snd_val hf t x
  exact hd.deriv ▸ hd

private theorem contDiff_uncurry_hasDerivAt_fst {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t := by
  have hd := contDiff_uncurry_hasDerivAt_fst_val hf t x
  exact hd.deriv ▸ hd

private theorem contDiff_uncurry_continuous_deriv_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry f) p) (0, 1) :=
    funext fun ⟨t, x⟩ ↦ (contDiff_uncurry_hasDerivAt_snd_val hf t x).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private theorem contDiff_uncurry_continuous_deriv_fst {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1) =
      fun p ↦ (fderiv ℝ (Function.uncurry f) p) (1, 0) :=
    funext fun ⟨t, x⟩ ↦ (contDiff_uncurry_hasDerivAt_fst_val hf t x).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private theorem contDiff_uncurry_comp_hasDerivAt {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {γ : ℝ → ℝ} {γ' t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ f s (γ s))
      (deriv (fun s ↦ f s (γ t)) t + deriv (f t) (γ t) * γ') t := by
  have h1 : HasDerivAt (fun s ↦ f s (γ s))
      ((fderiv ℝ (Function.uncurry f) (t, γ t)) (1, γ')) t := by
    have h := ((hf.differentiable one_ne_zero (t, γ t)).hasFDerivAt.comp t
      ((hasDerivAt_id t).prodMk hγ).hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      using h
  have hfst : (fderiv ℝ (Function.uncurry f) (t, γ t)) (1, 0) = deriv (fun s ↦ f s (γ t)) t :=
    (contDiff_uncurry_hasDerivAt_fst_val hf t (γ t)).deriv.symm
  have hsnd : (fderiv ℝ (Function.uncurry f) (t, γ t)) (0, 1) = deriv (f t) (γ t) :=
    (contDiff_uncurry_hasDerivAt_snd_val hf t (γ t)).deriv.symm
  have hpair : ((1 : ℝ), γ') = ((1 : ℝ), (0 : ℝ)) + γ' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hpair, map_add, map_smul, smul_eq_mul, hfst, hsnd, mul_comm] at h1
  exact h1

private theorem integrable_of_continuous_compactSupport {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hS : IsCompact μ₀.support) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ₀ := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const (max M 0)) hf.aestronglyMeasurable
    (ae_mem_support.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))

private theorem compact_density_bounds {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ)
    (hS : IsCompact (densityMeasure ρ).support) :
    ∃ R₀ ≥ 0, ∃ Mρ ≥ 0, (∀ y, R₀ < |y| → ρ y = 0) ∧ (∀ y, ρ y ≤ Mρ) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hρc.continuousOn
  have hzero : ∀ y ∉ (densityMeasure ρ).support, ρ y = 0 := fun y hy ↦ by
    by_contra hne
    exact hy (by
      rw [densityMeasure_support_eq_closure hρ0 hρc]
      exact subset_closure (lt_of_le_of_ne (hρ0 y) (Ne.symm hne)))
  refine ⟨max R 0, le_max_right _ _, max M 0, le_max_right _ _, fun y hy ↦ hzero y fun hm ↦ ?_,
    fun y ↦ ?_⟩
  · have hle : |y| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hm
    linarith [le_max_left R 0]
  · by_cases hy : y ∈ (densityMeasure ρ).support
    · exact (le_abs_self _).trans
        ((by simpa [Real.norm_eq_abs] using hM y hy : |ρ y| ≤ M).trans (le_max_left _ _))
    · rw [hzero y hy]; exact le_max_right _ _

private theorem eq_of_continuousOn_Icc_hasDerivAt_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Set.Icc 0 T)) (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f 0 t) :
    f T = f 0 := sub_eq_zero.1 <| by_contra fun hne ↦ by
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hT hc hd
  have h0 : (f T - f 0) / (T - 0) = 0 := hs.symm
  rw [sub_zero, div_eq_zero_iff] at h0; exact h0.elim hne hT.ne'

private theorem measurable_real_sign : Measurable (Real.sign : ℝ → ℝ) := by
  have heq : (Real.sign : ℝ → ℝ) = fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
    ext x; rcases lt_trichotomy x 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h, not_lt.2 h.le]
    · simp
    · simp [Real.sign_of_pos h, h]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h]
  · simp
  · simp [Real.sign_of_pos h]

private theorem measurable_phi_abs {φ : ℝ → ℝ} (hφ : IsCommWeight φ) :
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

private theorem integrableOn_phi_abs_Icc {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (R : ℝ) :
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
    rw [← Set.Icc_union_Icc_eq_Icc (by linarith : -R ≤ 0) hR.le]
    exact hneg.union hpos
  · push Not at hR
    have h0 : volume (Set.Icc (-R) R) = 0 :=
      measure_mono_null (fun r hr ↦ by simp only [Set.mem_singleton_iff]; linarith [hr.1, hr.2])
        (measure_singleton 0)
    rw [IntegrableOn, Measure.restrict_eq_zero.2 h0]; exact integrable_zero_measure

private theorem locallyIntegrable_phi_abs {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) :
    LocallyIntegrable (fun r : ℝ ↦ φ |r|) volume := fun x ↦
  ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
    (integrableOn_phi_abs_Icc hφ (|x| + 1)).mono_set fun y hy ↦ by
      have : |y - x| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
      exact abs_le.1 (by linarith [abs_sub_abs_le_abs_sub y x])⟩

private theorem intervalIntegrable_phi_abs {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ φ |r|) volume a b := by
  set R : ℝ := max |a| |b| + 1
  refine ((integrableOn_phi_abs_Icc hφ R).mono_set fun r hr ↦ ?_).intervalIntegrable
  exact ⟨(le_min (by linarith [neg_abs_le a, le_max_left |a| |b|])
    (by linarith [neg_abs_le b, le_max_right |a| |b|])).trans hr.1,
    hr.2.trans (max_le (by linarith [le_abs_self a, le_max_left |a| |b|])
      (by linarith [le_abs_self b, le_max_right |a| |b|]))⟩

private theorem continuous_psiPrimitive {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) :
    Continuous (psiPrimitive φ) := by
  rw [psiPrimitive_def]
  exact intervalIntegral.continuous_primitive (intervalIntegrable_phi_abs hφ) 0

private theorem countable_not_continuousAt_phi_pos {φ : ℝ → ℝ} (hφ : IsCommWeight φ) :
    {r : ℝ | 0 < r ∧ ¬ ContinuousAt φ r}.Countable := by
  have hφ' := (isCommWeight_iff φ).1 hφ
  refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono
    (show {r : ℝ | 0 < r ∧ ¬ ContinuousAt φ r} ⊆
        ⋃ n : ℕ, {r : ℝ | ¬ ContinuousAt (fun s ↦ φ (max s (1 / (n + 1 : ℝ)))) r} from
      fun r ⟨hr, hnc⟩ ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
        refine Set.mem_iUnion.2 ⟨n, fun hc ↦ hnc (hc.congr ?_)⟩
        filter_upwards [Ioi_mem_nhds hn] with s hs; rw [max_eq_left hs.le])
  have hanti : Antitone (fun s : ℝ ↦ φ (max s (1 / (n + 1 : ℝ)))) := fun x y hxy ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact hφ'.2 (lt_of_lt_of_le hpos (le_max_right x _))
      (lt_of_lt_of_le hpos (le_max_right y _)) (max_le_max_right _ hxy)
  exact hanti.countable_not_continuousAt

/-- `coulombQuadDeriv` (`W'(x) = x - sgn(x)`) is locally integrable wrt Lebesgue measure. -/
theorem locallyIntegrable_coulombQuadDeriv : LocallyIntegrable coulombQuadDeriv volume := by
  have hmeas : Measurable coulombQuadDeriv := by
    rw [coulombQuadDeriv_def]; exact measurable_id.sub measurable_real_sign
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
    (integrableOn_const (C := |x| + 2) (hs := measure_closedBall_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦ ?_)⟩
  rw [coulombQuadDeriv_apply, Real.norm_eq_abs]
  have hd : |y - x| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
  calc |y - Real.sign y| ≤ |y| + |Real.sign y| := abs_sub _ _
    _ ≤ |x| + 2 := by linarith [abs_sub_abs_le_abs_sub y x, abs_real_sign_le_one y]

private theorem continuous_conv_compact_density {k ρ : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hk : LocallyIntegrable k volume) (hρ0 : ∀ y, 0 ≤ ρ y) (hρc : Continuous ρ)
    (hS : IsCompact (densityMeasure ρ).support) (hh : Continuous (Function.uncurry h)) :
    Continuous fun z : ℝ ↦ ∫ y, k (z - y) * h z y ∂(densityMeasure ρ) := by
  obtain ⟨R₀, _, Mρ, _, hρ_zero, hρ_le⟩ := compact_density_bounds hρ0 hρc hS
  have hrew : (fun z : ℝ ↦ ∫ y, k (z - y) * h z y ∂(densityMeasure ρ)) =
      fun z ↦ ∫ w, k w * h z (z - w) * ρ (z - w) := funext fun z ↦ by
    rw [integral_densityMeasure_real hρ0 hρc]
    simpa [sub_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using
      (integral_sub_left_eq_self (fun y ↦ ρ y * (k (z - y) * h z y)) volume z).symm
  rw [hrew, continuous_iff_continuousAt]; intro z₀
  set R₁ : ℝ := R₀ + |z₀| + 1; set K : Set ℝ := Set.Icc (-R₁) R₁
  obtain ⟨Mh, hMh⟩ := ((isCompact_closedBall z₀ 1).prod
    (isCompact_Icc (a := -(|z₀| + 1 + R₁)) (b := |z₀| + 1 + R₁))).exists_bound_of_continuousOn
      hh.continuousOn
  set Mh' : ℝ := max Mh 0
  refine continuousAt_of_dominated (bound := K.indicator fun w ↦ ‖k w‖ * (Mh' * Mρ)) ?_ ?_ ?_ ?_
  · exact .of_forall fun _ ↦
      (hk.aestronglyMeasurable.mul (hh.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds z₀ zero_lt_one] with z hz
    have hz_le : |z| ≤ |z₀| + 1 := by
      have : |z - z₀| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hz
      linarith [abs_sub_abs_le_abs_sub z z₀]
    refine .of_forall fun w ↦ ?_
    by_cases hw : w ∈ K
    · rw [Set.indicator_of_mem hw, norm_mul, norm_mul, mul_assoc]
      have hzw : z - w ∈ Set.Icc (-(|z₀| + 1 + R₁)) (|z₀| + 1 + R₁) :=
        abs_le.1 ((abs_sub z w).trans (by linarith [abs_le.2 hw]))
      have hρ_bd : ‖ρ (z - w)‖ ≤ Mρ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 _)]; exact hρ_le _
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((hMh (z, z - w) ⟨hz, hzw⟩).trans
        (le_max_left _ _)) hρ_bd (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
    · have hgt : R₀ < |z - w| := by
        have habs : R₁ < |w| := lt_of_not_ge fun hle ↦ hw (abs_le.1 hle)
        rw [abs_sub_comm]; linarith [abs_sub_abs_le_abs_sub w z]
      rw [Set.indicator_of_notMem hw, hρ_zero _ hgt, mul_zero, norm_zero]
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact (hk.integrableOn_isCompact isCompact_Icc).norm.mul_const (Mh' * Mρ)
  · exact .of_forall fun _ ↦
      (continuousAt_const.mul (hh.continuousAt.comp
        (continuousAt_id.prodMk (continuousAt_id.sub continuousAt_const)))).mul
        (hρc.continuousAt.comp (continuousAt_id.sub continuousAt_const))

/-- 1D Eulerian-to-Lagrangian bridge: any compactly supported classical 1D Euler--alignment
solution induces a global 1D Lagrangian solution whose flow pushes `ρ(0)` forward to `ρ(t)` for
all `t ≥ 0`. -/
theorem IsClassicalEulerAlignment1D.exists_lagrangian {W' φ : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ}
    (h : IsClassicalEulerAlignment1D W' φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hW' : LocallyIntegrable W' volume) :
    ∃ η : ℝ → ℝ → ℝ,
      let v := fun t x ↦ u t (η t x)
      IsLagrangianSol1D W' φ (ρ 0) η v ∧
      (∀ t ≥ 0, densityMeasure (ρ t) = (densityMeasure (ρ 0)).map (η t)) ∧
      (∀ t ≥ 0, IsProbabilityMeasure (densityMeasure (ρ t))) ∧
      (∀ t ≥ 0, (densityMeasure (ρ t)).support = (η t) '' (densityMeasure (ρ 0)).support) ∧
      (∀ t ≥ 0, StrictMono (η t)) ∧
      (∀ t ≥ 0, Function.Bijective (η t)) := by
  obtain ⟨η, hη_c1, hη0, hη_surj, hη_dt, hηx_dt⟩ := h.exists_charFlow
  refine ⟨η, ?_⟩; dsimp only
  set v : ℝ → ℝ → ℝ := fun t x ↦ u t (η t x)
  have hη_c : Continuous (Function.uncurry η) := hη_c1.continuous
  have hu_c : Continuous (Function.uncurry u) := h.u_contDiff.continuous
  have hρ_c : Continuous (Function.uncurry ρ) := h.rho_contDiff.continuous
  have hηx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (η p.1) p.2) :=
    contDiff_uncurry_continuous_deriv_snd hη_c1
  have hux_c : Continuous (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) :=
    contDiff_uncurry_continuous_deriv_snd h.u_contDiff
  have hηx0 : ∀ x, deriv (η 0) x = 1 := fun x ↦ by
    rw [show η 0 = id from funext hη0]; exact deriv_id x
  have hηx_pos : ∀ t ≥ 0, ∀ x, 0 < deriv (η t) x := fun t ht x ↦ by
    set a : ℝ → ℝ := fun s ↦ deriv (u s) (η s x)
    have ha_c : Continuous a :=
      hux_c.comp (continuous_id.prodMk (hη_c.comp (continuous_id.prodMk continuous_const)))
    set q : ℝ → ℝ := fun s ↦ deriv (η s) x * Real.exp (-(∫ τ in (0 : ℝ)..s, a τ))
    have hq_d : ∀ s ≥ 0, HasDerivAt q 0 s := fun s hs ↦ by
      have hi := intervalIntegral.integral_hasDerivAt_right (ha_c.intervalIntegrable 0 s)
        (ha_c.stronglyMeasurableAtFilter volume (𝓝 s)) ha_c.continuousAt
      convert (hηx_dt s hs x).mul hi.neg.exp using 1; ring
    have hq_eq : q t = 1 := by
      simpa [q, hηx0 x] using constant_of_has_deriv_right_zero
        (fun s hs ↦ (hq_d s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hq_d s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    have h1 := congrArg (· * Real.exp (∫ τ in (0 : ℝ)..t, a τ)) hq_eq
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h1
    rw [h1]; exact Real.exp_pos _
  have hη_mono : ∀ t ≥ 0, StrictMono (η t) := fun t ht ↦ strictMono_of_deriv_pos (hηx_pos t ht)
  have hmass_char : ∀ t ≥ 0, ∀ x, ρ t (η t x) * deriv (η t) x = ρ 0 x := fun t ht x ↦ by
    have hm_d : ∀ s ≥ 0, HasDerivAt (fun τ ↦ ρ τ (η τ x) * deriv (η τ) x) 0 s := fun s hs ↦ by
      have hρs := contDiff_uncurry_comp_hasDerivAt h.rho_contDiff (hη_dt s hs x)
      have hprod : deriv (fun y ↦ ρ s y * u s y) (η s x) =
          deriv (ρ s) (η s x) * u s (η s x) + ρ s (η s x) * deriv (u s) (η s x) :=
        ((contDiff_uncurry_hasDerivAt_snd h.rho_contDiff s (η s x)).mul
          (contDiff_uncurry_hasDerivAt_snd h.u_contDiff s (η s x))).deriv
      convert hρs.mul (hηx_dt s hs x) using 1
      linear_combination -(deriv (η s) x) * h.continuity_eq s hs (η s x) + deriv (η s) x * hprod
    simpa [hη0, hηx0 x] using constant_of_has_deriv_right_zero
      (fun s hs ↦ (hm_d s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hm_d s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hmap : ∀ t ≥ 0, densityMeasure (ρ t) = (densityMeasure (ρ 0)).map (η t) := fun t ht ↦ by
    have hηt_c : Continuous (η t) := hη_c.comp (continuous_const.prodMk continuous_id)
    refine Measure.ext fun s hs ↦ ?_
    rw [densityMeasure_def, withDensity_apply _ hs, Measure.map_apply hηt_c.measurable hs,
      densityMeasure_def, withDensity_apply _ (hηt_c.measurable hs)]
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (hηt_c.measurable hs)
      (fun x _ ↦ (contDiff_uncurry_hasDerivAt_snd hη_c1 t x).hasDerivWithinAt)
      (hη_mono t ht).injective.injOn (fun z ↦ ENNReal.ofReal (ρ t z))
    rw [(hη_surj t ht).image_preimage s] at hjac; rw [hjac]
    refine setLIntegral_congr_fun (hηt_c.measurable hs) fun x _ ↦ ?_
    rw [abs_of_pos (hηx_pos t ht x), ← ENNReal.ofReal_mul (hηx_pos t ht x).le, mul_comm,
      hmass_char t ht x]
  have := isProbabilityMeasure_densityMeasure (h.rho_nonneg 0 le_rfl) h.rho0_mass
  have hprob : ∀ t ≥ 0, IsProbabilityMeasure (densityMeasure (ρ t)) := fun t ht ↦ by
    rw [hmap t ht]; infer_instance
  have hsupp_eq : ∀ t ≥ 0,
      (densityMeasure (ρ t)).support = (η t) '' (densityMeasure (ρ 0)).support := fun t ht ↦ by
    rw [densityMeasure_support_eq_closure (h.rho_nonneg t ht)
        (hρ_c.comp (continuous_const.prodMk continuous_id)),
      densityMeasure_support_eq_closure (h.rho_nonneg 0 le_rfl)
        (hρ_c.comp (continuous_const.prodMk continuous_id))]
    let e : ℝ ≃ₜ ℝ := ((hη_mono t ht).orderIsoOfSurjective (η t) (hη_surj t ht)).toHomeomorph
    have hpos_img : {z | 0 < ρ t z} = e '' {x | 0 < ρ 0 x} := by
      ext z; obtain ⟨x, rfl⟩ := hη_surj t ht z
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun hz ↦ ⟨x, hmass_char t ht x ▸ mul_pos hz (hηx_pos t ht x), rfl⟩, ?_⟩
      rintro ⟨x', hx', hxx'⟩; obtain rfl := (hη_mono t ht).injective hxx'
      exact (mul_pos_iff_of_pos_right (hηx_pos t ht x')).1 (by rw [hmass_char t ht x']; exact hx')
    rw [hpos_img, ← e.image_closure]; rfl
  have hhasDerivAt_v : ∀ t ≥ 0, ∀ x ∈ (densityMeasure (ρ 0)).support,
      HasDerivAt (fun s ↦ v s x)
        (-(∫ y, W' (η t x - η t y) ∂densityMeasure (ρ 0)) -
          ∫ y, φ |η t x - η t y| * (v t x - v t y) ∂densityMeasure (ρ 0)) t := fun t ht x hx ↦ by
    have hρt_c : Continuous (ρ t) := hρ_c.comp (continuous_const.prodMk continuous_id)
    have hρ0_c : Continuous (ρ 0) := hρ_c.comp (continuous_const.prodMk continuous_id)
    have hut_c : Continuous (u t) := hu_c.comp (continuous_const.prodMk continuous_id)
    have hηt_c : Continuous (η t) := hη_c.comp (continuous_const.prodMk continuous_id)
    have hSt_comp : IsCompact (densityMeasure (ρ t)).support :=
      hsupp_eq t ht ▸
        (isCompact_support_densityMeasure (h.rho_nonneg 0 le_rfl) hρ0_c hcomp).image hηt_c
    have hF_c : Continuous (interactionForce1D W' (densityMeasure (ρ t))) := by
      simpa [interactionForce1D_def] using continuous_conv_compact_density hW' (h.rho_nonneg t ht)
        hρt_c hSt_comp (h := fun _ _ ↦ (1 : ℝ)) continuous_const
    have hG_c : Continuous (alignmentForce1D φ (densityMeasure (ρ t)) (u t)) := by
      simpa [alignmentForce1D_def] using continuous_conv_compact_density
        (locallyIntegrable_phi_abs hφ) (h.rho_nonneg t ht) hρt_c hSt_comp
        (h := fun z y ↦ u t z - u t y)
        ((hut_c.comp continuous_fst).sub (hut_c.comp continuous_snd))
    have heq_pos : ∀ y ∈ {y | 0 < ρ 0 y},
        deriv (fun s ↦ u s (η t y)) t + deriv (u t) (η t y) * u t (η t y) =
          -(interactionForce1D W' (densityMeasure (ρ t)) (η t y) +
            alignmentForce1D φ (densityMeasure (ρ t)) (u t) (η t y)) := fun y hy0 ↦ by
      set z : ℝ := η t y
      have hρtz_pos : 0 < ρ t z :=
        (mul_pos_iff_of_pos_right (hηx_pos t ht y)).1 (by rw [hmass_char t ht y]; exact hy0)
      have hd1 : deriv (fun s ↦ ρ s z * u s z) t =
          deriv (fun s ↦ ρ s z) t * u t z + ρ t z * deriv (fun s ↦ u s z) t :=
        ((contDiff_uncurry_hasDerivAt_fst h.rho_contDiff t z).mul
          (contDiff_uncurry_hasDerivAt_fst h.u_contDiff t z)).deriv
      have hd_pu := (contDiff_uncurry_hasDerivAt_snd h.rho_contDiff t z).mul
        (contDiff_uncurry_hasDerivAt_snd h.u_contDiff t z)
      have hd2 : deriv (fun w ↦ ρ t w * u t w ^ 2) z =
          deriv (fun w ↦ ρ t w * u t w) z * u t z + (ρ t z * u t z) * deriv (u t) z := by
        rw [show (fun w ↦ ρ t w * u t w ^ 2) = fun w ↦ (ρ t w * u t w) * u t w by ext; ring]
        exact ((hd_pu.deriv ▸ hd_pu).mul (contDiff_uncurry_hasDerivAt_snd h.u_contDiff t z)).deriv
      exact mul_left_cancel₀ hρtz_pos.ne' (by
        linear_combination h.momentum_eq t ht z - hd1 - hd2 - u t z * h.continuity_eq t ht z)
    have hcl_eq : deriv (fun s ↦ u s (η t x)) t + deriv (u t) (η t x) * u t (η t x) =
        -(interactionForce1D W' (densityMeasure (ρ t)) (η t x) +
          alignmentForce1D φ (densityMeasure (ρ t)) (u t) (η t x)) := by
      have hcl := isClosed_eq
        (((contDiff_uncurry_continuous_deriv_fst h.u_contDiff).comp
          ((continuous_const (y := t)).prodMk hηt_c)).add
          ((hux_c.comp ((continuous_const (y := t)).prodMk hηt_c)).mul (hut_c.comp hηt_c)))
        (((hF_c.comp hηt_c).add (hG_c.comp hηt_c)).neg)
      exact hcl.closure_subset_iff.2 heq_pos
        ((densityMeasure_support_eq_closure (h.rho_nonneg 0 le_rfl) hρ0_c) ▸ hx)
    have hF_lag : interactionForce1D W' (densityMeasure (ρ t)) (η t x) =
        ∫ y, W' (η t x - η t y) ∂densityMeasure (ρ 0) := by
      rw [interactionForce1D_apply, hmap t ht]
      refine integral_map hηt_c.measurable.aemeasurable ?_
      rw [← hmap t ht, densityMeasure_def]
      exact (hW'.aestronglyMeasurable.comp_measurePreserving
        (volume.measurePreserving_sub_left (η t x))).mono_ac (withDensity_absolutelyContinuous _ _)
    have hG_lag : alignmentForce1D φ (densityMeasure (ρ t)) (u t) (η t x) =
        ∫ y, φ |η t x - η t y| * (v t x - v t y) ∂densityMeasure (ρ 0) := by
      rw [alignmentForce1D_apply, hmap t ht]
      exact integral_map hηt_c.measurable.aemeasurable
        (((measurable_phi_abs ((isCommWeight1D_iff φ).1 hφ).1).comp
          (measurable_const.sub measurable_id)).mul
          (measurable_const.sub hut_c.measurable)).aestronglyMeasurable
    have hdv := contDiff_uncurry_comp_hasDerivAt h.u_contDiff (hη_dt t ht x)
    rw [hcl_eq, hF_lag, hG_lag, neg_add] at hdv; simpa [sub_eq_add_neg] using hdv
  exact ⟨{
    rho0_nonneg := h.rho_nonneg 0 le_rfl
    rho0_cont := hρ_c.comp (continuous_const.prodMk continuous_id)
    rho0_mass := h.rho0_mass, eta_zero := hη0, eta_cont := hη_c
    v_cont := hu_c.comp (continuous_fst.prodMk hη_c)
    eta_deriv_x := ⟨fun t x ↦ deriv (η t) x, hηx_c, hηx_pos,
      fun t _ x ↦ contDiff_uncurry_hasDerivAt_snd hη_c1 t x⟩
    hasDerivAt_eta := hη_dt, hasDerivAt_v := hhasDerivAt_v },
    hmap, hprob, hsupp_eq, hη_mono, fun t ht ↦ ⟨(hη_mono t ht).injective, hη_surj t ht⟩⟩

private theorem lagrangian1D_compact_bounds {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ A > 0, ∃ Mρ ≥ 0, ∃ Mv ≥ 0, ∃ R ≥ 0, ∃ c₀ > 0,
      (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A ∧
      (∀ y, ρ₀ y ≤ Mρ) ∧
      (∀ t ∈ Set.Icc a b, ∀ y ∈ (densityMeasure ρ₀).support, |v t y| ≤ Mv) ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ (densityMeasure ρ₀).support,
        ∀ y ∈ (densityMeasure ρ₀).support, |η t x - η t y| ≤ R) ∧
      (∀ t ∈ Set.Icc a b, ∀ y ∈ Set.Icc (-A) A, c₀ ≤ deriv (η t) y) := by
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  obtain ⟨_, _, Mρ, hMρ_nn, _, hρ_le⟩ := compact_density_bounds h.rho0_nonneg h.rho0_cont hS_comp
  obtain ⟨A₀, hA₀⟩ := hS_comp.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max A₀ 0 + 1
  have hA_pos : 0 < A := by positivity
  have hS_sub : (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A := fun y hy ↦ by
    have : |y| ≤ A₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hA₀ hy
    exact abs_le.1 (this.trans (by linarith [le_max_left A₀ 0]))
  have hKS : IsCompact (Set.Icc a b ×ˢ (densityMeasure ρ₀).support) := isCompact_Icc.prod hS_comp
  obtain ⟨Mv₀, hMv₀⟩ := hKS.exists_bound_of_continuousOn h.v_cont.continuousOn
  obtain ⟨Mη₀, hMη₀⟩ := hKS.exists_bound_of_continuousOn h.eta_cont.continuousOn
  obtain ⟨ηx, hηx_c, hηx_pos, hηx_d⟩ := h.eta_deriv_x
  have hne : (Set.Icc a b ×ˢ Set.Icc (-A) A).Nonempty :=
    ⟨(a, 0), ⟨le_rfl, hab⟩, ⟨neg_nonpos.2 hA_pos.le, hA_pos.le⟩⟩
  obtain ⟨⟨t₀, y₀⟩, ⟨ht₀, _⟩, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hηx_c.continuousOn
  refine ⟨A, hA_pos, Mρ, hMρ_nn, max Mv₀ 0, le_max_right _ _, 2 * max Mη₀ 0, by positivity,
    ηx t₀ y₀, hηx_pos t₀ (ha.trans ht₀.1) y₀, hS_sub, hρ_le,
    fun t ht y hy ↦ (by simpa [Real.norm_eq_abs] using hMv₀ (t, y) ⟨ht, hy⟩ : |v t y| ≤ Mv₀).trans
      (le_max_left _ _),
    fun t ht x hx y hy ↦ (abs_sub _ _).trans (by
      have hx' : |η t x| ≤ Mη₀ := by simpa [Real.norm_eq_abs] using hMη₀ (t, x) ⟨ht, hx⟩
      have hy' : |η t y| ≤ Mη₀ := by simpa [Real.norm_eq_abs] using hMη₀ (t, y) ⟨ht, hy⟩
      linarith [le_max_left Mη₀ 0]),
    fun t ht y hy ↦ by
      rw [(hηx_d t (ha.trans ht.1) y).deriv]
      exact hmin (show (t, y) ∈ Set.Icc a b ×ˢ Set.Icc (-A) A from ⟨ht, hy⟩)⟩

private theorem densityMeasure_pullback_lintegral_le {ρ₀ f f' : ℝ → ℝ} {Mρ R c₀ : ℝ}
    (hρc : Continuous ρ₀) (hMρ : ∀ y, ρ₀ y ≤ Mρ) (hMρ_nn : 0 ≤ Mρ) (hc₀ : 0 < c₀)
    (hf_m : Measurable f)
    (hf_d : ∀ y ∈ (densityMeasure ρ₀).support,
      HasDerivWithinAt f (f' y) (densityMeasure ρ₀).support y)
    (hf_inj : Set.InjOn f (densityMeasure ρ₀).support)
    (hf_img : f '' (densityMeasure ρ₀).support ⊆ Set.Icc (-R) R)
    (hf'_ge : ∀ y ∈ (densityMeasure ρ₀).support, c₀ ≤ |f' y|)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ y, ψ (f y) ∂(densityMeasure ρ₀) ≤
      ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ψ w := by
  set S : Set ℝ := (densityMeasure ρ₀).support
  have hS_m : MeasurableSet S := Measure.isClosed_support.measurableSet
  calc ∫⁻ y, ψ (f y) ∂(densityMeasure ρ₀)
      = ∫⁻ y in S, ψ (f y) ∂(densityMeasure ρ₀) := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_support (μ := densityMeasure ρ₀))]
    _ = ∫⁻ y in S, ENNReal.ofReal (ρ₀ y) * ψ (f y) := by
        rw [densityMeasure_def, restrict_withDensity hS_m,
          lintegral_withDensity_eq_lintegral_mul₀ hρc.measurable.ennreal_ofReal.aemeasurable
            (g := fun y ↦ ψ (f y)) (hψ.comp hf_m).aemeasurable]
        rfl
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

private theorem lagrangian1D_pullback_lintegral {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t x A Mρ R c₀ : ℝ} (ht : 0 ≤ t)
    (hS_sub : (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A)
    (hMρ : ∀ y, ρ₀ y ≤ Mρ) (hMρ_nn : 0 ≤ Mρ) (hc₀ : 0 < c₀)
    (hR : ∀ y ∈ (densityMeasure ρ₀).support, |η t x - η t y| ≤ R)
    (hderiv_ge : ∀ y ∈ Set.Icc (-A) A, c₀ ≤ deriv (η t) y)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ y, ψ (η t x - η t y) ∂(densityMeasure ρ₀) ≤
      ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ψ w := by
  obtain ⟨_, _, _, hηx_d⟩ := h.eta_deriv_x
  exact densityMeasure_pullback_lintegral_le (f := fun y ↦ η t x - η t y)
    (f' := fun y ↦ -deriv (η t) y) h.rho0_cont hMρ hMρ_nn hc₀
    (continuous_const.sub (h.eta_cont.comp (continuous_const.prodMk continuous_id))).measurable
    (fun y _ ↦ let hd := hηx_d t ht y; ((hd.deriv ▸ hd).const_sub (η t x)).hasDerivWithinAt)
    (fun _ _ _ _ heq ↦ (h.strictMono_eta ht).injective (by linarith))
    (by rintro _ ⟨y, hy, rfl⟩; exact abs_le.1 (hR y hy))
    (fun y hy ↦ by
      rw [abs_neg, abs_of_pos (hc₀.trans_le (hderiv_ge y (hS_sub hy)))]
      exact hderiv_ge y (hS_sub hy)) hψ

private theorem lagrangian1D_preimage_null {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t x A Mρ R c₀ : ℝ} (ht : 0 ≤ t)
    (hS_sub : (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A)
    (hMρ : ∀ y, ρ₀ y ≤ Mρ) (hMρ_nn : 0 ≤ Mρ) (hc₀ : 0 < c₀)
    (hR : ∀ y ∈ (densityMeasure ρ₀).support, |η t x - η t y| ≤ R)
    (hderiv_ge : ∀ y ∈ Set.Icc (-A) A, c₀ ≤ deriv (η t) y)
    {N : Set ℝ} (hN_m : MeasurableSet N) (hN_vol : volume N = 0) :
    (densityMeasure ρ₀) ((fun y ↦ η t x - η t y) ⁻¹' N) = 0 := by
  have h1 := lagrangian1D_pullback_lintegral h ht hS_sub hMρ hMρ_nn hc₀ hR hderiv_ge
    (measurable_const.indicator hN_m : Measurable (N.indicator fun _ ↦ (1 : ℝ≥0∞)))
  have hf_m : Measurable fun y ↦ η t x - η t y :=
    (continuous_const.sub (h.eta_cont.comp (continuous_const.prodMk continuous_id))).measurable
  have h2 : ∫⁻ y, (N.indicator fun _ ↦ (1 : ℝ≥0∞)) (η t x - η t y) ∂(densityMeasure ρ₀) =
      (densityMeasure ρ₀) ((fun y ↦ η t x - η t y) ⁻¹' N) := by
    rw [show (fun y ↦ (N.indicator fun _ ↦ (1 : ℝ≥0∞)) (η t x - η t y)) =
        ((fun y ↦ η t x - η t y) ⁻¹' N).indicator 1 from funext fun y ↦ by
          by_cases hy : η t x - η t y ∈ N <;> simp [hy],
      lintegral_indicator_one (hf_m hN_m)]
  have h3 : ∫⁻ w in Set.Icc (-R) R, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) w = 0 := by
    rw [lintegral_indicator hN_m, setLIntegral_one, Measure.restrict_apply hN_m]
    exact measure_mono_null Set.inter_subset_left hN_vol
  rw [h2, h3, mul_zero] at h1
  exact nonpos_iff_eq_zero.1 h1

private theorem lagrangian1D_enorm_comp_sub_le {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t x A Mρ R c₀ : ℝ} (ht : 0 ≤ t)
    (hS_sub : (densityMeasure ρ₀).support ⊆ Set.Icc (-A) A)
    (hMρ : ∀ y, ρ₀ y ≤ Mρ) (hMρ_nn : 0 ≤ Mρ) (hc₀ : 0 < c₀)
    (hR : ∀ y ∈ (densityMeasure ρ₀).support, |η t x - η t y| ≤ R)
    (hderiv_ge : ∀ y ∈ Set.Icc (-A) A, c₀ ≤ deriv (η t) y)
    {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g volume) :
    ∫⁻ y, ‖g (η t x - η t y)‖ₑ ∂(densityMeasure ρ₀) ≤
      ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ‖g w‖ₑ := by
  set g₀ := hgm.mk g
  obtain ⟨N, hN_sub, hN_m, hN_vol⟩ := exists_measurable_superset_of_null hgm.ae_eq_mk
  have hae : (fun y ↦ g (η t x - η t y)) =ᵐ[densityMeasure ρ₀] fun y ↦ g₀ (η t x - η t y) := by
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun y hy ↦ hN_sub (a := η t x - η t y) hy)
      (lagrangian1D_preimage_null h ht hS_sub hMρ hMρ_nn hc₀ hR hderiv_ge hN_m hN_vol)
  calc ∫⁻ y, ‖g (η t x - η t y)‖ₑ ∂(densityMeasure ρ₀)
      = ∫⁻ y, ‖g₀ (η t x - η t y)‖ₑ ∂(densityMeasure ρ₀) :=
        lintegral_congr_ae (hae.mono fun _ hy ↦ congrArg (‖·‖ₑ) hy)
    _ ≤ ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ‖g₀ w‖ₑ :=
        lagrangian1D_pullback_lintegral h ht hS_sub hMρ hMρ_nn hc₀ hR hderiv_ge
          hgm.stronglyMeasurable_mk.measurable.eNorm
    _ = ENNReal.ofReal (Mρ / c₀) * ∫⁻ w in Set.Icc (-R) R, ‖g w‖ₑ := by
        congr 1; exact lintegral_congr_ae
          (ae_restrict_of_ae (hgm.ae_eq_mk.mono fun _ hw ↦ congrArg (‖·‖ₑ) hw.symm))

private theorem integral_antisym_eq_zero {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {K : ℝ → ℝ → ℝ} (hK : Integrable (Function.uncurry K) (μ₀.prod μ₀))
    (hanti : ∀ x y, K y x = -K x y) : ∫ x, ∫ y, K x y ∂μ₀ ∂μ₀ = 0 := by
  have hswap := integral_integral_swap hK
  have hneg : ∫ y, ∫ x, K x y ∂μ₀ ∂μ₀ = -(∫ y, ∫ x, K y x ∂μ₀ ∂μ₀) := by
    rw [← integral_neg]; congr 1 with y; rw [← integral_neg]; congr 1 with x; exact hanti y x
  linarith

/-- Conservation of total momentum for 1D compactly supported Lagrangian solutions with odd locally
integrable interaction force `W'`. -/
theorem IsLagrangianSol1D.momentum_conserved {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW'_odd : ∀ r, W' (-r) = -W' r) (hW'_loc : LocallyIntegrable W' volume) :
    ∀ t ≥ 0, ∫ x, v t x ∂(densityMeasure ρ₀) = asympVelocity (densityMeasure ρ₀) (v 0) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hφw : IsCommWeight φ := ((isCommWeight1D_iff φ).1 hφ).1
  intro T hT; rw [asympVelocity_def]
  rcases hT.eq_or_lt with rfl | hTpos; · rfl
  obtain ⟨A, _, Mρ, hMρ_nn, Mv, _, R, _, c₀, hc₀, hS_sub, hMρ, hMv, hR, hderiv_ge⟩ :=
    lagrangian1D_compact_bounds h hcomp le_rfl hT
  have hW_intR : IntegrableOn W' (Set.Icc (-R) R) volume :=
    hW'_loc.integrableOn_isCompact isCompact_Icc
  have hφ_intR : IntegrableOn (fun w ↦ φ |w|) (Set.Icc (-R) R) volume :=
    integrableOn_phi_abs_Icc hφ R
  have hP_cont : ContinuousOn (fun t ↦ ∫ x, v t x ∂μ₀) (Set.Icc 0 T) :=
    continuousOn_of_dominated (bound := fun _ ↦ Mv)
      (fun _ _ ↦ (h.v_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t ht ↦ ae_mem_support.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hMv t ht x hx)
      (integrable_const _)
      (.of_forall fun _ ↦ (h.v_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  refine eq_of_continuousOn_Icc_hasDerivAt_zero hTpos hP_cont fun t₀ ht₀ ↦ ?_
  set δ : ℝ := min t₀ (T - t₀)
  have hball : Metric.ball t₀ δ ⊆ Set.Icc 0 T := fun s hs ↦ by
    have : |s - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    exact ⟨by linarith [(abs_lt.1 this).1, min_le_left t₀ (T - t₀)],
      by linarith [(abs_lt.1 this).2, min_le_right t₀ (T - t₀)]⟩
  set CW : ℝ := (Mρ / c₀) * (∫⁻ w in Set.Icc (-R) R, ‖W' w‖ₑ).toReal
  set Cφ : ℝ := (2 * Mv) * ((Mρ / c₀) * (∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ).toReal)
  have hW_bd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ μ₀.support, |∫ y, W' (η t x - η t y) ∂μ₀| ≤ CW :=
    fun t ht x hx ↦ by
      have h1 := (eNorm_integral_le_lintegral_eNorm _).trans
        (lagrangian1D_enorm_comp_sub_le h ht.1 hS_sub hMρ hMρ_nn hc₀ (hR t ht x hx)
          (hderiv_ge t ht) hW'_loc.aestronglyMeasurable)
      rw [← Real.norm_eq_abs, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      refine (ENNReal.toReal_mono
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_intR.2).ne h1).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hφ_enorm : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ μ₀.support,
      ∫⁻ y, ‖φ |η t x - η t y| * (v t x - v t y)‖ₑ ∂μ₀ ≤
        ENNReal.ofReal (2 * Mv) * (ENNReal.ofReal (Mρ / c₀) *
          ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ) := fun t ht x hx ↦ by
    have hlin := lagrangian1D_enorm_comp_sub_le h ht.1 hS_sub hMρ hMρ_nn hc₀ (hR t ht x hx)
      (hderiv_ge t ht) (measurable_phi_abs hφw).aestronglyMeasurable
    calc ∫⁻ y, ‖φ |η t x - η t y| * (v t x - v t y)‖ₑ ∂μ₀
        ≤ ∫⁻ y, ENNReal.ofReal (2 * Mv) * ‖φ |η t x - η t y|‖ₑ ∂μ₀ := by
          refine lintegral_mono_ae (ae_mem_support.mono fun y hy ↦ ?_)
          rw [eNorm_mul, mul_comm]
          have hdv : ‖v t x - v t y‖ₑ ≤ ENNReal.ofReal (2 * Mv) := by
            rw [← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal
              ((abs_sub _ _).trans (by linarith [hMv t ht x hx, hMv t ht y hy]))
          gcongr
      _ = ENNReal.ofReal (2 * Mv) * ∫⁻ y, ‖φ |η t x - η t y|‖ₑ ∂μ₀ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * Mv) * (ENNReal.ofReal (Mρ / c₀) *
            ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ) := by gcongr
  have hφ_bd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ μ₀.support,
      |∫ y, φ |η t x - η t y| * (v t x - v t y) ∂μ₀| ≤ Cφ := fun t ht x hx ↦ by
    have h1 := (eNorm_integral_le_lintegral_eNorm _).trans (hφ_enorm t ht x hx)
    rw [← Real.norm_eq_abs, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    refine (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_intR.2)).ne h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2.le⟩
  have hη₀_c : Continuous (η t₀) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hv₀_c : Continuous (v t₀) := h.v_cont.comp (continuous_const.prodMk continuous_id)
  have hK₁_int : Integrable (Function.uncurry fun x y ↦ W' (η t₀ x - η t₀ y)) (μ₀.prod μ₀) := by
    obtain ⟨N, hN_sub, hN_m, hN_vol⟩ :=
      exists_measurable_superset_of_null hW'_loc.aestronglyMeasurable.ae_eq_mk
    have hE_m : MeasurableSet ((fun p : ℝ × ℝ ↦ η t₀ p.1 - η t₀ p.2) ⁻¹' N) :=
      ((hη₀_c.measurable.comp measurable_fst).sub (hη₀_c.measurable.comp measurable_snd)) hN_m
    have hE_null : (μ₀.prod μ₀) ((fun p : ℝ × ℝ ↦ η t₀ p.1 - η t₀ p.2) ⁻¹' N) = 0 := by
      rw [Measure.prod_apply hE_m, lintegral_eq_zero_iff (measurable_measure_prodMk_left hE_m)]
      exact ae_mem_support.mono fun x hx ↦
        lagrangian1D_preimage_null h ht₀.1.le hS_sub hMρ hMρ_nn hc₀
          (hR t₀ ht₀_Icc x hx) (hderiv_ge t₀ ht₀_Icc) hN_m hN_vol
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x y ↦ W' (η t₀ x - η t₀ y)) (μ₀.prod μ₀) :=
      (hW'_loc.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        ((hη₀_c.measurable.comp measurable_fst).sub
          (hη₀_c.measurable.comp measurable_snd))).aestronglyMeasurable.congr
        (by rw [EventuallyEq, ae_iff]
            exact measure_mono_null (fun p hp ↦ hN_sub (a := η t₀ p.1 - η t₀ p.2) (Ne.symm hp))
              hE_null)
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
    calc ∫⁻ x, ∫⁻ y, ‖W' (η t₀ x - η t₀ y)‖ₑ ∂μ₀ ∂μ₀
        ≤ ∫⁻ _, ENNReal.ofReal (Mρ / c₀) * (∫⁻ w in Set.Icc (-R) R, ‖W' w‖ₑ) ∂μ₀ :=
          lintegral_mono_ae (ae_mem_support.mono fun x hx ↦
            lagrangian1D_enorm_comp_sub_le h ht₀.1.le hS_sub hMρ hMρ_nn hc₀ (hR t₀ ht₀_Icc x hx)
              (hderiv_ge t₀ ht₀_Icc) hW'_loc.aestronglyMeasurable)
      _ < ⊤ := by rw [lintegral_const, measure_univ, mul_one]
                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_intR.2
  have hK₂_int : Integrable
      (Function.uncurry fun x y ↦ φ |η t₀ x - η t₀ y| * (v t₀ x - v t₀ y)) (μ₀.prod μ₀) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x y ↦ φ |η t₀ x - η t₀ y| * (v t₀ x - v t₀ y)) (μ₀.prod μ₀) :=
      (((measurable_phi_abs hφw).comp ((hη₀_c.measurable.comp measurable_fst).sub
        (hη₀_c.measurable.comp measurable_snd))).mul
        ((hv₀_c.measurable.comp measurable_fst).sub
          (hv₀_c.measurable.comp measurable_snd))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
    calc ∫⁻ x, ∫⁻ y, ‖φ |η t₀ x - η t₀ y| * (v t₀ x - v t₀ y)‖ₑ ∂μ₀ ∂μ₀
        ≤ ∫⁻ _, ENNReal.ofReal (2 * Mv) * (ENNReal.ofReal (Mρ / c₀) *
            ∫⁻ w in Set.Icc (-R) R, ‖φ |w|‖ₑ) ∂μ₀ :=
          lintegral_mono_ae (ae_mem_support.mono fun x hx ↦ hφ_enorm t₀ ht₀_Icc x hx)
      _ < ⊤ := by rw [lintegral_const, measure_univ, mul_one]
                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_intR.2)
  have hI₁_int : Integrable (fun x ↦ -(∫ y, W' (η t₀ x - η t₀ y) ∂μ₀)) μ₀ :=
    hK₁_int.integral_prod_left.neg
  have hI₂_int : Integrable (fun x ↦ ∫ y, φ |η t₀ x - η t₀ y| * (v t₀ x - v t₀ y) ∂μ₀) μ₀ :=
    hK₂_int.integral_prod_left
  have hdv_zero : ∫ x, (-(∫ y, W' (η t₀ x - η t₀ y) ∂μ₀) -
      ∫ y, φ |η t₀ x - η t₀ y| * (v t₀ x - v t₀ y) ∂μ₀) ∂μ₀ = 0 := by
    rw [integral_sub hI₁_int hI₂_int, integral_neg,
      integral_antisym_eq_zero hK₁_int (fun x y ↦ by rw [← neg_sub, hW'_odd]),
      integral_antisym_eq_zero hK₂_int (fun x y ↦ by rw [abs_sub_comm]; ring)]
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := v)
    (F' := fun t x ↦ -(∫ y, W' (η t x - η t y) ∂μ₀) -
      ∫ y, φ |η t x - η t y| * (v t x - v t y) ∂μ₀)
    (bound := fun _ ↦ CW + Cφ) (Metric.ball_mem_nhds t₀ (lt_min ht₀.1 (sub_pos.2 ht₀.2)))
    (.of_forall fun _ ↦
      (h.v_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_of_continuous_compactSupport
      (isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp) hv₀_c)
    (hI₁_int.sub hI₂_int).aestronglyMeasurable
    (ae_mem_support.mono fun x hx t ht ↦ by
      rw [Real.norm_eq_abs]
      calc |-(∫ y, W' (η t x - η t y) ∂μ₀) - ∫ y, φ |η t x - η t y| * (v t x - v t y) ∂μ₀|
          ≤ |∫ y, W' (η t x - η t y) ∂μ₀| + |∫ y, φ |η t x - η t y| * (v t x - v t y) ∂μ₀| := by
            simpa [abs_neg] using abs_sub (-(∫ y, W' (η t x - η t y) ∂μ₀))
              (∫ y, φ |η t x - η t y| * (v t x - v t y) ∂μ₀)
        _ ≤ CW + Cφ := add_le_add (hW_bd t (hball ht) x hx) (hφ_bd t (hball ht) x hx))
    (integrable_const _)
    (ae_mem_support.mono fun x hx t ht ↦ h.hasDerivAt_v t (hball ht).1 x hx)).2
  rwa [hdv_zero] at hd

/-- Linear evolution of the center of mass for 1D compactly supported Lagrangian solutions with odd
locally integrable interaction force `W'`. -/
theorem IsLagrangianSol1D.centerOfMass_linear {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW'_odd : ∀ r, W' (-r) = -W' r) (hW'_loc : LocallyIntegrable W' volume) :
    ∀ t ≥ 0, ∫ x, η t x ∂(densityMeasure ρ₀) =
      centerOfMass (densityMeasure ρ₀) + t * asympVelocity (densityMeasure ρ₀) (v 0) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  intro T hT
  rcases hT.eq_or_lt with rfl | hTpos; · simp [h.eta_zero, centerOfMass_def]
  obtain ⟨_, _, _, _, Mv, _, _, _, _, _, _, _, hMv, _, _⟩ :=
    lagrangian1D_compact_bounds h hcomp le_rfl hT
  obtain ⟨Mη₀, hMη₀⟩ := (isCompact_Icc.prod hS_comp).exists_bound_of_continuousOn
    (s := Set.Icc 0 T ×ˢ μ₀.support) h.eta_cont.continuousOn
  have hC_cont : ContinuousOn (fun t ↦ ∫ x, η t x ∂μ₀) (Set.Icc 0 T) :=
    continuousOn_of_dominated (bound := fun _ ↦ max Mη₀ 0)
      (fun _ _ ↦ (h.eta_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t ht ↦ ae_mem_support.mono fun x hx ↦ (hMη₀ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _))
      (integrable_const _)
      (.of_forall fun _ ↦ (h.eta_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  set u_inf : ℝ := asympVelocity μ₀ (v 0)
  have hlin_cont : ContinuousOn (fun t : ℝ ↦ centerOfMass μ₀ + t * u_inf) (Set.Icc 0 T) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hEq := eq_of_continuousOn_Icc_hasDerivAt_zero hTpos
    (f := fun t ↦ (∫ x, η t x ∂μ₀) - (centerOfMass μ₀ + t * u_inf))
    (hC_cont.sub hlin_cont) fun t₀ ht₀ ↦ by
      set δ : ℝ := min t₀ (T - t₀)
      have hball : Metric.ball t₀ δ ⊆ Set.Icc 0 T := fun s hs ↦ by
        have : |s - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        exact ⟨by linarith [(abs_lt.1 this).1, min_le_left t₀ (T - t₀)],
          by linarith [(abs_lt.1 this).2, min_le_right t₀ (T - t₀)]⟩
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := η) (F' := v)
        (bound := fun _ ↦ Mv) (Metric.ball_mem_nhds t₀ (lt_min ht₀.1 (sub_pos.2 ht₀.2)))
        (.of_forall fun _ ↦
          (h.eta_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (integrable_of_continuous_compactSupport hS_comp
          (h.eta_cont.comp (continuous_const.prodMk continuous_id)))
        (h.v_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_mem_support.mono fun x hx t ht ↦ by rw [Real.norm_eq_abs]; exact hMv t (hball ht) x hx)
        (integrable_const _)
        (.of_forall fun x t ht ↦ h.hasDerivAt_eta t (hball ht).1 x)).2
      rw [h.momentum_conserved hcomp hφ hW'_odd hW'_loc t₀ ht₀.1.le] at hd
      have hlin : HasDerivAt (fun t : ℝ ↦ centerOfMass μ₀ + t * u_inf) u_inf t₀ := by
        rw [hasDerivAt_const_add_iff]
        simpa [one_mul] using (hasDerivAt_id t₀).mul_const u_inf
      have hsub := hd.fun_sub hlin
      simpa [u_inf, μ₀, sub_self] using hsub
  simp only [h.eta_zero, zero_mul, add_zero, ← centerOfMass_def, sub_self] at hEq
  exact sub_eq_zero.1 hEq

private theorem hasDerivWithinAt_integral_psiPrimitive {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ (densityMeasure ρ₀).support) :
    HasDerivWithinAt (fun s ↦ ∫ y, psiPrimitive φ (η s x - η s y) ∂(densityMeasure ρ₀))
      (∫ y, φ |η t x - η t y| * (v t x - v t y) ∂(densityMeasure ρ₀)) (Set.Ici 0) t := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hφw : IsCommWeight φ := ((isCommWeight1D_iff φ).1 hφ).1
  have hφ_nn : ∀ r ≥ 0, 0 ≤ φ r := ((isCommWeight_iff φ).1 hφw).1
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := ((isCommWeight_iff φ).1 hφw).2
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := continuous_psiPrimitive hφ
  set K : Set ℝ := Set.Icc (max 0 (t - 1)) (t + 1)
  have hKa : 0 ≤ max 0 (t - 1) := le_max_left _ _
  have htK : t ∈ K := ⟨max_le ht (by linarith), by linarith⟩
  obtain ⟨A, _, Mρ, hMρ_nn, Mv, _, _, _, c₀, hc₀, hS_sub, hMρ, hMv, _, hderiv_ge⟩ :=
    lagrangian1D_compact_bounds (b := t + 1) h hcomp hKa (max_le (by linarith) (by linarith))
  have hlower : ∀ s ∈ K, ∀ y ∈ μ₀.support, c₀ * |x - y| ≤ |η s x - η s y| := fun s hs y hy ↦ by
    obtain ⟨_, _, _, hηx_d⟩ := h.eta_deriv_x
    have hstep : ∀ u w, u ∈ μ₀.support → w ∈ μ₀.support → u < w → c₀ * (w - u) ≤ η s w - η s u :=
      fun u w hu hw hlt ↦ by
        obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (η s) (fun z ↦ deriv (η s) z) hlt
          (h.eta_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun z _ ↦ let hd := hηx_d s (hKa.trans hs.1) z; hd.deriv ▸ hd)
        exact (le_div_iff₀ (sub_pos.2 hlt)).1 (hsl ▸ hderiv_ge s hs ξ
          ⟨(hS_sub hu).1.trans hξ.1.le, hξ.2.le.trans (hS_sub hw).2⟩)
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.2 hlt),
        abs_of_pos (sub_pos.2 (h.strictMono_eta (hKa.trans hs.1) hlt))]
      exact hstep y x hy hx hlt
    · simp
    · rw [abs_sub_comm x y, abs_sub_comm (η s x) (η s y), abs_of_pos (sub_pos.2 hgt),
        abs_of_pos (sub_pos.2 (h.strictMono_eta (hKa.trans hs.1) hgt))]
      exact hstep x y hx hy hgt
  have htime_lip : ∀ s ∈ K, ∀ y ∈ μ₀.support,
      |(η s x - η s y) - (η t x - η t y)| ≤ (2 * Mv) * |s - t| := fun s hs y hy ↦ by
    have hgd : ∀ τ ∈ K, HasDerivAt (fun τ ↦ η τ x - η τ y) (v τ x - v τ y) τ := fun τ hτ ↦
      (h.hasDerivAt_eta τ (hKa.trans hτ.1) x).fun_sub (h.hasDerivAt_eta τ (hKa.trans hτ.1) y)
    have hbd : ∀ τ ∈ K, ‖v τ x - v τ y‖ ≤ 2 * Mv := fun τ hτ ↦ by
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [hMv τ hτ x hx, hMv τ hτ y hy])
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.2 hts)]
      simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun τ hτ ↦ (hgd τ (Set.Icc_subset_Icc htK.1 hs.2 hτ)).hasDerivWithinAt)
        (fun τ hτ ↦ hbd τ (Set.Icc_subset_Icc htK.1 hs.2 (Set.Ico_subset_Icc_self hτ)))
        s ⟨hts, le_rfl⟩
    · rw [abs_sub_comm (η s x - η s y) (η t x - η t y), abs_sub_comm s t,
        abs_of_nonneg (sub_nonneg.2 hst)]
      simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun τ hτ ↦ (hgd τ (Set.Icc_subset_Icc hs.1 htK.2 hτ)).hasDerivWithinAt)
        (fun τ hτ ↦ hbd τ (Set.Icc_subset_Icc hs.1 htK.2 (Set.Ico_subset_Icc_self hτ)))
        t ⟨hst, le_rfl⟩
  set bound : ℝ → ℝ := fun y ↦ (2 * Mv) * φ (c₀ * |x - y|)
  have hbound_int : Integrable bound μ₀ := by
    have hbeq : bound = fun y ↦ (2 * Mv) * φ |c₀ * (x - y)| := funext fun y ↦ by
      simp only [bound, abs_mul, abs_of_pos hc₀]
    have hmeas_b : Measurable bound := by
      rw [hbeq]
      exact measurable_const.mul ((measurable_phi_abs hφw).comp
        (measurable_const.mul (measurable_const.sub measurable_id)))
    refine ⟨hmeas_b.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hbeq]
    have hpull := densityMeasure_pullback_lintegral_le (f := fun y ↦ c₀ * (x - y))
      (f' := fun _ ↦ -c₀) (R := c₀ * (2 * A)) h.rho0_cont hMρ hMρ_nn hc₀
      (measurable_const.mul (measurable_const.sub measurable_id))
      (fun y _ ↦ by
        simpa using (((hasDerivAt_id y).const_sub x).const_mul c₀).hasDerivWithinAt)
      (fun _ _ _ _ heq ↦ by linarith [mul_left_cancel₀ hc₀.ne' heq])
      (by rintro _ ⟨y, hy, rfl⟩
          have hxy : |x - y| ≤ 2 * A := (abs_sub _ _).trans
            (by linarith [abs_le.2 (hS_sub hx), abs_le.2 (hS_sub hy)])
          exact abs_le.1 (by
            rw [abs_mul, abs_of_pos hc₀]
            exact mul_le_mul_of_nonneg_left hxy hc₀.le))
      (fun _ _ ↦ by rw [abs_neg, abs_of_pos hc₀])
      (ψ := fun w ↦ ‖(2 * Mv) * φ |w|‖ₑ) (measurable_const.mul (measurable_phi_abs hφw)).eNorm
    exact hpull.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((integrableOn_phi_abs_Icc hφ (c₀ * (2 * A))).const_mul (2 * Mv)).2)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : slope (fun τ ↦ ∫ y, psiPrimitive φ (η τ x - η τ y) ∂μ₀) t =
      fun s ↦ ∫ y, slope (fun τ ↦ psiPrimitive φ (η τ x - η τ y)) t s ∂μ₀ := funext fun s ↦ by
    have hi : ∀ τ : ℝ, Integrable (fun y ↦ psiPrimitive φ (η τ x - η τ y)) μ₀ := fun τ ↦
      integrable_of_continuous_compactSupport hS_comp
        (hΨ_c.comp (continuous_const.sub (h.eta_cont.comp (continuous_const.prodMk continuous_id))))
    simp only [slope_def_field]; rw [← integral_sub (hi s) (hi t), integral_div]
  rw [hslope_eq]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine .of_forall fun s ↦ ?_
    have hc : Continuous fun y ↦ slope (fun τ ↦ psiPrimitive φ (η τ x - η τ y)) t s := by
      simp only [slope_def_field]
      exact ((hΨ_c.comp (continuous_const.sub
          (h.eta_cont.comp (continuous_const.prodMk continuous_id)))).sub
        (hΨ_c.comp (continuous_const.sub
          (h.eta_cont.comp (continuous_const.prodMk continuous_id))))).div_const _
    exact hc.aestronglyMeasurable
  · have hmemK : K ∈ 𝓝[Set.Ici (0 : ℝ) \ {t}] t :=
      nhdsWithin_mono t Set.sdiff_subset (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ici (0 : ℝ))
          (Ioo_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)))
        fun s ⟨hs1, hs2⟩ ↦ ⟨max_le hs1 hs2.1.le, hs2.2.le⟩)
    filter_upwards [hmemK, self_mem_nhdsWithin] with s hsK hs_mem
    filter_upwards [ae_mem_support (μ := μ₀),
      show ∀ᵐ y ∂μ₀, y ≠ x by rw [ae_iff]; simp] with y hy hyx
    set a : ℝ := η t x - η t y; set b : ℝ := η s x - η s y
    have hpsi_diff : psiPrimitive φ b - psiPrimitive φ a = ∫ r in a..b, φ |r| := by
      rw [psiPrimitive_apply, psiPrimitive_apply,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_phi_abs hφ 0 a) (intervalIntegrable_phi_abs hφ a b)]
      ring
    have hr_bd : ∀ r ∈ Set.uIcc a b, ‖φ |r|‖ ≤ φ (c₀ * |x - y|) := fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _ (abs_nonneg _))]
      have hdpos : 0 < c₀ * |x - y| := mul_pos hc₀ (abs_pos.2 (sub_ne_zero.2 hyx.symm))
      have ha_ge := hlower t htK y hy; have hb_ge := hlower s hsK y hy
      have hr_ge : c₀ * |x - y| ≤ |r| := by
        rcases lt_or_gt_of_ne hyx with hlt | hgt
        · rw [abs_of_pos (sub_pos.2 (h.strictMono_eta ht hlt))] at ha_ge
          rw [abs_of_pos (sub_pos.2 (h.strictMono_eta (hKa.trans hsK.1) hlt))] at hb_ge
          exact ((le_min ha_ge hb_ge).trans hr.1).trans (le_abs_self r)
        · rw [abs_of_neg (sub_neg.2 (h.strictMono_eta ht hgt))] at ha_ge
          rw [abs_of_neg (sub_neg.2 (h.strictMono_eta (hKa.trans hsK.1) hgt))] at hb_ge
          have hle : r ≤ -(c₀ * |x - y|) := hr.2.trans (max_le (by linarith) (by linarith))
          exact (show c₀ * |x - y| ≤ -r by linarith).trans (neg_le_abs r)
      exact hφ_anti hdpos (hdpos.trans_le hr_ge) hr_ge
    rw [slope_def_field, Real.norm_eq_abs, abs_div,
      div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs_mem.2))]
    calc |psiPrimitive φ b - psiPrimitive φ a|
        ≤ φ (c₀ * |x - y|) * |b - a| := by
          rw [hpsi_diff]
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun r ↦ φ |r|) (a := a) (b := b) (C := φ (c₀ * |x - y|))
            (fun r hr ↦ hr_bd r (Set.uIoc_subset_uIcc hr))
      _ ≤ φ (c₀ * |x - y|) * ((2 * Mv) * |s - t|) :=
          mul_le_mul_of_nonneg_left (htime_lip s hsK y hy) (hφ_nn _ (by positivity))
      _ = bound y * |s - t| := by simp only [bound]; ring
  · set B : Set ℝ := {x} ∪ {y : ℝ | |η t x - η t y| ∈ {r : ℝ | 0 < r ∧ ¬ ContinuousAt φ r}}
    have hB_cnt : B.Countable := (Set.countable_singleton x).union
      (((countable_not_continuousAt_phi_pos hφw).biUnion fun r _ ↦
        ((Set.countable_singleton (η t x - r)).preimage (h.strictMono_eta ht).injective).union
          ((Set.countable_singleton (η t x + r)).preimage
            (h.strictMono_eta ht).injective)).mono fun y hy ↦ by
        refine Set.mem_iUnion₂.2 ⟨|η t x - η t y|, hy, ?_⟩
        rcases le_total (η t y) (η t x) with hle | hle
        · left; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          have habs : |η t x - η t y| = η t x - η t y := abs_of_nonneg (sub_nonneg.2 hle)
          linarith
        · right; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          have habs : |η t x - η t y| = -(η t x - η t y) := abs_of_nonpos (sub_nonpos.2 hle)
          linarith)
    filter_upwards [show ∀ᵐ y ∂μ₀, y ∉ B by rw [ae_iff]; simpa using hB_cnt.measure_zero μ₀]
      with y hyB
    have hr_ne : η t x - η t y ≠ 0 :=
      sub_ne_zero.2 fun hEq ↦ hyB (Or.inl ((h.strictMono_eta ht).injective hEq.symm))
    have hcont_abs : ContinuousAt (fun r : ℝ ↦ φ |r|) (η t x - η t y) :=
      (by_contra fun hnc ↦ hyB (Or.inr ⟨abs_pos.2 hr_ne, hnc⟩) : ContinuousAt φ _).comp
        continuous_abs.continuousAt
    have hPsi_d : HasDerivAt (psiPrimitive φ) (φ |η t x - η t y|) (η t x - η t y) := by
      rw [psiPrimitive_def]
      exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_phi_abs hφ 0 _)
        (measurable_phi_abs hφw).stronglyMeasurable.stronglyMeasurableAtFilter hcont_abs
    exact (hasDerivAt_iff_tendsto_slope.1
      (hPsi_d.comp t ((h.hasDerivAt_eta t ht x).fun_sub (h.hasDerivAt_eta t ht y)))).mono_left
      (nhdsWithin_mono t fun _ hs ↦ hs.2)

/-- Right/domain derivative on `[0, ∞)` of the auxiliary variable `ω(t, x)` along characteristics:
`∂_t ω(t, x) = -∫ W'(η(t, x) - η(t, y)) dμ₀(y)` for all `t ≥ 0` and `x ∈ supp(μ₀)`. -/
theorem IsLagrangianSol1D.hasDerivWithinAt_auxOmega {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ (densityMeasure ρ₀).support) :
    HasDerivWithinAt (fun s ↦ auxOmega φ (densityMeasure ρ₀) η v s x)
      (-(∫ y, W' (η t x - η t y) ∂(densityMeasure ρ₀))) (Set.Ici 0) t := by
  rw [show (fun s ↦ auxOmega φ (densityMeasure ρ₀) η v s x) =
      fun s ↦ v s x + ∫ y, psiPrimitive φ (η s x - η s y) ∂(densityMeasure ρ₀) from
    funext fun s ↦ auxOmega_apply _ _ _ _ s x]
  simpa [sub_add_cancel] using (h.hasDerivAt_v t ht x hx).hasDerivWithinAt.fun_add
    (hasDerivWithinAt_integral_psiPrimitive h hcomp hφ ht hx)

/-- Time derivative of the auxiliary variable `ω(t, x)` for all `t > 0` and `x ∈ supp(μ₀)`. -/
theorem IsLagrangianSol1D.hasDerivAt_auxOmega {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ (densityMeasure ρ₀).support) :
    HasDerivAt (fun s ↦ auxOmega φ (densityMeasure ρ₀) η v s x)
      (-(∫ y, W' (η t x - η t y) ∂(densityMeasure ρ₀))) t :=
  (h.hasDerivWithinAt_auxOmega hcomp hφ ht.le hx).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of `t ↦ auxOmega φ (densityMeasure ρ₀) η v t x` on `[0, ∞)` for `x ∈ supp(μ₀)`. -/
theorem IsLagrangianSol1D.continuousOn_auxOmega {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    {x : ℝ} (hx : x ∈ (densityMeasure ρ₀).support) :
    ContinuousOn (fun s ↦ auxOmega φ (densityMeasure ρ₀) η v s x) (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_auxOmega hcomp hφ ht hx).continuousWithinAt

/-- Time derivative of the perturbed Coulomb--quadratic flow map `η̃(t, x)` for all `t ≥ 0`. -/
theorem IsLagrangianSol1D.hasDerivAt_tildeEtaCoulomb {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s ↦ tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η s x)
      (v t x - asympVelocity (densityMeasure ρ₀) (v 0)) t := by
  rw [show (fun s ↦ tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η s x) =
      fun s ↦ η s x - (centerOfMass (densityMeasure ρ₀) +
        s * asympVelocity (densityMeasure ρ₀) (v 0) + etaRef (densityMeasure ρ₀) x) from
    funext fun _ ↦ by simp [tildeEtaCoulomb_apply, etaAsympCoulomb_apply]]
  have hlin : HasDerivAt (fun s ↦ centerOfMass (densityMeasure ρ₀) +
      s * asympVelocity (densityMeasure ρ₀) (v 0) + etaRef (densityMeasure ρ₀) x)
      (asympVelocity (densityMeasure ρ₀) (v 0)) t := by
    rw [hasDerivAt_add_const_iff, hasDerivAt_const_add_iff]
    simpa [one_mul] using (hasDerivAt_id t).mul_const (asympVelocity (densityMeasure ρ₀) (v 0))
  exact (h.hasDerivAt_eta t ht x).fun_sub hlin

/-- Right/domain derivative on `[0, ∞)` of the perturbed auxiliary variable `ω̃(t, x)` in the 1D
Coulomb--quadratic case: `∂_t ω̃(t, x) = -η̃(t, x)` for all `t ≥ 0` and `x ∈ supp(μ₀)`. -/
theorem IsLagrangianSol1D.hasDerivWithinAt_tildeOmegaCoulomb {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ (densityMeasure ρ₀).support) :
    HasDerivWithinAt (fun s ↦ tildeOmegaCoulomb φ (densityMeasure ρ₀) η v s x)
      (-tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η t x) (Set.Ici 0) t := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS_comp := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hΨ_c : Continuous (psiPrimitive φ) := continuous_psiPrimitive hφ
  have hsplit : (fun s ↦ tildeOmegaCoulomb φ μ₀ η v s x) =
      fun s ↦ auxOmega φ μ₀ η v s x -
        ∫ y, psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y) ∂μ₀ := funext fun s ↦ by
    have hi1 : Integrable (fun y ↦ psiPrimitive φ (η s x - η s y)) μ₀ :=
      integrable_of_continuous_compactSupport hS_comp
        (hΨ_c.comp (continuous_const.sub (h.eta_cont.comp (continuous_const.prodMk continuous_id))))
    have hi2 : Integrable (fun y ↦ psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y)) μ₀ :=
      integrable_of_continuous_compactSupport hS_comp
        (hΨ_c.comp (continuous_const.sub etaRef_continuous))
    rw [tildeOmegaCoulomb_apply, auxOmega_apply, integral_sub hi1 hi2]; ring
  rw [hsplit]
  have hd := (h.hasDerivWithinAt_auxOmega hcomp hφ ht hx).fun_sub
    (hasDerivWithinAt_const t (Set.Ici 0) (∫ y, psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ y) ∂μ₀))
  rw [sub_zero] at hd
  have hforce : -(∫ y, coulombQuadDeriv (η t x - η t y) ∂μ₀) =
      -tildeEtaCoulomb μ₀ (v 0) η t x := by
    congr 1
    have hη_int : Integrable (η t) μ₀ := integrable_of_continuous_compactSupport hS_comp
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
        (measurable_real_sign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact abs_real_sign_le_one _)
    rw [show (fun y ↦ coulombQuadDeriv (η t x - η t y)) =
        fun y ↦ (η t x - η t y) - Real.sign (x - y) from
          funext fun y ↦ by rw [coulombQuadDeriv_apply, hsgn_eq y],
      integral_sub hdiff_int hsgn_int,
      integral_sub (integrable_const _) hη_int, integral_const, probReal_univ, one_smul,
      h.centerOfMass_linear hcomp hφ coulombQuadDeriv_neg locallyIntegrable_coulombQuadDeriv t ht,
      integral_sign_sub_eq_etaRef, tildeEtaCoulomb_apply, etaAsympCoulomb_apply]
    ring
  rwa [hforce] at hd

/-- Time derivative of the perturbed auxiliary variable `ω̃(t, x)` in the 1D Coulomb--quadratic
case for all `t > 0` and `x ∈ supp(μ₀)`. -/
theorem IsLagrangianSol1D.hasDerivAt_tildeOmegaCoulomb {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) {t x : ℝ} (ht : 0 < t) (hx : x ∈ (densityMeasure ρ₀).support) :
    HasDerivAt (fun s ↦ tildeOmegaCoulomb φ (densityMeasure ρ₀) η v s x)
      (-tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η t x) t :=
  (h.hasDerivWithinAt_tildeOmegaCoulomb hcomp hφ ht.le hx).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of `t ↦ tildeOmegaCoulomb φ (densityMeasure ρ₀) η v t x` on `[0, ∞)` for
`x ∈ supp(μ₀)`. -/
theorem IsLagrangianSol1D.continuousOn_tildeOmegaCoulomb {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) {x : ℝ} (hx : x ∈ (densityMeasure ρ₀).support) :
    ContinuousOn (fun s ↦ tildeOmegaCoulomb φ (densityMeasure ρ₀) η v s x) (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_tildeOmegaCoulomb hcomp hφ ht hx).continuousWithinAt

/-- Zero mean property `∫ x, η̃(t, x) dμ₀(x) = 0` for the perturbed 1D Coulomb--quadratic flow. -/
theorem IsLagrangianSol1D.integral_tildeEtaCoulomb_eq_zero {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW'_odd : ∀ r, W' (-r) = -W' r) (hW'_loc : LocallyIntegrable W' volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, tildeEtaCoulomb (densityMeasure ρ₀) (v 0) η t x ∂(densityMeasure ρ₀) = 0 := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hη_int : Integrable (η t) μ₀ := integrable_of_continuous_compactSupport
    (isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp)
    (h.eta_cont.comp (continuous_const.prodMk continuous_id))
  have hshift_int :
      Integrable (fun x ↦ η t x - (centerOfMass μ₀ + t * asympVelocity μ₀ (v 0))) μ₀ :=
    hη_int.sub (integrable_const _)
  have href_int : Integrable (etaRef μ₀) μ₀ :=
    Integrable.mono' (integrable_const (1 : ℝ)) etaRef_continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_le]; exact etaRef_mem_Icc x)
  rw [show (fun x ↦ tildeEtaCoulomb μ₀ (v 0) η t x) =
      fun x ↦ (η t x - (centerOfMass μ₀ + t * asympVelocity μ₀ (v 0))) - etaRef μ₀ x from
    funext fun _ ↦ by simp [tildeEtaCoulomb_apply, etaAsympCoulomb_apply]; ring,
    integral_sub hshift_int href_int,
    integral_sub hη_int (integrable_const _), integral_const, probReal_univ, one_smul,
    h.centerOfMass_linear hcomp hφ hW'_odd hW'_loc t ht, integral_etaRef_eq_zero]
  ring

end Papers.arxiv_2510_14123

end
