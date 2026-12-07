module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2507_10359.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Metric Derivatives, Semicontinuity, and Extreme Points (`arXiv:2507.10359`)

This module formalizes Appendix A, Appendix B (Lemmas 1 and 2), and Formalization Notes 2 and 3
from Bertrand and Laville, *Dynamic off-the-grid untangling of curves by Riemannian metric*
(`arXiv:2507.10359`), using only standard Lean axioms.

## Main results

* `metricDerivative_is_optimal`: optimality of the metric derivative for absolutely continuous
  curves on `[0, 1]` (Appendix A).
* `metricDerivative_euclidean_eq` and `metricDerivative_riemannian_eq`: equality of the metric
  derivative with the norm of the velocity on normed spaces and smooth Riemannian manifolds
  (Appendix A, Lemma).
* `erratum_geodesic_distance_sq`: counterexample on `ℝ` showing that the infimum of the squared
  speed integral equals `dist(p, q)²` rather than `dist(p, q)` (Formalization Note 2).
* `lowerSemicontinuous_eVariationOn_curveSpace`, `lowerSemicontinuous_lengthWeight`,
  `lengthWeight_eq_integral_of_ac`, and `lowerSemicontinuous_actionWeight`: lower semicontinuity
  of the `L^1` length and `L^2` Benamou–Brenier action weights (Appendix B, Lemma 1).
* `erratum_lsc_proof_partition_sup_diverges`: divergence of the divided-difference partition
  supremum in the paper's proof sketch of Lemma 1 (Formalization Note 3).
* `unitWeightBall`, `isClosed_unitWeightBall`, `convex_toWeakDualBC_unitWeightBall`, and
  `extremePoints_unitWeightBall`: closedness, convexity, and complete characterization of the
  extreme points of the weighted unit ball `D` (Appendix B, Lemma 2).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Papers.arxiv_2507_10359

/-! ### Appendix A: Metric derivative, Euclidean and Riemannian cases, and Formalization Note 2 -/

/-- Optimality of the metric derivative on `[0, 1]` (Appendix A): for any absolutely continuous
curve `γ` on `[0, 1]`, `TauCeti.metricDerivative γ` satisfies the integral distance bound and is
almost everywhere bounded above by every integrable measurable upper gradient `ζ`. -/
theorem metricDerivative_is_optimal {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      edist (γ s) (γ t) ≤ ∫⁻ u in Set.uIoc s t, TauCeti.metricDerivative γ u) ∧
    (∀ ζ : ℝ → ℝ≥0∞, Measurable ζ →
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, ζ u ≠ ⊤ →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        edist (γ s) (γ t) ≤ ∫⁻ u in Set.uIoc s t, ζ u) →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), TauCeti.metricDerivative γ t ≤ ζ t) := by
  refine ⟨fun s hs t ht ↦ ?_, fun ζ hζ hfin hbound ↦ ?_⟩
  · rw [← Set.uIcc_of_le zero_le_one] at hs ht
    exact hγ.edist_le_lintegral_metricDerivative hs ht
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hfin' : ∫⁻ u in Set.uIoc (0 : ℝ) 1, ζ u ≠ ⊤ := by rwa [Set.uIoc_of_le zero_le_one]
    have hbound' : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        edist (γ s) (γ t) ≤ ∫⁻ u in Set.uIoc s t, ζ u := by
      simpa only [Set.uIcc_of_le zero_le_one] using hbound
    filter_upwards [TauCeti.ae_metricDerivative_le hζ.aemeasurable hfin' hbound'] with t ht htIcc
    exact ht (by rwa [Set.uIcc_of_le zero_le_one])

/-- Euclidean case of the Appendix A lemma: for a curve differentiable at `t` in a seminormed
real vector space, the metric derivative equals the extended norm of the derivative. -/
theorem metricDerivative_euclidean_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt γ v t) :
    TauCeti.metricDerivative γ t = ‖v‖ₑ :=
  h.metricDerivative_eq

/-- Riemannian case of the Appendix A lemma: on a smooth finite-dimensional boundaryless
Riemannian manifold equipped with its induced Riemannian metric, the metric derivative of a
curve differentiable at `t` equals the Riemannian norm of its velocity `curveVelocity I γ t`. -/
theorem metricDerivative_riemannian_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [EMetricSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    TauCeti.metricDerivative γ t = ‖TauCeti.Manifold.curveVelocity I γ t‖ₑ := by
  set p : M := γ t with hp_def
  obtain ⟨r, _hr, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p
  set φ : ℝ → TangentSpace I p :=
    fun s ↦ TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r) (γ s)
  have hφ_t : φ t = 0 := hU.riemannianLog_self
  have hlog_diff : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p)
      (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r)) p :=
    hU.mdifferentiableAt_riemannianLog hU.self_mem_image
  have hφ_diff : DifferentiableAt ℝ φ t :=
    mdifferentiableAt_iff_differentiableAt.mp (hlog_diff.comp t hγ)
  have hderiv_eq : deriv φ t = TauCeti.Manifold.curveVelocity I γ t := by
    have h1 : deriv φ t =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) φ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
      rw [← TauCeti.Manifold.curveVelocity_eq_deriv (γ := φ) (t := t),
        TauCeti.Manifold.curveVelocity_apply]
      rfl
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) φ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
        mfderiv I 𝓘(ℝ, TangentSpace I p)
          (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r)) p
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
      DFunLike.congr_fun (mfderiv_comp t hlog_diff hγ) (1 : TangentSpace 𝓘(ℝ, ℝ) t)
    have h3 : mfderiv I 𝓘(ℝ, TangentSpace I p)
        (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r)) p
        (TauCeti.Manifold.curveVelocity I γ t) =
        (TauCeti.Manifold.curveVelocity I γ t : TangentSpace I p) := by
      have hid := hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hU.zero_mem
      have happ := DFunLike.congr_fun hid (TauCeti.Manifold.curveVelocity I γ t)
      change mfderiv I 𝓘(ℝ, TangentSpace I p)
        (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r))
        (TauCeti.Manifold.riemannianExp I M p 0)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) 0
          (TauCeti.Manifold.curveVelocity I γ t)) =
        TauCeti.Manifold.curveVelocity I γ t at happ
      rw [TauCeti.Manifold.mfderiv_riemannianExp_apply_zero,
        TauCeti.Manifold.riemannianExp_zero] at happ
      exact happ
    rw [h1, h2]
    change mfderiv I 𝓘(ℝ, TangentSpace I p)
      (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r)) p
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = TauCeti.Manifold.curveVelocity I γ t
    rw [← TauCeti.Manifold.curveVelocity_apply, h3]
  have hφ_hasDeriv : HasDerivAt φ (TauCeti.Manifold.curveVelocity I γ t) t := by
    rw [← hderiv_eq]
    exact hφ_diff.hasDerivAt
  have hev : ∀ᶠ s in 𝓝[≠] t,
      edist (φ s) (φ t) / edist s t = edist (γ s) (γ t) / edist s t := by
    have hmem : ∀ᶠ s in 𝓝 t,
        γ s ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r :=
      hγ.continuousAt.eventually hU.image_mem_nhds
    filter_upwards [nhdsWithin_le_nhds hmem] with s hs
    have hed : edist p (γ s) = ‖φ s‖ₑ :=
      hU.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hs
    rw [edist_comm (γ s) (γ t), ← hp_def, hed, hφ_t, edist_zero_right]
  exact TauCeti.metricDerivative_eq_of_tendsto (hφ_hasDeriv.tendsto_edist_div.congr' hev)

/-- Formalization Note 2 (Section 3.2, geodesic distance equation): on `ℝ` with `p = 0` and `q = 2`,
the infimum of the squared-speed integral `∫₀¹ |γ'|(t)² dt` over `AC([0, 1], ℝ)` curves joining `0`
to `2` equals `4 = edist 0 2 ^ 2`, which strictly differs from `edist 0 2 = 2`. -/
theorem erratum_geodesic_distance_sq :
    (⨅ (γ : ℝ → ℝ) (_ : AbsolutelyContinuousOnInterval γ 0 1)
        (_ : γ 0 = 0) (_ : γ 1 = 2), TauCeti.curveAction 2 γ 0 1) =
      edist (0 : ℝ) 2 ^ 2 ∧
    (⨅ (γ : ℝ → ℝ) (_ : AbsolutelyContinuousOnInterval γ 0 1)
        (_ : γ 0 = 0) (_ : γ 1 = 2), TauCeti.curveAction 2 γ 0 1) ≠
      edist (0 : ℝ) 2 := by
  have hlin_lip : LipschitzWith 2 (fun t : ℝ ↦ (2 : ℝ) * t) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_ofNat, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_rfl
  have hlin_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (2 : ℝ) * t) 0 1 := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
      (m := fun _ ↦ (2 : ℝ≥0∞)) (by rw [setLIntegral_const, Real.volume_uIoc]; simp) ?_
    intro s _ u _
    rw [setLIntegral_const, Real.volume_uIoc]
    simpa [edist_dist, Real.dist_eq, abs_sub_comm] using hlin_lip s u
  have hlin_act : TauCeti.curveAction 2 (fun t : ℝ ↦ (2 : ℝ) * t) 0 1 ≤ 4 := by
    have hle := hlin_lip.curveAction_le (by norm_num : (0 : ℝ) ≤ 2) 0 1
    have hed : edist (0 : ℝ) 1 = 1 := by rw [edist_dist, Real.dist_eq]; norm_num
    rw [hed, mul_one] at hle
    exact hle.trans (by norm_num)
  have hed2 : edist (0 : ℝ) 2 = 2 := by rw [edist_dist, Real.dist_eq]; norm_num
  have hinf_eq :
      (⨅ (γ : ℝ → ℝ) (_ : AbsolutelyContinuousOnInterval γ 0 1)
          (_ : γ 0 = 0) (_ : γ 1 = 2), TauCeti.curveAction 2 γ 0 1) =
        edist (0 : ℝ) 2 ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine iInf_le_of_le (fun t : ℝ ↦ (2 : ℝ) * t)
        (iInf_le_of_le hlin_ac (iInf_le_of_le (by norm_num) (iInf_le_of_le (by norm_num) ?_)))
      rw [hed2]
      exact hlin_act.trans (by norm_num)
    · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ ?_
      have hle := hγ.edist_rpow_le_curveAction (by norm_num : (1 : ℝ) ≤ 2)
      rw [h0, h1] at hle
      rwa [show edist (0 : ℝ) 2 ^ (2 : ℝ) = edist (0 : ℝ) 2 ^ (2 : ℕ) by
        rw [← ENNReal.rpow_natCast]; norm_num] at hle
  exact ⟨hinf_eq, by rw [hinf_eq, hed2]; norm_num⟩

/-! ### Appendix B, Lemma 1: Lower semicontinuity of `w₁` and `w₂`, and Formalization Note 3 -/

/-- Total variation `γ ↦ eVariationOn (extendCurve γ) [0, 1]` is lower semicontinuous on
`CurveSpace X` (Appendix B, Lemma 1). -/
theorem lowerSemicontinuous_eVariationOn_curveSpace {X : Type*} [PseudoMetricSpace X] :
    LowerSemicontinuous fun γ : CurveSpace X ↦
      eVariationOn (extendCurve γ) (Set.Icc (0 : ℝ) 1) := by
  have h_eq :
      (fun γ : CurveSpace X ↦ eVariationOn (extendCurve γ) (Set.Icc (0 : ℝ) 1)) =
        fun γ ↦ ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Set.Icc (0 : ℝ) 1},
          ∑ i ∈ Finset.range p.1,
            edist (evalAt ⟨p.2.1 (i + 1), p.2.2.2 (i + 1)⟩ γ)
              (evalAt ⟨p.2.1 i, p.2.2.2 i⟩ γ) := by
    ext γ
    simp only [eVariationOn, evalAt_apply]
    congr 1
    ext p
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extendCurve_of_mem γ (p.2.2.2 (i + 1)), extendCurve_of_mem γ (p.2.2.2 i)]
  rw [h_eq]
  refine lowerSemicontinuous_iSup fun p ↦ Continuous.lowerSemicontinuous ?_
  have hterm : ∀ i : ℕ, Continuous fun γ : CurveSpace X ↦
      edist (evalAt ⟨p.2.1 (i + 1), p.2.2.2 (i + 1)⟩ γ)
        (evalAt ⟨p.2.1 i, p.2.2.2 i⟩ γ) := fun i ↦
    continuous_edist.comp
      ((continuous_evalAt ⟨p.2.1 (i + 1), p.2.2.2 (i + 1)⟩).prodMk
        (continuous_evalAt ⟨p.2.1 i, p.2.2.2 i⟩))
  fun_prop

/-- Helper: affine post-composition `t ↦ α + β * t` preserves lower semicontinuity into `ℝ≥0∞`. -/
private theorem lowerSemicontinuous_const_add_const_mul {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ≥0∞} (hf : LowerSemicontinuous f) (α β : ℝ≥0∞) :
    LowerSemicontinuous fun y ↦ α + β * f y := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  change IsOpen {y : Y | c < α + β * f y}
  rcases eq_or_ne β 0 with rfl | hβ0
  · simp only [zero_mul, add_zero]
    exact isOpen_const
  rcases eq_or_ne β ⊤ with rfl | hβtop
  · have hset : {y : Y | c < α + ⊤ * f y} =
        if c < α then Set.univ else if c < ⊤ then {y : Y | 0 < f y} else ∅ := by
      ext y
      by_cases hca : c < α
      · simp only [hca, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le hca le_self_add
      · simp only [hca, ↓reduceIte]
        by_cases hctop : c < ⊤
        · simp only [hctop, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨fun h ↦ ?_, fun hfpos ↦ by rw [ENNReal.top_mul hfpos.ne', add_top]; exact hctop⟩
          by_contra hf0
          push Not at hf0
          rw [le_antisymm hf0 bot_le, mul_zero, add_zero] at h
          exact hca h
        · simp only [hctop, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [eq_top_iff.mpr (not_lt.mp hctop)]
          exact not_top_lt
    rw [hset]
    split_ifs
    · exact isOpen_univ
    · exact hf.isOpen_preimage 0
    · exact isOpen_empty
  · by_cases hca : c < α
    · have hset : {y : Y | c < α + β * f y} = Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le hca le_self_add
      rw [hset]
      exact isOpen_univ
    · by_cases hctop : c = ⊤
      · subst hctop
        simp only [not_top_lt, Set.ofPred_false, isOpen_empty]
      · have hαc : α ≤ c := not_lt.mp hca
        have hαtop : α ≠ ⊤ := ne_top_of_le_ne_top hctop hαc
        have hset : {y : Y | c < α + β * f y} = {y : Y | (c - α) / β < f y} := by
          ext y
          simp only [Set.mem_ofPred_eq]
          rw [ENNReal.div_lt_iff (Or.inl hβ0) (Or.inl hβtop), mul_comm (f y) β]
          calc c < α + β * f y ↔ α + (c - α) < α + β * f y := by rw [add_tsub_cancel_of_le hαc]
            _ ↔ c - α < β * f y := ENNReal.add_lt_add_iff_left hαtop
        rw [hset]
        exact hf.isOpen_preimage ((c - α) / β)

/-- Lower semicontinuity of the `L^1` length weight `w₁(γ) = α + β · V₀¹(γ)` on `CurveSpace X`
(Appendix B, Lemma 1). -/
theorem lowerSemicontinuous_lengthWeight {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞) :
    LowerSemicontinuous (lengthWeight (X := X) α β) := by
  have hfun : lengthWeight (X := X) α β =
      fun γ ↦ α + β * eVariationOn (extendCurve γ) (Set.Icc (0 : ℝ) 1) := by
    ext γ
    exact lengthWeight_def α β γ
  rw [hfun]
  exact lowerSemicontinuous_const_add_const_mul lowerSemicontinuous_eVariationOn_curveSpace α β

/-- For any absolutely continuous curve `γ`, the `L^1` length weight `lengthWeight α β γ` equals
`α + β * ∫⁻ t in Ioc 0 1, |γ'|(t)`. -/
theorem lengthWeight_eq_integral_of_ac {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞)
    {γ : CurveSpace X} (hγ : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1) :
    lengthWeight α β γ =
      α + β * ∫⁻ t in Set.Ioc (0 : ℝ) 1, TauCeti.metricDerivative (extendCurve γ) t := by
  rw [lengthWeight_def, ← Set.uIcc_of_le zero_le_one,
    hγ.eVariationOn_eq_lintegral_metricDerivative, Set.uIoc_of_le zero_le_one]

/-- Lower semicontinuity of the `L^2` Benamou–Brenier action weight `actionWeight α β` on
`CurveSpace X` for `0 < β < ⊤` (Section 4 and Appendix B, Lemma 1). -/
theorem lowerSemicontinuous_actionWeight {X : Type*} [PseudoMetricSpace X] {α β : ℝ≥0∞}
    (hβ : 0 < β) (hβtop : β ≠ ⊤) :
    LowerSemicontinuous (actionWeight (X := X) α β) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {γ : CurveSpace X | actionWeight α β γ ≤ c}
  by_cases hctop : c = ⊤
  · subst hctop
    simp only [le_top, Set.ofPred_true, isClosed_univ]
  · by_cases hca : c < α
    · have hempty : {γ : CurveSpace X | actionWeight α β γ ≤ c} = ∅ := by
        ext γ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        by_cases hac : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1
        · rw [actionWeight_of_ac α β hac]
          exact lt_of_lt_of_le hca le_self_add
        · rw [actionWeight_of_not_ac α β hac]
          exact lt_top_iff_ne_top.mpr hctop
      rw [hempty]
      exact isClosed_empty
    · have hαc : α ≤ c := not_lt.mp hca
      have hαtop : α ≠ ⊤ := ne_top_of_le_ne_top hctop hαc
      have hC_ne_top : (c - α) / β ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.sub_ne_top hctop) hβ.ne'
      have hset : {γ : CurveSpace X | actionWeight α β γ ≤ c} =
          {γ : C(Set.Icc (0 : ℝ) 1, X) |
            AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one γ) 0 1 ∧
              TauCeti.curveAction 2 (Set.IccExtend zero_le_one γ) 0 1 ≤ (c - α) / β} := by
        ext γ
        simp only [Set.mem_ofPred_eq, ← extendCurve_def]
        constructor
        · intro hle
          have hac : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 := by
            by_contra hnot
            rw [actionWeight_of_not_ac α β hnot] at hle
            exact hctop (top_le_iff.mp hle)
          refine ⟨hac, ?_⟩
          rw [actionWeight_of_ac α β hac] at hle
          rw [ENNReal.le_div_iff_mul_le (Or.inl hβ.ne') (Or.inl hβtop), mul_comm,
            ← ENNReal.add_le_add_iff_left hαtop, add_tsub_cancel_of_le hαc]
          exact hle
        · rintro ⟨hac, hact⟩
          rw [actionWeight_of_ac α β hac]
          rw [ENNReal.le_div_iff_mul_le (Or.inl hβ.ne') (Or.inl hβtop), mul_comm,
            ← ENNReal.add_le_add_iff_left hαtop, add_tsub_cancel_of_le hαc] at hact
          exact hact
      rw [hset]
      exact TauCeti.isClosed_setOfPred_absolutelyContinuousOnInterval_and_curveAction_le
        zero_le_one (by norm_num : (1 : ℝ) < 2) hC_ne_top

/-- Formalization Note 3 (Appendix B, proof of Lemma 1): for the unit-speed curve `γ(t) = t` on
`[0, 1]`, the uniform-partition divided-difference sum `∑_{k=0}^{n-1} d(γ(t_{k+1}), γ(t_k)) /
`(t_{k+1} - t_k)` equals `n`, so its supremum over `n ≥ 1` diverges to `⊤`, whereas
`lengthWeight 1 1 γ = 2 ≠ ⊤`. -/
theorem erratum_lsc_proof_partition_sup_diverges :
    let γ : CurveSpace ℝ := ⟨Subtype.val, continuous_subtype_val⟩
    (∀ n : ℕ, 0 < n →
      ∑ k ∈ Finset.range n,
        dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / n)) (extendCurve γ ((k : ℝ) / n)) /
          ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)) = (n : ℝ)) ∧
    (⨆ (n : ℕ) (_ : 0 < n), ENNReal.ofReal
      (∑ k ∈ Finset.range n,
        dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / n)) (extendCurve γ ((k : ℝ) / n)) /
          ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)))) = ⊤ ∧
    lengthWeight 1 1 γ = 2 ∧ lengthWeight 1 1 γ ≠ ⊤ := by
  intro γ
  have hsum : ∀ n : ℕ, 0 < n →
      ∑ k ∈ Finset.range n,
        dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / n)) (extendCurve γ ((k : ℝ) / n)) /
          ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)) = (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm : ∀ k ∈ Finset.range n,
        dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / n)) (extendCurve γ ((k : ℝ) / n)) /
          ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)) = 1 := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hk1_mem : (((k + 1 : ℕ) : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk_lt)⟩
      have hk_mem : ((k : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk_lt.le)⟩
      rw [extendCurve_of_mem γ hk1_mem, extendCurve_of_mem γ hk_mem]
      have hdiff : (((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n) = 1 / (n : ℝ) := by push_cast; ring
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
      change dist (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) /
        ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)) = 1
      rw [Real.dist_eq, hdiff, abs_of_pos hpos, div_self hpos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsup : (⨆ (n : ℕ) (_ : 0 < n), ENNReal.ofReal
      (∑ k ∈ Finset.range n,
        dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / n)) (extendCurve γ ((k : ℝ) / n)) /
          ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)))) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
      _ < ENNReal.ofReal ((n + 1 : ℕ) : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hn_pos)).mpr (by push_cast; linarith)
      _ = ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
            dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / (n + 1 : ℕ)))
              (extendCurve γ ((k : ℝ) / (n + 1 : ℕ))) /
            ((((k + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) - ((k : ℝ) / (n + 1 : ℕ)))) := by
          rw [hsum (n + 1) hn_pos]
      _ ≤ ⨆ (m : ℕ) (_ : 0 < m), ENNReal.ofReal
            (∑ k ∈ Finset.range m,
              dist (extendCurve γ (((k + 1 : ℕ) : ℝ) / m)) (extendCurve γ ((k : ℝ) / m)) /
                ((((k + 1 : ℕ) : ℝ) / m) - ((k : ℝ) / m))) :=
          le_iSup_of_le (n + 1) (le_iSup_of_le hn_pos le_rfl)
  have hlen : lengthWeight 1 1 γ = 2 := by
    rw [lengthWeight_def, one_mul]
    have hev_eq : eVariationOn (extendCurve γ) (Set.Icc (0 : ℝ) 1) =
        eVariationOn id (Set.Icc (0 : ℝ) 1) :=
      eVariationOn.eq_of_edist_zero_on fun x hx ↦ by
        rw [extendCurve_of_mem γ hx]
        exact edist_self x
    rw [hev_eq, eVariationOn_id_Icc]
    norm_num
  exact ⟨hsum, hsup, hlen, by rw [hlen]; norm_num⟩

/-! ### Appendix B, Lemma 2: Closedness, convexity, and extreme points of `D` -/

/-- The weighted unit ball `D = {σ ∈ FiniteMeasure Γ | ∫⁻ w dσ ≤ 1}` (Appendix B, Lemma 2). -/
def unitWeightBall {Γ : Type*} [MeasurableSpace Γ] (w : Γ → ℝ≥0∞) : Set (FiniteMeasure Γ) :=
  {σ : FiniteMeasure Γ | ∫⁻ γ, w γ ∂(σ : Measure Γ) ≤ 1}

theorem unitWeightBall_def {Γ : Type*} [MeasurableSpace Γ] (w : Γ → ℝ≥0∞) :
    unitWeightBall w = {σ : FiniteMeasure Γ | ∫⁻ γ, w γ ∂(σ : Measure Γ) ≤ 1} := by
  rfl

@[simp]
theorem mem_unitWeightBall_iff {Γ : Type*} [MeasurableSpace Γ] {w : Γ → ℝ≥0∞}
    {σ : FiniteMeasure Γ} :
    σ ∈ unitWeightBall w ↔ ∫⁻ γ, w γ ∂(σ : Measure Γ) ≤ 1 := by
  rfl

theorem zero_mem_unitWeightBall {Γ : Type*} [MeasurableSpace Γ] (w : Γ → ℝ≥0∞) :
    (0 : FiniteMeasure Γ) ∈ unitWeightBall w := by
  simp [mem_unitWeightBall_iff]

/-- Closedness of the weighted unit ball `D` for any lower semicontinuous weight `w`
(Appendix B, Lemma 2). -/
theorem isClosed_unitWeightBall {Γ : Type*} [MetricSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {w : Γ → ℝ≥0∞} (hw : LowerSemicontinuous w) :
    IsClosed (unitWeightBall w) := by
  rw [unitWeightBall_def]
  exact TauCeti.isClosed_setOfPred_lintegral_le_finiteMeasure hw 1

/-- Convexity of the image of `unitWeightBall w` in `WeakDual ℝ (Γ →ᵇ ℝ)` (Appendix B, Lemma 2). -/
theorem convex_toWeakDualBC_unitWeightBall {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (w : Γ → ℝ≥0∞) :
    Convex ℝ (toWeakDualBC '' unitWeightBall w) := by
  rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  refine ⟨a' • σ₁ + b' • σ₂, ?_, ?_⟩
  · rw [mem_unitWeightBall_iff, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
      FiniteMeasure.toMeasure_smul, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
    have hab_nn : (a' : ℝ≥0∞) + (b' : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_one]
      exact congrArg ENNReal.ofNNReal (NNReal.coe_injective hab)
    calc (a' : ℝ≥0∞) * ∫⁻ γ, w γ ∂(σ₁ : Measure Γ) +
          (b' : ℝ≥0∞) * ∫⁻ γ, w γ ∂(σ₂ : Measure Γ)
        ≤ (a' : ℝ≥0∞) * 1 + (b' : ℝ≥0∞) * 1 :=
          add_le_add (mul_le_mul_right (mem_unitWeightBall_iff.mp hσ₁) _)
            (mul_le_mul_right (mem_unitWeightBall_iff.mp hσ₂) _)
      _ = 1 := by simp [hab_nn]
  · rw [toWeakDualBC_add, toWeakDualBC_smul, toWeakDualBC_smul]
    rfl

/-- Helper: a finite measure vanishing on `{γ}ᶜ` is a scalar multiple of `diracFM γ`. -/
private theorem finiteMeasure_eq_smul_diracFM_of_compl_singleton_eq_zero {Γ : Type*}
    [MeasurableSpace Γ] {μ : FiniteMeasure Γ} {γ : Γ}
    (h : (μ : Measure Γ) {γ}ᶜ = 0) :
    μ = μ.mass • diracFM γ := by
  apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  rw [FiniteMeasure.toMeasure_smul, toMeasure_diracFM, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  by_cases hγ : γ ∈ s
  · rw [Set.indicator_of_mem hγ, Pi.one_apply, mul_one, FiniteMeasure.ennreal_mass]
    have hcompl : (μ : Measure Γ) sᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hγ)) h
    have hadd := measure_add_measure_compl (μ := (μ : Measure Γ)) hs
    rw [hcompl, add_zero] at hadd
    exact hadd
  · rw [Set.indicator_of_notMem hγ, mul_zero]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hγ) h

/-- Helper: if `w > 0` everywhere is measurable and `μ ≠ 0`, then `0 < ∫⁻ w dμ`. -/
private theorem lintegral_pos_of_ne_zero {Γ : Type*} [MeasurableSpace Γ] {w : Γ → ℝ≥0∞}
    (hw : Measurable w) (hw_pos : ∀ γ, 0 < w γ) {μ : FiniteMeasure Γ} (hμ : μ ≠ 0) :
    0 < ∫⁻ γ, w γ ∂(μ : Measure Γ) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : w =ᵐ[(μ : Measure Γ)] 0 := (lintegral_eq_zero_iff hw).mp hzero
  have huniv : (μ : Measure Γ) Set.univ = 0 :=
    measure_mono_null (fun γ _ ↦ (hw_pos γ).ne') hae
  exact hμ (FiniteMeasure.toMeasure_injective (Measure.measure_univ_eq_zero.mp huniv))

/-- Helper: restriction of a `FiniteMeasure` to a set as a `FiniteMeasure`. -/
private def restrictFM {Γ : Type*} [MeasurableSpace Γ] (μ : FiniteMeasure Γ) (s : Set Γ) :
    FiniteMeasure Γ :=
  ⟨(μ : Measure Γ).restrict s, inferInstance⟩

/-- Helper: normalizing a finite measure by its positive finite `w`-integral lands in `D`. -/
private theorem inv_smul_mem_unitWeightBall {Γ : Type*} [MeasurableSpace Γ] {w : Γ → ℝ≥0∞}
    {μ : FiniteMeasure Γ} {r : ℝ≥0} (hr_ne : r ≠ 0)
    (hr_coe : (r : ℝ≥0∞) = ∫⁻ x, w x ∂(μ : Measure Γ)) :
    r⁻¹ • μ ∈ unitWeightBall w := by
  rw [mem_unitWeightBall_iff, FiniteMeasure.toMeasure_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ← hr_coe, ENNReal.coe_inv hr_ne,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hr_ne) ENNReal.coe_ne_top]

/-- Helper: a Dirac mass `m • diracFM γ` in `unitWeightBall w` has `m ≤ (w γ)⁻¹.toNNReal`. -/
private theorem mass_le_inv_of_dirac_mem {Γ : Type*} [MeasurableSpace Γ] {w : Γ → ℝ≥0∞}
    (hw : Measurable w) (hw_pos : ∀ γ, 0 < w γ) {γ : Γ} (hw_top : w γ ≠ ⊤)
    {μ : FiniteMeasure Γ} (hμ : μ ∈ unitWeightBall w) (hdir : μ = μ.mass • diracFM γ) :
    μ.mass ≤ (w γ)⁻¹.toNNReal := by
  have h1 : (μ.mass : ℝ≥0∞) * w γ ≤ 1 := by
    have := mem_unitWeightBall_iff.mp hμ
    rwa [hdir, FiniteMeasure.toMeasure_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      lintegral_diracFM γ hw] at this
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (hw_pos γ).ne')]
  calc (μ.mass : ℝ≥0∞)
      = ((μ.mass : ℝ≥0∞) * w γ) * (w γ)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (hw_pos γ).ne' hw_top, mul_one]
    _ ≤ 1 * (w γ)⁻¹ := mul_le_mul_left h1 _
    _ = (w γ)⁻¹ := one_mul _

/-- Characterization of the extreme points of `D = {σ | ∫⁻ w dσ ≤ 1}` (Appendix B, Lemma 2):
for a positive measurable weight `w : Γ → ℝ≥0∞` on a second-countable metric space `Γ`, the
extreme points of `toWeakDualBC '' unitWeightBall w` are `0` and `w(γ)⁻¹ • δ_γ` for `w(γ) < ⊤`. -/
theorem extremePoints_unitWeightBall {Γ : Type*} [MetricSpace Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] {w : Γ → ℝ≥0∞} (hw : Measurable w)
    (hw_pos : ∀ γ, 0 < w γ) (σ : FiniteMeasure Γ) :
    toWeakDualBC σ ∈ (toWeakDualBC '' unitWeightBall w).extremePoints ℝ ↔
      σ = 0 ∨ ∃ γ : Γ, w γ ≠ ⊤ ∧ σ = ((w γ)⁻¹.toNNReal) • diracFM γ := by
  constructor
  · intro hext
    by_cases hσ0 : σ = 0
    · exact Or.inl hσ0
    · right
      have hσ_mem : σ ∈ unitWeightBall w := by
        obtain ⟨σ', hσ', heq⟩ := hext.1
        rwa [injective_toWeakDualBC heq] at hσ'
      have hI_le : ∫⁻ x, w x ∂(σ : Measure Γ) ≤ 1 := mem_unitWeightBall_iff.mp hσ_mem
      have hI_pos : 0 < ∫⁻ x, w x ∂(σ : Measure Γ) := lintegral_pos_of_ne_zero hw hw_pos hσ0
      -- Step 1: an extremal nonzero measure saturates `∫⁻ w dσ = 1`.
      have hI_eq : ∫⁻ x, w x ∂(σ : Measure Γ) = 1 := by
        refine le_antisymm hI_le ?_
        by_contra hlt
        have hI_lt : ∫⁻ x, w x ∂(σ : Measure Γ) < 1 := lt_of_not_ge hlt
        let r : ℝ≥0 := (∫⁻ x, w x ∂(σ : Measure Γ)).toNNReal
        have hr_coe : (r : ℝ≥0∞) = ∫⁻ x, w x ∂(σ : Measure Γ) :=
          ENNReal.coe_toNNReal (ne_top_of_lt hI_lt)
        have hr_pos : (0 : ℝ) < (r : ℝ) := by
          exact_mod_cast (show (0 : ℝ≥0∞) < (r : ℝ≥0∞) by rwa [hr_coe])
        have hr_lt : (r : ℝ) < 1 := by
          exact_mod_cast (show (r : ℝ≥0∞) < 1 by rwa [hr_coe])
        have hr_ne : r ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hσ₂_mem : r⁻¹ • σ ∈ unitWeightBall w := inv_smul_mem_unitWeightBall hr_ne hr_coe
        have hseg : toWeakDualBC σ ∈
            openSegment ℝ (toWeakDualBC (0 : FiniteMeasure Γ)) (toWeakDualBC (r⁻¹ • σ)) := by
          refine ⟨1 - (r : ℝ), (r : ℝ), sub_pos.mpr hr_lt, hr_pos, sub_add_cancel 1 (r : ℝ), ?_⟩
          rw [toWeakDualBC_zero, smul_zero, zero_add, ← toWeakDualBC_smul,
            smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
        have heq := (mem_extremePoints.mp hext).2
          (toWeakDualBC (0 : FiniteMeasure Γ)) ⟨0, zero_mem_unitWeightBall w, rfl⟩
          (toWeakDualBC (r⁻¹ • σ)) ⟨r⁻¹ • σ, hσ₂_mem, rfl⟩ hseg
        exact hσ0 (injective_toWeakDualBC heq.1).symm
      -- Step 2: the topological support of `σ` has at most one point.
      have hsubsing : (σ : Measure Γ).support.Subsingleton := by
        intro γ₀ hγ₀ γ₁ hγ₁
        by_contra hne
        let r : ℝ := dist γ₀ γ₁ / 2
        have hr_pos : 0 < r := half_pos (dist_pos.mpr hne)
        let Γ₀ : Set Γ := Metric.closedBall γ₀ r
        let Γ₁ : Set Γ := Γ₀ᶜ
        have hΓ₀_meas : MeasurableSet Γ₀ := Metric.isClosed_closedBall.measurableSet
        have hμΓ₀_pos : 0 < (σ : Measure Γ) Γ₀ :=
          lt_of_lt_of_le
            ((Measure.mem_support_iff_forall γ₀).mp hγ₀ _ (Metric.ball_mem_nhds γ₀ hr_pos))
            (measure_mono Metric.ball_subset_closedBall)
        have hμΓ₁_pos : 0 < (σ : Measure Γ) Γ₁ := by
          have hsub : Metric.ball γ₁ r ⊆ Γ₁ := fun x hx ↦ by
            simp only [Γ₁, Γ₀, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
            have htri : dist γ₀ γ₁ ≤ dist γ₀ x + dist x γ₁ := dist_triangle γ₀ x γ₁
            have hx' : dist x γ₁ < r := Metric.mem_ball.mp hx
            linarith [dist_comm γ₀ x, show dist γ₀ γ₁ = r + r by ring]
          exact lt_of_lt_of_le
            ((Measure.mem_support_iff_forall γ₁).mp hγ₁ _ (Metric.ball_mem_nhds γ₁ hr_pos))
            (measure_mono hsub)
        let σ₀ : FiniteMeasure Γ := restrictFM σ Γ₀
        let σ₁ : FiniteMeasure Γ := restrictFM σ Γ₁
        have hσ₀_ne : σ₀ ≠ 0 := fun h ↦ hμΓ₀_pos.ne' (by
          have := congrArg (fun m : FiniteMeasure Γ ↦ (m : Measure Γ) Γ₀) h
          change ((σ : Measure Γ).restrict Γ₀) Γ₀ = 0 at this
          rwa [Measure.restrict_apply_self] at this)
        have hσ₁_ne : σ₁ ≠ 0 := fun h ↦ hμΓ₁_pos.ne' (by
          have := congrArg (fun m : FiniteMeasure Γ ↦ (m : Measure Γ) Γ₁) h
          change ((σ : Measure Γ).restrict Γ₁) Γ₁ = 0 at this
          rwa [Measure.restrict_apply_self] at this)
        have hσ_add : σ₀ + σ₁ = σ := FiniteMeasure.toMeasure_injective
          (Measure.restrict_add_restrict_compl hΓ₀_meas)
        have hI₀_pos : 0 < ∫⁻ x, w x ∂(σ₀ : Measure Γ) :=
          lintegral_pos_of_ne_zero hw hw_pos hσ₀_ne
        have hI₁_pos : 0 < ∫⁻ x, w x ∂(σ₁ : Measure Γ) :=
          lintegral_pos_of_ne_zero hw hw_pos hσ₁_ne
        have hI_sum : ∫⁻ x, w x ∂(σ₀ : Measure Γ) + ∫⁻ x, w x ∂(σ₁ : Measure Γ) = 1 := by
          rw [← lintegral_add_measure, ← FiniteMeasure.toMeasure_add, hσ_add, hI_eq]
        let a : ℝ≥0 := (∫⁻ x, w x ∂(σ₀ : Measure Γ)).toNNReal
        let b : ℝ≥0 := (∫⁻ x, w x ∂(σ₁ : Measure Γ)).toNNReal
        have ha_coe : (a : ℝ≥0∞) = ∫⁻ x, w x ∂(σ₀ : Measure Γ) :=
          ENNReal.coe_toNNReal fun htop ↦ by
            rw [htop, top_add] at hI_sum
            exact ENNReal.top_ne_one hI_sum
        have hb_coe : (b : ℝ≥0∞) = ∫⁻ x, w x ∂(σ₁ : Measure Γ) :=
          ENNReal.coe_toNNReal fun htop ↦ by
            rw [htop, add_top] at hI_sum
            exact ENNReal.top_ne_one hI_sum
        have ha_pos : (0 : ℝ) < (a : ℝ) := by
          exact_mod_cast (show (0 : ℝ≥0∞) < (a : ℝ≥0∞) by rwa [ha_coe])
        have hb_pos : (0 : ℝ) < (b : ℝ) := by
          exact_mod_cast (show (0 : ℝ≥0∞) < (b : ℝ≥0∞) by rwa [hb_coe])
        have ha_ne : a ≠ 0 := by exact_mod_cast ha_pos.ne'
        have hb_ne : b ≠ 0 := by exact_mod_cast hb_pos.ne'
        have hab_eq : (a : ℝ) + (b : ℝ) = 1 := by
          have h2 : a + b = 1 := ENNReal.coe_injective (by
            rw [ENNReal.coe_add, ha_coe, hb_coe, hI_sum]
            rfl)
          exact_mod_cast congrArg NNReal.toReal h2
        let ν₀ : FiniteMeasure Γ := a⁻¹ • σ₀
        let ν₁ : FiniteMeasure Γ := b⁻¹ • σ₁
        have hseg : toWeakDualBC σ ∈ openSegment ℝ (toWeakDualBC ν₀) (toWeakDualBC ν₁) := by
          refine ⟨(a : ℝ), (b : ℝ), ha_pos, hb_pos, hab_eq, ?_⟩
          rw [← toWeakDualBC_smul, ← toWeakDualBC_smul, ← toWeakDualBC_add,
            smul_smul, mul_inv_cancel₀ ha_ne, one_smul,
            smul_smul, mul_inv_cancel₀ hb_ne, one_smul, hσ_add]
        have heq := (mem_extremePoints.mp hext).2
          (toWeakDualBC ν₀) ⟨ν₀, inv_smul_mem_unitWeightBall ha_ne ha_coe, rfl⟩
          (toWeakDualBC ν₁) ⟨ν₁, inv_smul_mem_unitWeightBall hb_ne hb_coe, rfl⟩ hseg
        have hν_eq : ν₀ = ν₁ := injective_toWeakDualBC (heq.1.trans heq.2.symm)
        have hν₁_zero : (ν₁ : Measure Γ) Γ₀ = 0 := by
          rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]
          change ((b⁻¹ : ℝ≥0) : ℝ≥0∞) * ((σ : Measure Γ).restrict Γ₀ᶜ) Γ₀ = 0
          rw [Measure.restrict_apply hΓ₀_meas, Set.inter_compl_self, measure_empty, mul_zero]
        have hν₀_pos : 0 < (ν₀ : Measure Γ) Γ₀ := by
          rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]
          change 0 < ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ((σ : Measure Γ).restrict Γ₀) Γ₀
          rw [Measure.restrict_apply_self]
          exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (inv_ne_zero ha_ne)) hμΓ₀_pos.ne'
        rw [hν_eq, hν₁_zero] at hν₀_pos
        exact lt_irrefl 0 hν₀_pos
      -- Step 3: `support σ` is nonempty (second-countable space), hence a singleton `{γ}`.
      obtain ⟨γ, hγ_supp⟩ := Measure.nonempty_support
        (fun h0 ↦ hσ0 (FiniteMeasure.toMeasure_injective h0))
      have hcompl_zero : (σ : Measure Γ) {γ}ᶜ = 0 := by
        rw [← hsubsing.eq_singleton_of_mem hγ_supp]
        exact Measure.measure_compl_support
      have hσ_dirac : σ = σ.mass • diracFM γ :=
        finiteMeasure_eq_smul_diracFM_of_compl_singleton_eq_zero hcompl_zero
      have hmass_w : (σ.mass : ℝ≥0∞) * w γ = 1 := by
        calc (σ.mass : ℝ≥0∞) * w γ
            = ∫⁻ x, w x ∂((σ.mass • diracFM γ : FiniteMeasure Γ) : Measure Γ) := by
              rw [FiniteMeasure.toMeasure_smul, lintegral_smul_measure, ENNReal.smul_def,
                smul_eq_mul, lintegral_diracFM γ hw]
          _ = 1 := by rw [← hσ_dirac, hI_eq]
      have hw_ne_top : w γ ≠ ⊤ := fun htop ↦ by
        rw [htop] at hmass_w
        have hm0 : (σ.mass : ℝ≥0∞) ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hmass_w)
        rw [ENNReal.mul_top hm0] at hmass_w
        exact ENNReal.top_ne_one hmass_w
      have hmass_eq : σ.mass = (w γ)⁻¹.toNNReal := by
        apply ENNReal.coe_injective
        rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (hw_pos γ).ne')]
        calc (σ.mass : ℝ≥0∞)
            = ((σ.mass : ℝ≥0∞) * w γ) * (w γ)⁻¹ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel (hw_pos γ).ne' hw_ne_top, mul_one]
          _ = (w γ)⁻¹ := by rw [hmass_w, one_mul]
      exact ⟨γ, hw_ne_top, by rwa [← hmass_eq]⟩
  · rintro (rfl | ⟨γ, hw_top, rfl⟩)
    · rw [mem_extremePoints]
      refine ⟨⟨0, zero_mem_unitWeightBall w, rfl⟩, ?_⟩
      rintro _ ⟨σ₁, _hσ₁, rfl⟩ _ ⟨σ₂, _hσ₂, rfl⟩ ⟨a, b, ha, hb, _hab, hcomb⟩
      let a' : ℝ≥0 := ⟨a, ha.le⟩
      let b' : ℝ≥0 := ⟨b, hb.le⟩
      have ha'0 : (a' : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (fun h ↦ ha.ne' (congrArg NNReal.toReal h))
      have hb'0 : (b' : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (fun h ↦ hb.ne' (congrArg NNReal.toReal h))
      have hmeas : a' • σ₁ + b' • σ₂ = 0 := injective_toWeakDualBC (by
        rw [toWeakDualBC_add, toWeakDualBC_smul, toWeakDualBC_smul]; exact hcomb)
      have huniv : (a' : ℝ≥0∞) * (σ₁ : Measure Γ) Set.univ +
          (b' : ℝ≥0∞) * (σ₂ : Measure Γ) Set.univ = 0 := by
        have h := congrArg (fun m : FiniteMeasure Γ ↦ (m : Measure Γ) Set.univ) hmeas
        simpa only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
          FiniteMeasure.toMeasure_zero, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
          FunLike.coe_zero, Pi.zero_apply] using h
      have hσ₁0 : σ₁ = 0 := FiniteMeasure.toMeasure_injective (Measure.measure_univ_eq_zero.mp
        ((mul_eq_zero.mp (add_eq_zero.mp huniv).1).resolve_left ha'0))
      have hσ₂0 : σ₂ = 0 := FiniteMeasure.toMeasure_injective (Measure.measure_univ_eq_zero.mp
        ((mul_eq_zero.mp (add_eq_zero.mp huniv).2).resolve_left hb'0))
      rw [hσ₁0, hσ₂0]
      exact ⟨rfl, rfl⟩
    · let c : ℝ≥0 := (w γ)⁻¹.toNNReal
      have hc_mul : (c : ℝ≥0∞) * w γ = 1 := by
        rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (hw_pos γ).ne'),
          ENNReal.inv_mul_cancel (hw_pos γ).ne' hw_top]
      have hmem : c • diracFM γ ∈ unitWeightBall w := by
        rw [mem_unitWeightBall_iff, FiniteMeasure.toMeasure_smul, lintegral_smul_measure,
          ENNReal.smul_def, smul_eq_mul, lintegral_diracFM γ hw, hc_mul]
      rw [mem_extremePoints]
      refine ⟨⟨c • diracFM γ, hmem, rfl⟩, ?_⟩
      rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
      let a' : ℝ≥0 := ⟨a, ha.le⟩
      let b' : ℝ≥0 := ⟨b, hb.le⟩
      have ha'0 : (a' : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (fun h ↦ ha.ne' (congrArg NNReal.toReal h))
      have hb'0 : (b' : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (fun h ↦ hb.ne' (congrArg NNReal.toReal h))
      have hmeas : a' • σ₁ + b' • σ₂ = c • diracFM γ := injective_toWeakDualBC (by
        rw [toWeakDualBC_add, toWeakDualBC_smul, toWeakDualBC_smul]; exact hcomb)
      have hcompl : (a' : ℝ≥0∞) * (σ₁ : Measure Γ) {γ}ᶜ +
          (b' : ℝ≥0∞) * (σ₂ : Measure Γ) {γ}ᶜ = 0 := by
        have h := congrArg (fun m : FiniteMeasure Γ ↦ (m : Measure Γ) {γ}ᶜ) hmeas
        simpa only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
          add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, toMeasure_diracFM,
          Measure.dirac_apply' _ (measurableSet_singleton γ).compl,
          Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem, mul_zero] using h
      have hσ₁_dirac : σ₁ = σ₁.mass • diracFM γ :=
        finiteMeasure_eq_smul_diracFM_of_compl_singleton_eq_zero
          ((mul_eq_zero.mp (add_eq_zero.mp hcompl).1).resolve_left ha'0)
      have hσ₂_dirac : σ₂ = σ₂.mass • diracFM γ :=
        finiteMeasure_eq_smul_diracFM_of_compl_singleton_eq_zero
          ((mul_eq_zero.mp (add_eq_zero.mp hcompl).2).resolve_left hb'0)
      have h1_le : (σ₁.mass : ℝ) ≤ (c : ℝ) :=
        mass_le_inv_of_dirac_mem hw hw_pos hw_top hσ₁ hσ₁_dirac
      have h2_le : (σ₂.mass : ℝ) ≤ (c : ℝ) :=
        mass_le_inv_of_dirac_mem hw hw_pos hw_top hσ₂ hσ₂_dirac
      have hmass_eq : a * (σ₁.mass : ℝ) + b * (σ₂.mass : ℝ) = (c : ℝ) := by
        have h := congrArg (fun m : FiniteMeasure Γ ↦ (m : Measure Γ) Set.univ) hmeas
        simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, add_apply,
          smul_apply, ENNReal.smul_def, smul_eq_mul, toMeasure_diracFM,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
          ← FiniteMeasure.ennreal_mass] at h
        have hnn : a' * σ₁.mass + b' * σ₂.mass = c := ENNReal.coe_injective (by
          simpa only [ENNReal.coe_add, ENNReal.coe_mul] using h)
        have hr := congrArg NNReal.toReal hnn
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul] at hr
        exact hr
      have hsum_c : a * (c : ℝ) + b * (c : ℝ) = (c : ℝ) := by rw [← add_mul, hab, one_mul]
      have ha_mul : a * (σ₁.mass : ℝ) ≤ a * (c : ℝ) := mul_le_mul_of_nonneg_left h1_le ha.le
      have hb_mul : b * (σ₂.mass : ℝ) ≤ b * (c : ℝ) := mul_le_mul_of_nonneg_left h2_le hb.le
      have hm1 : σ₁.mass = c := NNReal.coe_injective (le_antisymm h1_le (by
        by_contra hlt
        have := mul_lt_mul_of_pos_left (lt_of_not_ge hlt) ha
        linarith))
      have hm2 : σ₂.mass = c := NNReal.coe_injective (le_antisymm h2_le (by
        by_contra hlt
        have := mul_lt_mul_of_pos_left (lt_of_not_ge hlt) hb
        linarith))
      exact ⟨by rw [hσ₁_dirac, hm1], by rw [hσ₂_dirac, hm2]⟩

end Papers.arxiv_2507_10359
