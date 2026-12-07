module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.Hyperspace
public import Papers.arxiv_2503_10815.SetValuedMetrics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Single-Integral Generalized Hausdorff Distances

Formalizes the first part of Section 3.2 (`Remark` on quotient pullbacks, parameterized
Hausdorff distance and uniform metric, `Example AvgHausDist`, and `Remark HDRrmk4`) from Earnest
Akofor, *Set-valued metrics and generalized Hausdorff distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `TopologicalSpace.pullbackParamPseudometric`, `TopologicalSpace.quotientMetricOfParam`,
  `TopologicalSpace.pullback_quotientMetric_iff`: equivalence between metrics on $Cl_Y(X)$ and
  $q$-faithful pseudometrics on function spaces (`lines 510–512`).
- `Metric.hausdorffDist_ofParam_eq`, `Metric.uniformParamDist`,
  `Metric.isMetricDist_uniformParamDist`, `Metric.hausdorffDist_ofParam_le_uniformParamDist`:
  parameterized representation of $d_H(q(f), q(g))$ and the uniform metric $d_u$ (`lines 516–528`).
- `Metric.weightedMeasure`, `Metric.lpHausdorffWeight`, `Metric.lpWeightedHausdorffDist`,
  `Metric.isMetricDist_lpWeightedHausdorffDist`, `Metric.lpWeightedHausdorffDist_le_bounds`,
  `Metric.lpWeightedHausdorffDist_le_iSup_param`,
  `Metric.lpWeightedHausdorffDist_top_eq_hausdorffDist`,
  `Metric.lpWeightedHausdorffDist_real_gaussian_isMetricDist`: repaired $L^p(X, \nu)$-integral
  Hausdorff distances $d_{p, \nu}$ (`1 ≤ p ≤ ∞`) with global integrable positive weight $\rho$,
  Minkowski triangle inequality, full-support faithfulness, $\Lambda(p)\,d_u(f, g)$ bounds, exact
  $p = \infty$ recovery, and a Gaussian witness (`Example AvgHausDist`, `Remark HDRrmk4`).

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 3.2, lines 557–590):
  - `Remark 3.8 (lines 557–559)` (`TopologicalSpace.pullback_quotientMetric_iff`)
  - `lines 561–575` (`Metric.hausdorffDist_ofParam_eq`, `Metric.uniformParamDist`,
    `Metric.isMetricDist_uniformParamDist`)
  - `Remark 3.9 (HDRremark4)`, `Example 6 (AvgHausDist)`, `Eq. (3.4) (PracGHDistEq1)`
    (`Metric.lpWeightedHausdorffDist`, `Metric.isMetricDist_lpWeightedHausdorffDist`,
    `Metric.lpWeightedHausdorffDist_le_bounds`, `Metric.lpWeightedHausdorffDist_le_iSup_param`,
    `Metric.lpWeightedHausdorffDist_top_eq_hausdorffDist`,
    `Metric.lpWeightedHausdorffDist_real_gaussian_isMetricDist`)
-/

public section

namespace Papers.arxiv_2503_10815

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Unordering Quotient Pullback (`lines 510–512`) -/

section QuotientPullback

variable {X Y : Type*} [TopologicalSpace X]

/-- Pull back a distance `d` on `indexedCloseds ℱ` along `unorderingQuotMap ℱ`. -/
@[expose]
def pullbackParamPseudometric (ℱ : Set (Y → X))
    (d : indexedCloseds ℱ → indexedCloseds ℱ → ℝ) (f g : ℱ) : ℝ :=
  d (unorderingQuotMap ℱ f) (unorderingQuotMap ℱ g)

/-- Definitional unfolding of `TopologicalSpace.pullbackParamPseudometric`. -/
theorem pullbackParamPseudometric_def (ℱ : Set (Y → X))
    (d : indexedCloseds ℱ → indexedCloseds ℱ → ℝ) (f g : ℱ) :
    pullbackParamPseudometric ℱ d f g = d (unorderingQuotMap ℱ f) (unorderingQuotMap ℱ g) := rfl

/-- Descend a `q`-invariant distance `d'` on `ℱ` to `indexedCloseds ℱ` via right inverse of
`unorderingQuotMap ℱ`. -/
@[expose]
noncomputable def quotientMetricOfParam (ℱ : Set (Y → X)) (d' : ℱ → ℱ → ℝ)
    (A B : indexedCloseds ℱ) : ℝ :=
  d' (Function.surjInv (surjective_unorderingQuotMap ℱ) A)
    (Function.surjInv (surjective_unorderingQuotMap ℱ) B)

/-- Definitional unfolding of `TopologicalSpace.quotientMetricOfParam`. -/
theorem quotientMetricOfParam_def (ℱ : Set (Y → X)) (d' : ℱ → ℱ → ℝ)
    (A B : indexedCloseds ℱ) :
    quotientMetricOfParam ℱ d' A B =
      d' (Function.surjInv (surjective_unorderingQuotMap ℱ) A)
        (Function.surjInv (surjective_unorderingQuotMap ℱ) B) := rfl

/-- Evaluation of `quotientMetricOfParam` on quotient classes `unorderingQuotMap ℱ f`. -/
theorem quotientMetricOfParam_apply {ℱ : Set (Y → X)} {d' : ℱ → ℱ → ℝ}
    (hinv : ∀ f₁ f₂ g₁ g₂, unorderingQuotMap ℱ f₁ = unorderingQuotMap ℱ f₂ →
      unorderingQuotMap ℱ g₁ = unorderingQuotMap ℱ g₂ → d' f₁ g₁ = d' f₂ g₂)
    (f g : ℱ) :
    quotientMetricOfParam ℱ d' (unorderingQuotMap ℱ f) (unorderingQuotMap ℱ g) = d' f g :=
  hinv _ f _ g (Function.surjInv_eq (surjective_unorderingQuotMap ℱ) _)
    (Function.surjInv_eq (surjective_unorderingQuotMap ℱ) _)

/-- Exact equivalence (`lines 510–512`): metrics on `indexedCloseds ℱ` correspond bijectively via
`d'(f, g) = d(q(f), q(g))` to pseudometrics on `ℱ` vanishing precisely when `q(f) = q(g)`. -/
theorem pullback_quotientMetric_iff (ℱ : Set (Y → X)) :
    (∀ d : indexedCloseds ℱ → indexedCloseds ℱ → ℝ, QuasiUniformity.IsMetricDist d →
      QuasiUniformity.IsPseudometric (pullbackParamPseudometric ℱ d) ∧
        ∀ f g : ℱ, pullbackParamPseudometric ℱ d f g = 0 ↔
          unorderingQuotMap ℱ f = unorderingQuotMap ℱ g) ∧
    (∀ d' : ℱ → ℱ → ℝ, QuasiUniformity.IsPseudometric d' →
      (∀ f g : ℱ, d' f g = 0 ↔ unorderingQuotMap ℱ f = unorderingQuotMap ℱ g) →
      QuasiUniformity.IsMetricDist (quotientMetricOfParam ℱ d') ∧
        ∀ f g : ℱ, d' f g =
          quotientMetricOfParam ℱ d' (unorderingQuotMap ℱ f) (unorderingQuotMap ℱ g)) := by
  constructor
  · intro d hd
    have hps := hd.isPseudometric
    refine ⟨⟨⟨⟨fun f g ↦ hps.isQuasiPseudometric.isPremetric.nonneg _ _,
        fun f ↦ hps.isQuasiPseudometric.isPremetric.self _⟩,
      fun f g h ↦ hps.isQuasiPseudometric.triangle _ _ _⟩,
      fun f g ↦ hps.symm _ _⟩, fun f g ↦ ?_⟩
    exact ⟨fun h ↦ hd.eq_of_eq_zero h, fun h ↦ by
      rw [pullbackParamPseudometric_def, h]; exact hps.isQuasiPseudometric.isPremetric.self _⟩
  · intro d' hd' hfaith
    have hinv : ∀ f₁ f₂ g₁ g₂ : ℱ, unorderingQuotMap ℱ f₁ = unorderingQuotMap ℱ f₂ →
        unorderingQuotMap ℱ g₁ = unorderingQuotMap ℱ g₂ → d' f₁ g₁ = d' f₂ g₂ := by
      intro f₁ f₂ g₁ g₂ hf hg
      have hf0 : d' f₁ f₂ = 0 := (hfaith f₁ f₂).mpr hf
      have hg0 : d' g₁ g₂ = 0 := (hfaith g₁ g₂).mpr hg
      have h1 : d' f₁ g₁ ≤ d' f₁ f₂ + d' f₂ g₂ + d' g₂ g₁ := by
        have ht1 := hd'.isQuasiPseudometric.triangle f₁ f₂ g₁
        have ht2 := hd'.isQuasiPseudometric.triangle f₂ g₂ g₁
        linarith
      have h2 : d' f₂ g₂ ≤ d' f₂ f₁ + d' f₁ g₁ + d' g₁ g₂ := by
        have ht1 := hd'.isQuasiPseudometric.triangle f₂ f₁ g₂
        have ht2 := hd'.isQuasiPseudometric.triangle f₁ g₁ g₂
        linarith
      rw [hf0, hd'.symm g₂ g₁, hg0, zero_add, add_zero] at h1
      rw [hd'.symm f₂ f₁, hf0, hg0, zero_add, add_zero] at h2
      exact le_antisymm h1 h2
    have hself : ∀ A : indexedCloseds ℱ, quotientMetricOfParam ℱ d' A A = 0 := fun A ↦
      hd'.isQuasiPseudometric.isPremetric.self _
    refine ⟨⟨⟨⟨⟨fun A B ↦ hd'.isQuasiPseudometric.isPremetric.nonneg _ _, hself⟩,
        fun A B C ↦ hd'.isQuasiPseudometric.triangle _ _ _⟩,
      fun A B ↦ hd'.symm _ _⟩, fun {A B} h ↦ ?_⟩,
      fun f g ↦ (quotientMetricOfParam_apply hinv f g).symm⟩
    have hq := (hfaith _ _).mp h
    rw [Function.surjInv_eq (surjective_unorderingQuotMap ℱ) A,
      Function.surjInv_eq (surjective_unorderingQuotMap ℱ) B] at hq
    exact hq

end QuotientPullback

/-! ### Parameterized Hausdorff Representation and Uniform Metric (`lines 514–528`) -/

section UniformParamDist

variable {X Y : Type*} [MetricSpace X]

private lemma infDist_range_eq_iInf [Nonempty Y] (x : X) (g : Y → X) :
    infDist x (Set.range g) = ⨅ y : Y, dist x (g y) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun y ↦ infDist_le_dist_of_mem (Set.mem_range_self y)
  · rw [le_infDist (Set.range_nonempty g)]
    rintro _ ⟨y, rfl⟩
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ y

/-- Parameterized formula for Hausdorff distance (`line 516`):
$d_H(q(f), q(g)) = \max\{\sup_y \inf_{y'} d(f(y), g(y')), \sup_{y'} \inf_y d(f(y), g(y'))\}$. -/
theorem hausdorffDist_ofParam_eq [Nonempty Y] {f g : Y → X}
    (hf : IsBounded (Set.range f)) (hg : IsBounded (Set.range g)) :
    hausdorffDist (BoundedCloseds.ofParam f hf : Set X) (BoundedCloseds.ofParam g hg) =
      max (⨆ y : Y, ⨅ y' : Y, dist (f y) (g y')) (⨆ y' : Y, ⨅ y : Y, dist (f y) (g y')) := by
  simp only [BoundedCloseds.coe_ofParam]
  rw [Metric.hausdorffDist_closure, hausdorffDist_eq_max_iSup_infDist (Set.range_nonempty f) hf
    (Set.range_nonempty g) hg]
  have hfin : hausdorffEDist (Set.range f) (Set.range g) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty f) (Set.range_nonempty g) hf hg
  have hfin' : hausdorffEDist (Set.range g) (Set.range f) ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hbdd1 : BddAbove (Set.range fun y : Y ↦ ⨅ y' : Y, dist (f y) (g y')) := by
    refine ⟨hausdorffDist (Set.range f) (Set.range g), ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [← infDist_range_eq_iInf]
    exact infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfin
  have hinf_symm : ∀ y' : Y, (⨅ y : Y, dist (f y) (g y')) = infDist (g y') (Set.range f) := by
    intro y'
    rw [infDist_range_eq_iInf]
    exact iInf_congr fun y ↦ dist_comm (f y) (g y')
  have hbdd2 : BddAbove (Set.range fun y' : Y ↦ ⨅ y : Y, dist (f y) (g y')) := by
    refine ⟨hausdorffDist (Set.range g) (Set.range f), ?_⟩
    rintro _ ⟨y', rfl⟩
    dsimp only
    rw [hinf_symm y']
    exact infDist_le_hausdorffDist_of_mem (Set.mem_range_self y') hfin'
  have hbddA : BddAbove (Set.range fun a : Set.range f ↦ infDist (a : X) (Set.range g)) := by
    refine ⟨hausdorffDist (Set.range f) (Set.range g), ?_⟩
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfin
  have hbddB : BddAbove (Set.range fun b : Set.range g ↦ infDist (b : X) (Set.range f)) := by
    refine ⟨hausdorffDist (Set.range g) (Set.range f), ?_⟩
    rintro _ ⟨⟨_, y', rfl⟩, rfl⟩
    exact infDist_le_hausdorffDist_of_mem (Set.mem_range_self y') hfin'
  have h1 : (⨆ a : Set.range f, infDist (a : X) (Set.range g)) =
      ⨆ y : Y, ⨅ y' : Y, dist (f y) (g y') := by
    refine le_antisymm (ciSup_le fun ⟨_, y, rfl⟩ ↦ ?_) (ciSup_le fun y ↦ ?_)
    · rw [infDist_range_eq_iInf (f y) g]
      exact le_ciSup hbdd1 y
    · rw [← infDist_range_eq_iInf (f y) g]
      exact le_ciSup hbddA ⟨f y, Set.mem_range_self y⟩
  have h2 : (⨆ b : Set.range g, infDist (b : X) (Set.range f)) =
      ⨆ y' : Y, ⨅ y : Y, dist (f y) (g y') := by
    refine le_antisymm (ciSup_le fun ⟨_, y', rfl⟩ ↦ ?_) (ciSup_le fun y' ↦ ?_)
    · rw [← hinf_symm y']
      exact le_ciSup hbdd2 y'
    · rw [hinf_symm y']
      exact le_ciSup hbddB ⟨g y', Set.mem_range_self y'⟩
  rw [h1, h2]

/-- Uniform distance $d_u(f, g) := \sup_{y \in Y} d(f(y), g(y))$ (`line 527`). -/
@[expose]
noncomputable def uniformParamDist (f g : Y → X) : ℝ :=
  ⨆ y : Y, dist (f y) (g y)

/-- Definitional unfolding of `Metric.uniformParamDist`. -/
theorem uniformParamDist_def (f g : Y → X) :
    uniformParamDist f g = ⨆ y : Y, dist (f y) (g y) := rfl

private lemma bddAbove_range_dist_param {f g : Y → X}
    (hf : IsBounded (Set.range f)) (hg : IsBounded (Set.range g)) :
    BddAbove (Set.range fun y : Y ↦ dist (f y) (g y)) := by
  refine ⟨diam (Set.range f ∪ Set.range g), ?_⟩
  rintro _ ⟨y, rfl⟩
  exact dist_le_diam_of_mem (hf.union hg) (Set.subset_union_left (Set.mem_range_self y))
    (Set.subset_union_right (Set.mem_range_self y))

/-- Nonnegativity of `uniformParamDist`. -/
theorem uniformParamDist_nonneg (f g : Y → X) : 0 ≤ uniformParamDist f g := by
  by_cases hY : Nonempty Y
  · exact Real.iSup_nonneg fun _ ↦ dist_nonneg
  · rw [uniformParamDist_def]
    have : IsEmpty Y := not_nonempty_iff.mp hY
    simp

/-- Pointwise domination by `uniformParamDist` for bounded maps. -/
theorem dist_le_uniformParamDist {f g : Y → X}
    (hf : IsBounded (Set.range f)) (hg : IsBounded (Set.range g)) (y : Y) :
    dist (f y) (g y) ≤ uniformParamDist f g :=
  le_ciSup (bddAbove_range_dist_param hf hg) y

/-- `uniformParamDist` is a metric on `boundedParamFunctions X Y` (`line 525`). -/
theorem isMetricDist_uniformParamDist :
    QuasiUniformity.IsMetricDist
      (fun f g : boundedParamFunctions X Y ↦ uniformParamDist f.1 g.1) := by
  refine ⟨⟨⟨⟨fun f g ↦ uniformParamDist_nonneg f.1 g.1, fun f ↦ ?_⟩, fun f g h ↦ ?_⟩,
      fun f g ↦ ?_⟩, fun {f g} h ↦ ?_⟩
  · simp [uniformParamDist_def]
  · by_cases hY : Nonempty Y
    · refine ciSup_le fun y ↦ ?_
      exact (dist_triangle (f.1 y) (g.1 y) (h.1 y)).trans (add_le_add
        (dist_le_uniformParamDist f.2 g.2 y) (dist_le_uniformParamDist g.2 h.2 y))
    · have : IsEmpty Y := not_nonempty_iff.mp hY
      simp [uniformParamDist_def]
  · simp only [uniformParamDist_def]
    exact iSup_congr fun y ↦ dist_comm (f.1 y) (g.1 y)
  · ext y
    by_cases hY : Nonempty Y
    · have hle : dist (f.1 y) (g.1 y) ≤ uniformParamDist f.1 g.1 :=
        dist_le_uniformParamDist f.2 g.2 y
      dsimp only at h
      rw [h] at hle
      exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)
    · exact False.elim (hY ⟨y⟩)

/-- Hausdorff distance is dominated by the uniform metric (`line 541`):
$d_H(q(f), q(g)) \le d_u(f, g)$. -/
theorem hausdorffDist_ofParam_le_uniformParamDist [Nonempty Y] {f g : Y → X}
    (hf : IsBounded (Set.range f)) (hg : IsBounded (Set.range g)) :
    hausdorffDist (BoundedCloseds.ofParam f hf : Set X) (BoundedCloseds.ofParam g hg) ≤
      uniformParamDist f g := by
  rw [hausdorffDist_ofParam_eq hf hg]
  refine max_le (ciSup_le fun y ↦ ?_) (ciSup_le fun y' ↦ ?_)
  · exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ y).trans
      (dist_le_uniformParamDist hf hg y)
  · exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ y').trans
      (dist_le_uniformParamDist hf hg y')

end UniformParamDist

/-! ### $L^p(X, \nu)$-Integral Hausdorff Distance (`Example AvgHausDist`, `Remark HDRrmk4`) -/

section WeightedMeasure

variable {X : Type*}

/-- Globally weighted measure $\nu_\rho := \rho \, d\nu$ repairing `Example AvgHausDist`. -/
@[expose]
noncomputable def weightedMeasure [MeasurableSpace X] (ν : Measure X) (ρ : X → ℝ) : Measure X :=
  ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)

/-- Definitional unfolding of `Metric.weightedMeasure`. -/
theorem weightedMeasure_def [MeasurableSpace X] (ν : Measure X) (ρ : X → ℝ) :
    weightedMeasure ν ρ = ν.withDensity fun x ↦ ENNReal.ofReal (ρ x) := rfl

/-- Normalization factor $\Lambda(p) := \left(\int_X \rho(x)\,d\nu_x\right)^{1/p}$
(`line 523`). -/
@[expose]
noncomputable def lpHausdorffWeight [MeasurableSpace X] (ν : Measure X) (ρ : X → ℝ)
    (p : ℝ) : ℝ :=
  ((weightedMeasure ν ρ Set.univ).toReal) ^ (1 / p)

/-- Definitional unfolding of `Metric.lpHausdorffWeight`. -/
theorem lpHausdorffWeight_def [MeasurableSpace X] (ν : Measure X) (ρ : X → ℝ) (p : ℝ) :
    lpHausdorffWeight ν ρ p = ((weightedMeasure ν ρ Set.univ).toReal) ^ (1 / p) := rfl

/-- Full-support preservation under a positive measurable density `ρ`. -/
theorem isOpenPosMeasure_weightedMeasure [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [ν.IsOpenPosMeasure] {ρ : X → ℝ}
    (hρ_meas : Measurable ρ) (hρ_pos : ∀ x, 0 < ρ x) :
    (weightedMeasure ν ρ).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  intro h0
  rw [weightedMeasure, withDensity_apply _ hU.measurableSet] at h0
  have hae : (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[ν.restrict U] 0 :=
    (lintegral_eq_zero_iff hρ_meas.ennreal_ofReal).mp h0
  have hzero : ν U = 0 := by
    have huniv : (ν.restrict U) Set.univ = 0 :=
      measure_mono_null (fun x _ ↦ by simp [(hρ_pos x).not_ge]) hae
    simpa [Measure.restrict_apply_univ] using huniv
  exact (hU.measure_pos ν hUne).ne' hzero

/-- Finiteness of `weightedMeasure ν ρ Set.univ` for an integrable density `ρ`. -/
theorem weightedMeasure_univ_lt_top [MeasurableSpace X] {ν : Measure X} {ρ : X → ℝ}
    (hρ_int : Integrable ρ ν) : weightedMeasure ν ρ Set.univ < ⊤ := by
  rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hρ_int.lintegral_lt_top

end WeightedMeasure

section AvgHausDistBasic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Repaired $L^p(X, \nu)$-integral Hausdorff distance (`Example AvgHausDist`, `Eq. (538)`):
for $1 \le p \le \infty$ (`p : ℝ≥0∞`),
$d_{p, \nu}(A, B) := \left(\int_X |\mathrm{dist}(x, A) - \mathrm{dist}(x, B)|^p
\rho(x)\,d\nu_x\right)^{1/p}$ (and $\mathrm{ess\,sup}_X |\mathrm{dist}(x, A) - \mathrm{dist}(x, B)|
= d_H(A, B)$ at $p = \infty$). -/
@[expose]
noncomputable def lpWeightedHausdorffDist (ν : Measure X) (ρ : X → ℝ) (p : ℝ≥0∞)
    (A B : BoundedCloseds X) : ℝ :=
  (eLpNorm (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) p (weightedMeasure ν ρ)).toReal

/-- Definitional unfolding of `Metric.lpWeightedHausdorffDist`. -/
theorem lpWeightedHausdorffDist_def (ν : Measure X) (ρ : X → ℝ) (p : ℝ≥0∞)
    (A B : BoundedCloseds X) :
    lpWeightedHausdorffDist ν ρ p A B =
      (eLpNorm (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) p
        (weightedMeasure ν ρ)).toReal := rfl

/-- Nonnegativity of `lpWeightedHausdorffDist`. -/
theorem lpWeightedHausdorffDist_nonneg (ν : Measure X) (ρ : X → ℝ) (p : ℝ≥0∞)
    (A B : BoundedCloseds X) : 0 ≤ lpWeightedHausdorffDist ν ρ p A B :=
  ENNReal.toReal_nonneg

/-- Vanishing on the diagonal for `lpWeightedHausdorffDist`. -/
theorem lpWeightedHausdorffDist_self (ν : Measure X) (ρ : X → ℝ) (p : ℝ≥0∞)
    (A : BoundedCloseds X) : lpWeightedHausdorffDist ν ρ p A A = 0 := by
  rw [lpWeightedHausdorffDist_def ν ρ p A A]
  simp

/-- Symmetry of `lpWeightedHausdorffDist`. -/
theorem lpWeightedHausdorffDist_comm (ν : Measure X) (ρ : X → ℝ) (p : ℝ≥0∞)
    (A B : BoundedCloseds X) :
    lpWeightedHausdorffDist ν ρ p A B = lpWeightedHausdorffDist ν ρ p B A := by
  simp only [lpWeightedHausdorffDist, abs_sub_comm]

/-- `lpWeightedHausdorffDist` belongs to the postmeasure family (`Definition PostMeasFam`). -/
theorem lpWeightedHausdorffDist_inPostmeasureFamily (ν : Measure X) (ρ : X → ℝ) (p : ℝ≥0∞) :
    InPostmeasureFamily (lpWeightedHausdorffDist ν ρ p) :=
  inPostmeasureFamily_of_nonneg_symm_self (lpWeightedHausdorffDist_nonneg ν ρ p)
    (lpWeightedHausdorffDist_comm ν ρ p) (lpWeightedHausdorffDist_self ν ρ p)

end AvgHausDistBasic

section AvgHausDistHelpers

variable {X : Type*} [MetricSpace X]

private lemma continuous_abs_infDist_sub (A B : BoundedCloseds X) :
    Continuous (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) :=
  ((continuous_infDist_pt (A : Set X)).sub (continuous_infDist_pt (B : Set X))).abs

private lemma bddAbove_abs_infDist_sub' {A B : Set X} (hA : A.Nonempty) (hbA : IsBounded A)
    (hB : B.Nonempty) (hbB : IsBounded B) :
    BddAbove (Set.range fun x : X ↦ |infDist x A - infDist x B|) := by
  have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine ⟨hausdorffDist A B, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [abs_sub_le_iff]
  exact ⟨by linarith [infDist_le_infDist_add_hausdorffDist hfin' (x := x),
      hausdorffDist_comm (s := A) (t := B)],
    by linarith [infDist_le_infDist_add_hausdorffDist hfin (x := x)]⟩

end AvgHausDistHelpers

section AvgHausDistSection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma eLpNorm_abs_infDist_sub_lt_top {ν : Measure X} {ρ : X → ℝ} (hρ_int : Integrable ρ ν)
    (p : ℝ≥0∞) (A B : BoundedCloseds X) :
    eLpNorm (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) p (weightedMeasure ν ρ) < ⊤ := by
  have hmeas : AEStronglyMeasurable (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
      (weightedMeasure ν ρ) := (continuous_abs_infDist_sub A B).aestronglyMeasurable
  have hbd : ∀ᵐ x ∂weightedMeasure ν ρ,
      ‖|infDist x (A : Set X) - infDist x B|‖ ≤ hausdorffDist (A : Set X) B := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, hausdorffDist_eq_iSup_abs_infDist_sub A.nonempty A.isBounded
      B.nonempty B.isBounded]
    have : Nonempty X := ⟨A.nonempty.some⟩
    exact le_ciSup (bddAbove_abs_infDist_sub' A.nonempty A.isBounded B.nonempty B.isBounded) x
  have hle := eLpNorm_le_of_ae_bound (p := p) hmeas hbd
  refine hle.trans_lt ?_
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hptop : p = ⊤
    · subst hptop; simp [ENNReal.ofReal_lt_top]
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (weightedMeasure_univ_lt_top hρ_int).ne) ENNReal.ofReal_lt_top

/-- Exact integral formula for `lpWeightedHausdorffDist` when `0 < q < ∞`. -/
theorem lpWeightedHausdorffDist_eq_lintegral (ν : Measure X) {ρ : X → ℝ} (hρ_meas : Measurable ρ)
    {q : ℝ} (hq : 0 < q) (A B : BoundedCloseds X) :
    lpWeightedHausdorffDist ν ρ (ENNReal.ofReal q) A B =
      ((∫⁻ x : X, ENNReal.ofReal |infDist x (A : Set X) - infDist x B| ^ q *
        ENNReal.ofReal (ρ x) ∂ν).toReal) ^ (1 / q) := by
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
      (weightedMeasure ν ρ) := (continuous_abs_infDist_sub A B).aestronglyMeasurable
  rw [lpWeightedHausdorffDist, eLpNorm_eq_eLpNorm' hp0 hptop hmeas, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hq.le, weightedMeasure, lintegral_withDensity_eq_lintegral_mul ν
      hρ_meas.ennreal_ofReal ((continuous_abs_infDist_sub A B).measurable.eNorm.pow_const q)]
  have hrew : (∫⁻ a : X, ((fun x ↦ ENNReal.ofReal (ρ x)) *
      fun x ↦ ‖|infDist x (A : Set X) - infDist x B|‖ₑ ^ q) a ∂ν) =
      ∫⁻ x : X, ENNReal.ofReal |infDist x (A : Set X) - infDist x B| ^ q *
        ENNReal.ofReal (ρ x) ∂ν := by
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (ρ x) * ‖|infDist x (A : Set X) - infDist x B|‖ₑ ^ q = _
    rw [Real.eNorm_eq_ofReal_abs, abs_abs, mul_comm]
  rw [hrew, ENNReal.toReal_rpow]

/-- Triangle inequality for `lpWeightedHausdorffDist` (`1 ≤ p ≤ ∞`) via Minkowski's inequality
(`MeasureTheory.eLpNorm_add_le`). -/
theorem lpWeightedHausdorffDist_triangle {ν : Measure X} {ρ : X → ℝ} (hρ_int : Integrable ρ ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (A B C : BoundedCloseds X) :
    lpWeightedHausdorffDist ν ρ p A B ≤
      lpWeightedHausdorffDist ν ρ p A C + lpWeightedHausdorffDist ν ρ p C B := by
  let f : X → ℝ := fun x ↦ |infDist x (A : Set X) - infDist x C|
  let g : X → ℝ := fun x ↦ |infDist x (C : Set X) - infDist x B|
  let h : X → ℝ := fun x ↦ |infDist x (A : Set X) - infDist x B|
  have hmeas_h : AEStronglyMeasurable h (weightedMeasure ν ρ) :=
    (continuous_abs_infDist_sub A B).aestronglyMeasurable
  have hmono : eLpNorm h p (weightedMeasure ν ρ) ≤ eLpNorm (f + g) p (weightedMeasure ν ρ) := by
    refine eLpNorm_mono_eNorm hmeas_h fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
    have htri : |infDist x (A : Set X) - infDist x B| ≤ f x + g x := abs_sub_le _ _ _
    have hadd_nonneg : 0 ≤ f x + g x := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Pi.add_apply, abs_of_nonneg hadd_nonneg]
    exact ENNReal.ofReal_le_ofReal htri
  have hmink : eLpNorm (f + g) p (weightedMeasure ν ρ) ≤
      eLpNorm f p (weightedMeasure ν ρ) + eLpNorm g p (weightedMeasure ν ρ) :=
    eLpNorm_add_le hp
  have hf_top : eLpNorm f p (weightedMeasure ν ρ) ≠ ⊤ :=
    (eLpNorm_abs_infDist_sub_lt_top hρ_int p A C).ne
  have hg_top : eLpNorm g p (weightedMeasure ν ρ) ≠ ⊤ :=
    (eLpNorm_abs_infDist_sub_lt_top hρ_int p C B).ne
  have hsum_top : eLpNorm f p (weightedMeasure ν ρ) + eLpNorm g p (weightedMeasure ν ρ) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf_top, hg_top⟩
  have hreal := ENNReal.toReal_mono hsum_top (hmono.trans hmink)
  rwa [ENNReal.toReal_add hf_top hg_top] at hreal

/-- Faithfulness of `lpWeightedHausdorffDist` for `1 ≤ p ≤ ∞` under full-support `ν` and
positive integrable measurable `ρ`. -/
theorem lpWeightedHausdorffDist_eq_zero_iff {ν : Measure X} [ν.IsOpenPosMeasure] {ρ : X → ℝ}
    (hρ_meas : Measurable ρ) (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {A B : BoundedCloseds X} :
    lpWeightedHausdorffDist ν ρ p A B = 0 ↔ A = B := by
  constructor
  · intro h
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have htop : eLpNorm (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) p
        (weightedMeasure ν ρ) ≠ ⊤ := (eLpNorm_abs_infDist_sub_lt_top hρ_int p A B).ne
    have he0 : eLpNorm (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) p
        (weightedMeasure ν ρ) = 0 := ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right htop
    have hae : (fun x : X ↦ |infDist x (A : Set X) - infDist x B|) =ᵐ[weightedMeasure ν ρ] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp he0
    have hopenPos : (weightedMeasure ν ρ).IsOpenPosMeasure :=
      isOpenPosMeasure_weightedMeasure hρ_meas hρ_pos
    have hzero : ∀ x : X, |infDist x (A : Set X) - infDist x B| = 0 := fun x ↦ by
      by_contra hne
      have hpos : 0 < |infDist x (A : Set X) - infDist x B| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      let U : Set X := {y : X | 0 < |infDist y (A : Set X) - infDist y B|}
      have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_abs_infDist_sub A B)
      have hUpos : 0 < weightedMeasure ν ρ U :=
        @IsOpen.measure_pos _ _ _ (weightedMeasure ν ρ) hopenPos U hUopen ⟨x, hpos⟩
      have hUnull : weightedMeasure ν ρ U = 0 :=
        measure_mono_null (fun y hy ↦ ne_of_gt hy) hae
      exact hUpos.ne' hUnull
    have : Nonempty X := ⟨A.nonempty.some⟩
    have hdH : hausdorffDist (A : Set X) B = 0 := by
      rw [hausdorffDist_eq_iSup_abs_infDist_sub A.nonempty A.isBounded B.nonempty B.isBounded]
      simp [hzero]
    exact eq_of_dist_eq_zero (by simpa [BoundedCloseds.dist_eq] using hdH)
  · rintro rfl; exact lpWeightedHausdorffDist_self ν ρ p A

/-- `lpWeightedHausdorffDist ν ρ p` is a genuine metric on `BoundedCloseds X`
(`Example AvgHausDist`) for every `1 ≤ p ≤ ∞`. -/
theorem isMetricDist_lpWeightedHausdorffDist {ν : Measure X} [ν.IsOpenPosMeasure] {ρ : X → ℝ}
    (hρ_meas : Measurable ρ) (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    QuasiUniformity.IsMetricDist (lpWeightedHausdorffDist ν ρ p) :=
  ⟨⟨⟨⟨lpWeightedHausdorffDist_nonneg ν ρ p, lpWeightedHausdorffDist_self ν ρ p⟩,
      fun A B C ↦ lpWeightedHausdorffDist_triangle hρ_int hp A C B⟩,
    lpWeightedHausdorffDist_comm ν ρ p⟩,
   fun {_ _} h ↦ (lpWeightedHausdorffDist_eq_zero_iff hρ_meas hρ_pos hρ_int hp).mp h⟩

/-- Quantitative upper bounds (`lines 539–540` of `Example AvgHausDist`):
`d_{p, ν}(q(f), q(g)) ≤ Λ(p) * d_H(q(f), q(g)) ≤ Λ(p) * d_u(f, g)`. -/
theorem lpWeightedHausdorffDist_le_bounds {Y : Type*} [Nonempty Y] {ν : Measure X} {ρ : X → ℝ}
    (hρ_int : Integrable ρ ν) {q : ℝ} (hq : 1 ≤ q) {f g : Y → X}
    (hf : IsBounded (Set.range f)) (hg : IsBounded (Set.range g)) :
    lpWeightedHausdorffDist ν ρ (ENNReal.ofReal q) (BoundedCloseds.ofParam f hf)
        (BoundedCloseds.ofParam g hg) ≤
      lpHausdorffWeight ν ρ q *
        hausdorffDist (BoundedCloseds.ofParam f hf : Set X) (BoundedCloseds.ofParam g hg) ∧
      lpHausdorffWeight ν ρ q *
        hausdorffDist (BoundedCloseds.ofParam f hf : Set X) (BoundedCloseds.ofParam g hg) ≤
      lpHausdorffWeight ν ρ q * uniformParamDist f g := by
  have hmeas : AEStronglyMeasurable (fun x : X ↦
      |infDist x (BoundedCloseds.ofParam f hf : Set X) - infDist x (BoundedCloseds.ofParam g hg)|)
      (weightedMeasure ν ρ) :=
    (continuous_abs_infDist_sub _ _).aestronglyMeasurable
  have hbd : ∀ᵐ x ∂weightedMeasure ν ρ,
      ‖|infDist x (BoundedCloseds.ofParam f hf : Set X) -
        infDist x (BoundedCloseds.ofParam g hg)|‖ ≤
      hausdorffDist (BoundedCloseds.ofParam f hf : Set X) (BoundedCloseds.ofParam g hg) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, hausdorffDist_eq_iSup_abs_infDist_sub
      (BoundedCloseds.ofParam f hf).nonempty (BoundedCloseds.ofParam f hf).isBounded
      (BoundedCloseds.ofParam g hg).nonempty (BoundedCloseds.ofParam g hg).isBounded]
    have : Nonempty X := ⟨(BoundedCloseds.ofParam f hf).nonempty.some⟩
    exact le_ciSup (bddAbove_abs_infDist_sub' (BoundedCloseds.ofParam f hf).nonempty
      (BoundedCloseds.ofParam f hf).isBounded (BoundedCloseds.ofParam g hg).nonempty
      (BoundedCloseds.ofParam g hg).isBounded) x
  have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q) hmeas hbd
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hq), ← one_div] at hle
  have hmul_top : (weightedMeasure ν ρ Set.univ) ^ (1 / q) *
      ENNReal.ofReal (hausdorffDist (BoundedCloseds.ofParam f hf : Set X)
        (BoundedCloseds.ofParam g hg)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (weightedMeasure_univ_lt_top hρ_int).ne).ne ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hmul_top hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hausdorffDist_nonneg] at hreal
  refine ⟨hreal, mul_le_mul_of_nonneg_left (hausdorffDist_ofParam_le_uniformParamDist hf hg) ?_⟩
  exact Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Intermediate supremum bound (`lines 538–540` of `Example AvgHausDist`):
$d_{p, \nu}(q(f), q(g)) \le \left(\int_X \sup_y |d(x, f(y)) - d(x, g(y))|^p
\rho(x)\,d\nu_x\right)^{1/p} \le \Lambda(p)\,d_u(f, g)$. -/
theorem lpWeightedHausdorffDist_le_iSup_param {Y : Type*} [Nonempty Y] {ν : Measure X} {ρ : X → ℝ}
    (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ ν) {q : ℝ} (hq : 1 ≤ q) {f g : Y → X}
    (hf : IsBounded (Set.range f)) (hg : IsBounded (Set.range g)) :
    lpWeightedHausdorffDist ν ρ (ENNReal.ofReal q) (BoundedCloseds.ofParam f hf)
        (BoundedCloseds.ofParam g hg) ≤
      ((∫⁻ x : X, ENNReal.ofReal (⨆ y : Y, |dist x (f y) - dist x (g y)|) ^ q *
        ENNReal.ofReal (ρ x) ∂ν).toReal) ^ (1 / q) ∧
      ((∫⁻ x : X, ENNReal.ofReal (⨆ y : Y, |dist x (f y) - dist x (g y)|) ^ q *
        ENNReal.ofReal (ρ x) ∂ν).toReal) ^ (1 / q) ≤
      lpHausdorffWeight ν ρ q * uniformParamDist f g := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let M : X → ℝ := fun x ↦ ⨆ y : Y, |dist x (f y) - dist x (g y)|
  have hsub_le : ∀ x : X, ∀ y : Y, |dist x (f y) - dist x (g y)| ≤ uniformParamDist f g := by
    intro x y
    have h1 : |dist x (f y) - dist x (g y)| ≤ dist (f y) (g y) := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith [dist_triangle x (g y) (f y), dist_comm (g y) (f y)],
        by linarith [dist_triangle x (f y) (g y)]⟩
    exact h1.trans (dist_le_uniformParamDist hf hg y)
  have hbdd : ∀ x : X, BddAbove (Set.range fun y : Y ↦ |dist x (f y) - dist x (g y)|) := fun x ↦
    ⟨uniformParamDist f g, by rintro _ ⟨y, rfl⟩; exact hsub_le x y⟩
  have hM_le_du : ∀ x : X, M x ≤ uniformParamDist f g := fun x ↦ ciSup_le fun y ↦ hsub_le x y
  have hpt : ∀ x : X,
      |infDist x (BoundedCloseds.ofParam f hf : Set X) -
          infDist x (BoundedCloseds.ofParam g hg : Set X)| ≤ M x := by
    intro x
    simp only [BoundedCloseds.coe_ofParam, infDist_closure, infDist_range_eq_iInf]
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_ciInf fun y : Y ↦ ?_
      have h1 : ⨅ z : Y, dist x (f z) ≤ dist x (f y) :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ y
      have h2 : dist x (f y) - dist x (g y) ≤ M x :=
        (le_abs_self _).trans (le_ciSup (hbdd x) y)
      linarith
    · rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_ciInf fun y : Y ↦ ?_
      have h1 : ⨅ z : Y, dist x (g z) ≤ dist x (g y) :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ y
      have h2 : dist x (g y) - dist x (f y) ≤ M x := by
        rw [← neg_sub (dist x (f y)) (dist x (g y))]
        exact (neg_le_abs _).trans (le_ciSup (hbdd x) y)
      linarith
  have hI_le : (∫⁻ x : X, ENNReal.ofReal (M x) ^ q * ENNReal.ofReal (ρ x) ∂ν) ≤
      ENNReal.ofReal (uniformParamDist f g) ^ q * weightedMeasure ν ρ Set.univ := by
    rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_const_mul _ hρ_meas.ennreal_ofReal]
    refine lintegral_mono fun x ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hM_le_du x)) hq0.le) zero_le
  have htop : (∫⁻ x : X, ENNReal.ofReal (M x) ^ q * ENNReal.ofReal (ρ x) ∂ν) ≠ ⊤ :=
    (hI_le.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      (weightedMeasure_univ_lt_top hρ_int))).ne
  have hmul_top : ENNReal.ofReal (uniformParamDist f g) ^ q * weightedMeasure ν ρ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne
      (weightedMeasure_univ_lt_top hρ_int).ne
  refine ⟨?_, ?_⟩
  · rw [lpWeightedHausdorffDist_eq_lintegral ν hρ_meas hq0]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono htop ?_) (by positivity)
    refine lintegral_mono fun x ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpt x)) hq0.le) zero_le
  · have hreal := ENNReal.toReal_mono hmul_top hI_le
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (uniformParamDist_nonneg f g)] at hreal
    have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (uniformParamDist_nonneg f g) q) ENNReal.toReal_nonneg,
      ← Real.rpow_mul (uniformParamDist_nonneg f g), mul_one_div_cancel hq0.ne',
      Real.rpow_one, mul_comm] at hrpow
    exact hrpow

/-- Exact recovery of `hausdorffDist` at $p = \infty$ (`Remark HDRrmk4`, `line 541`):
$d_{\infty, \nu}(A, B) = d_H(A, B)$. -/
theorem lpWeightedHausdorffDist_top_eq_hausdorffDist {ν : Measure X} [ν.IsOpenPosMeasure]
    {ρ : X → ℝ} (hρ_meas : Measurable ρ) (hρ_pos : ∀ x, 0 < ρ x) (A B : BoundedCloseds X) :
    lpWeightedHausdorffDist ν ρ ⊤ A B = hausdorffDist (A : Set X) B := by
  have hmeas : AEStronglyMeasurable (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
      (weightedMeasure ν ρ) := (continuous_abs_infDist_sub A B).aestronglyMeasurable
  rw [lpWeightedHausdorffDist, eLpNorm_exponent_top hmeas]
  have hbd : ∀ᵐ x ∂weightedMeasure ν ρ,
      ‖|infDist x (A : Set X) - infDist x B|‖ ≤ hausdorffDist (A : Set X) B := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, hausdorffDist_eq_iSup_abs_infDist_sub A.nonempty A.isBounded
      B.nonempty B.isBounded]
    have : Nonempty X := ⟨A.nonempty.some⟩
    exact le_ciSup (bddAbove_abs_infDist_sub' A.nonempty A.isBounded B.nonempty B.isBounded) x
  have hup : eLpNormEssSup (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
      (weightedMeasure ν ρ) ≤ ENNReal.ofReal (hausdorffDist (A : Set X) B) :=
    eLpNormEssSup_le_of_ae_bound hbd
  have hlow : ENNReal.ofReal (hausdorffDist (A : Set X) B) ≤
      eLpNormEssSup (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
        (weightedMeasure ν ρ) := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt_real : (eLpNormEssSup (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
        (weightedMeasure ν ρ)).toReal < hausdorffDist (A : Set X) B :=
      ((ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) ENNReal.ofReal_ne_top).mpr hlt).trans_eq
        (ENNReal.toReal_ofReal hausdorffDist_nonneg)
    have hrepr := hausdorffDist_eq_iSup_abs_infDist_sub A.nonempty A.isBounded
      B.nonempty B.isBounded
    have : Nonempty X := ⟨A.nonempty.some⟩
    obtain ⟨x₀, hx₀⟩ := exists_lt_of_lt_ciSup (hrepr ▸ hlt_real)
    let c := (eLpNormEssSup (fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
      (weightedMeasure ν ρ)).toReal
    let U : Set X := {x : X | c < |infDist x (A : Set X) - infDist x B|}
    have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_abs_infDist_sub A B)
    have hopenPos : (weightedMeasure ν ρ).IsOpenPosMeasure :=
      isOpenPosMeasure_weightedMeasure hρ_meas hρ_pos
    have hUpos : 0 < weightedMeasure ν ρ U :=
      @IsOpen.measure_pos _ _ _ (weightedMeasure ν ρ) hopenPos U hUopen ⟨x₀, hx₀⟩
    have hae := ae_le_eLpNormEssSup (μ := weightedMeasure ν ρ)
      (f := fun x : X ↦ |infDist x (A : Set X) - infDist x B|)
    have hUnull : weightedMeasure ν ρ U = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) hae
      intro hle
      have hreal := ENNReal.toReal_mono (ne_top_of_lt hlt) hle
      rw [Real.eNorm_eq_ofReal_abs, abs_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
      exact hy.not_ge hreal
    exact hUpos.ne' hUnull
  rw [le_antisymm hup hlow, ENNReal.toReal_ofReal hausdorffDist_nonneg]

/-- Concrete non-degenerate intended-domain witness for `Example AvgHausDist` on `ℝ` with
Lebesgue measure `volume` and positive Gaussian weight `ρ x = Real.exp (-x^2)`. -/
theorem lpWeightedHausdorffDist_real_gaussian_isMetricDist {p : ℝ≥0∞} (hp : 1 ≤ p) :
    QuasiUniformity.IsMetricDist
      (lpWeightedHausdorffDist (volume : Measure ℝ) (fun x : ℝ ↦ Real.exp (-x ^ 2)) p) := by
  refine isMetricDist_lpWeightedHausdorffDist (by fun_prop) (fun x ↦ Real.exp_pos _) ?_ hp
  simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one

end AvgHausDistSection

section MeasureTheoreticalFamily

/-- Measure-theoretical symmetric-difference distance (`Question A`, `line 186`):
$d_\mu(A, B) := \mu(\Delta(A, B))$ for a measure $\mu$ on $X$. -/
@[expose]
noncomputable def measureSymmDiffDist {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : Set X) : ℝ :=
  (μ (symmDiff A B)).toReal

/-- Definitional unfolding of `measureSymmDiffDist`. -/
theorem measureSymmDiffDist_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : Set X) :
    measureSymmDiffDist μ A B = (μ (symmDiff A B)).toReal := rfl

/-- The measure-theoretical symmetric-difference distance belongs to `InPostmeasureFamily`
(`Question A`, `lines 186–191`). -/
theorem measureSymmDiffDist_inPostmeasureFamily {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    InPostmeasureFamily (measureSymmDiffDist μ) :=
  inPostmeasureFamily_of_nonneg_symm_self
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun A B ↦ by simp only [measureSymmDiffDist, symmDiff_comm])
    (fun A ↦ by simp [measureSymmDiffDist])

end MeasureTheoreticalFamily

end Papers.arxiv_2503_10815

end
