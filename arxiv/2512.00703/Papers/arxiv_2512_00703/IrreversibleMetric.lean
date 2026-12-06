module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Irreversible Metric Measure Spaces and Concentration of Lipschitz Functions

This module formalizes irreversible and reversible metric spaces, forward and backward balls and
open thickenings, irreversible metric measure spaces, the asymmetric concentration function,
normal and exponential concentration, asymmetric Lipschitz functions, medians, and the fundamental
upper-tail, lower-tail, and two-sided median deviation bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_00703.IsIrreversibleMetric`: nonnegativity, separation, and directed
  triangle inequality for an asymmetric distance `d : X → X → ℝ`.
- `Papers.arxiv_2512_00703.IsReversibleMetric`: irreversible metric satisfying symmetry.
- `Papers.arxiv_2512_00703.asymmetricLineDist`: genuinely irreversible piecewise-linear metric
  on `ℝ`.
- `Papers.arxiv_2512_00703.forwardBall`, `Papers.arxiv_2512_00703.backwardBall`: open forward
  and backward balls centered at a point.
- `Papers.arxiv_2512_00703.IsIrreversibleMetricMeasureSpace`: irreversible metric space equipped
  with a jointly continuous distance and a Borel probability measure.
- `Papers.arxiv_2512_00703.forwardThickening`, `Papers.arxiv_2512_00703.backwardThickening`:
  forward and backward open `r`-neighborhoods of a subset.
- `Papers.arxiv_2512_00703.concentrationFunction`: asymmetric concentration function
  `\alpha_{(X, d, \mu)}(r)`.
- `Papers.arxiv_2512_00703.HasNormalConcentrationWith`,
  `Papers.arxiv_2512_00703.HasNormalConcentration`,
  `Papers.arxiv_2512_00703.HasExponentialConcentrationWith`,
  `Papers.arxiv_2512_00703.HasExponentialConcentration`: normal and exponential concentration.
- `Papers.arxiv_2512_00703.IsIrrevLipschitz`, `Papers.arxiv_2512_00703.irrevLipSet`:
  one-sided `L`-Lipschitz condition `f z - f x ≤ L * d x z` and set `\mathrm{Lip}_L(X)`.
- `Papers.arxiv_2512_00703.IsMedian`, `Papers.arxiv_2512_00703.exists_isMedian`: medians of
  measurable real-valued functions on probability spaces and their existence.
- `Papers.arxiv_2512_00703.measureReal_ge_median_add_le`,
  `Papers.arxiv_2512_00703.measureReal_le_median_sub_le`,
  `Papers.arxiv_2512_00703.measureReal_abs_sub_median_ge_le`: median deviation inequalities.

## Source correspondence

- `arXiv:2512.00703`, §2.1, Definition 2.1: `IsIrreversibleMetric`, `IsReversibleMetric`,
  `forwardBall`, `backwardBall`.
- `arXiv:2512.00703`, §3, eqs. `\label{confun}`, `\label{exp}`:
  `IsIrreversibleMetricMeasureSpace`, `forwardThickening`, `backwardThickening`,
  `concentrationFunction`, `concentrationFunction_le_half`,
  `tendsto_concentrationFunction_atTop`, `HasNormalConcentrationWith`, `HasNormalConcentration`,
  `HasExponentialConcentrationWith`, `HasExponentialConcentration`.
- `arXiv:2512.00703`, §3, Definition 3.1 and eqs. `\label{mf1}`, `\label{mf3}`:
  `IsIrrevLipschitz`, `irrevLipSet`, `IsMedian`, `exists_isMedian`,
  `measureReal_ge_median_add_le`, `measureReal_le_median_sub_le`,
  `measureReal_abs_sub_median_ge_le`.

## Formalization scope & standing assumptions

- `IsIrreversibleMetricMeasureSpace d μ` makes explicit two standing regularity assumptions:
  joint continuity `continuous_dist : Continuous (Function.uncurry d)` on `X × X` and
  `OpensMeasurableSpace X` alongside `IsProbabilityMeasure μ` so open balls and open
  thickenings `B^±(A, r)` are Borel measurable and every `L`-Lipschitz function is measurable.
  Both `(ℝ, asymmetricLineDist a b, μ)` and connected smooth Finsler manifolds `(M, d_F, 𝔪)`
  satisfy these assumptions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00703

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Irreversible and reversible metric spaces -/

/-- A function `d : X → X → ℝ` is an irreversible metric on `X` if it is nonnegative, vanishes if
and only if its arguments coincide, and satisfies the directed triangle inequality
`d x₁ x₃ ≤ d x₁ x₂ + d x₂ x₃`. -/
def IsIrreversibleMetric {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x₁ x₂, 0 ≤ d x₁ x₂) ∧
    (∀ x₁ x₂, d x₁ x₂ = 0 ↔ x₁ = x₂) ∧
    (∀ x₁ x₂ x₃, d x₁ x₃ ≤ d x₁ x₂ + d x₂ x₃)

theorem isIrreversibleMetric_def {X : Type*} (d : X → X → ℝ) :
    IsIrreversibleMetric d =
      ((∀ x₁ x₂, 0 ≤ d x₁ x₂) ∧
        (∀ x₁ x₂, d x₁ x₂ = 0 ↔ x₁ = x₂) ∧
        (∀ x₁ x₂ x₃, d x₁ x₃ ≤ d x₁ x₂ + d x₂ x₃)) := by
  rfl

@[simp, grind =]
theorem isIrreversibleMetric_iff {X : Type*} {d : X → X → ℝ} :
    IsIrreversibleMetric d ↔
      (∀ x₁ x₂, 0 ≤ d x₁ x₂) ∧
        (∀ x₁ x₂, d x₁ x₂ = 0 ↔ x₁ = x₂) ∧
        (∀ x₁ x₂ x₃, d x₁ x₃ ≤ d x₁ x₂ + d x₂ x₃) :=
  Iff.rfl

/-- Nonnegativity of an irreversible metric. -/
theorem IsIrreversibleMetric.nonneg {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) (x₁ x₂ : X) : 0 ≤ d x₁ x₂ :=
  hd.1 x₁ x₂

/-- Zero-distance characterization for an irreversible metric. -/
theorem IsIrreversibleMetric.eq_zero_iff {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) {x₁ x₂ : X} : d x₁ x₂ = 0 ↔ x₁ = x₂ :=
  hd.2.1 x₁ x₂

/-- Vanishing of an irreversible metric on the diagonal. -/
theorem IsIrreversibleMetric.self {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) (x : X) : d x x = 0 :=
  (hd.eq_zero_iff).mpr rfl

/-- Strict positivity of an irreversible metric off the diagonal. -/
theorem IsIrreversibleMetric.pos_iff {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) {x₁ x₂ : X} : 0 < d x₁ x₂ ↔ x₁ ≠ x₂ := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h heq ↦ h.2 (hd.eq_zero_iff.mpr heq).symm,
    fun hne ↦ ⟨hd.nonneg x₁ x₂, fun h0 ↦ hne (hd.eq_zero_iff.mp h0.symm)⟩⟩

/-- Directed triangle inequality for an irreversible metric. -/
theorem IsIrreversibleMetric.triangle {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) (x₁ x₂ x₃ : X) : d x₁ x₃ ≤ d x₁ x₂ + d x₂ x₃ :=
  hd.2.2 x₁ x₂ x₃

/-- Reversing the argument order preserves the irreversible metric axioms. -/
theorem IsIrreversibleMetric.reverse {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) : IsIrreversibleMetric (fun x₁ x₂ ↦ d x₂ x₁) :=
  ⟨fun x₁ x₂ ↦ hd.nonneg x₂ x₁,
    fun x₁ x₂ ↦ (hd.eq_zero_iff).trans eq_comm,
    fun x₁ x₂ x₃ ↦ by linarith [hd.triangle x₃ x₂ x₁]⟩

/-- A function `d : X → X → ℝ` is a reversible metric on `X` if it is an irreversible metric and
satisfies `d x₁ x₂ = d x₂ x₁` for all `x₁, x₂ : X`. -/
def IsReversibleMetric {X : Type*} (d : X → X → ℝ) : Prop :=
  IsIrreversibleMetric d ∧ ∀ x₁ x₂, d x₁ x₂ = d x₂ x₁

theorem isReversibleMetric_def {X : Type*} (d : X → X → ℝ) :
    IsReversibleMetric d = (IsIrreversibleMetric d ∧ ∀ x₁ x₂, d x₁ x₂ = d x₂ x₁) := by
  rfl

@[simp, grind =]
theorem isReversibleMetric_iff {X : Type*} {d : X → X → ℝ} :
    IsReversibleMetric d ↔ IsIrreversibleMetric d ∧ ∀ x₁ x₂, d x₁ x₂ = d x₂ x₁ :=
  Iff.rfl

/-- Every reversible metric is an irreversible metric. -/
theorem IsReversibleMetric.isIrreversibleMetric {X : Type*} {d : X → X → ℝ}
    (hd : IsReversibleMetric d) : IsIrreversibleMetric d :=
  hd.1

/-- Symmetry of a reversible metric. -/
theorem IsReversibleMetric.symm {X : Type*} {d : X → X → ℝ}
    (hd : IsReversibleMetric d) (x₁ x₂ : X) : d x₁ x₂ = d x₂ x₁ :=
  hd.2 x₁ x₂

/-- The standard distance on any `MetricSpace` is an irreversible metric. -/
theorem isIrreversibleMetric_dist (X : Type*) [MetricSpace X] :
    IsIrreversibleMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_triangle⟩

/-- The standard distance on any `MetricSpace` is a reversible metric. -/
theorem isReversibleMetric_dist (X : Type*) [MetricSpace X] :
    IsReversibleMetric (dist : X → X → ℝ) :=
  ⟨isIrreversibleMetric_dist X, dist_comm⟩

/-- A reversible metric induces a canonical `MetricSpace` structure with the same distance. -/
@[instance_reducible]
noncomputable def IsReversibleMetric.symmMetricSpace {X : Type*} {d : X → X → ℝ}
    (hd : IsReversibleMetric d) : MetricSpace X where
  dist := d
  dist_self := hd.isIrreversibleMetric.self
  dist_comm := hd.symm
  dist_triangle := hd.isIrreversibleMetric.triangle
  eq_of_dist_eq_zero := fun h ↦ hd.isIrreversibleMetric.eq_zero_iff.mp h

/-- The distance of `IsReversibleMetric.symmMetricSpace` agrees pointwise with `d`. -/
@[simp]
theorem IsReversibleMetric.dist_symmMetricSpace {X : Type*} {d : X → X → ℝ}
    (hd : IsReversibleMetric d) (x y : X) :
    @dist X hd.symmMetricSpace.toDist x y = d x y := by
  rfl

/-- Asymmetric piecewise-linear distance on `ℝ` with forward slope `b` and backward slope `a`. -/
noncomputable def asymmetricLineDist (a b x z : ℝ) : ℝ :=
  if x ≤ z then b * (z - x) else a * (x - z)

theorem asymmetricLineDist_def (a b : ℝ) :
    asymmetricLineDist a b = fun x z ↦ if x ≤ z then b * (z - x) else a * (x - z) := by
  rfl

@[simp, grind =]
theorem asymmetricLineDist_apply (a b x z : ℝ) :
    asymmetricLineDist a b x z = if x ≤ z then b * (z - x) else a * (x - z) := by
  rfl

theorem asymmetricLineDist_of_le {a b x z : ℝ} (h : x ≤ z) :
    asymmetricLineDist a b x z = b * (z - x) := by
  simp [h]

theorem asymmetricLineDist_of_lt {a b x z : ℝ} (h : z < x) :
    asymmetricLineDist a b x z = a * (x - z) := by
  simp [not_le.mpr h]

theorem asymmetricLineDist_self (a b x : ℝ) : asymmetricLineDist a b x x = 0 := by
  simp

/-- Representation of `asymmetricLineDist` via positive parts, exhibiting joint continuity. -/
theorem asymmetricLineDist_eq_max_add_max (a b x z : ℝ) :
    asymmetricLineDist a b x z = b * max (z - x) 0 + a * max (x - z) 0 := by
  by_cases h : x ≤ z
  · rw [asymmetricLineDist_of_le h, max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]
    ring
  · have hlt : z < x := lt_of_not_ge h
    rw [asymmetricLineDist_of_lt hlt, max_eq_right (sub_nonpos.mpr hlt.le),
      max_eq_left (sub_nonneg.mpr hlt.le)]
    ring

/-- For positive slopes `a, b > 0`, `asymmetricLineDist a b` is an irreversible metric on `ℝ`. -/
theorem isIrreversibleMetric_asymmetricLineDist {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsIrreversibleMetric (asymmetricLineDist a b) := by
  refine ⟨fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun x₁ x₂ x₃ ↦ ?_⟩
  · simp only [asymmetricLineDist_apply]
    split_ifs with h
    · exact mul_nonneg hb.le (sub_nonneg.mpr h)
    · exact mul_nonneg ha.le (sub_nonneg.mpr (lt_of_not_ge h).le)
  · simp only [asymmetricLineDist_apply]
    split_ifs with h
    · rw [mul_eq_zero, or_iff_right hb.ne', sub_eq_zero, eq_comm]
    · constructor
      · intro h0
        rcases mul_eq_zero.mp h0 with ha0 | hsub
        · exact absurd ha0 ha.ne'
        · exact sub_eq_zero.mp hsub
      · rintro rfl
        exact absurd (le_refl x₁) h
  · simp only [asymmetricLineDist_apply]
    split_ifs <;> nlinarith

/-- Whenever `a ≠ b`, `asymmetricLineDist a b` is genuinely irreversible. -/
theorem not_isReversibleMetric_asymmetricLineDist {a b : ℝ} (hab : a ≠ b) :
    ¬ IsReversibleMetric (asymmetricLineDist a b) := by
  intro hrev
  have h01 := hrev.symm 0 1
  simp only [asymmetricLineDist_apply, zero_le_one, ↓reduceIte, sub_zero, mul_one,
    (by norm_num : ¬(1 : ℝ) ≤ 0)] at h01
  exact hab h01.symm

/-- Joint continuity of `asymmetricLineDist a b` on `ℝ × ℝ`. -/
theorem continuous_uncurry_asymmetricLineDist (a b : ℝ) :
    Continuous (Function.uncurry (asymmetricLineDist a b)) := by
  have heq : Function.uncurry (asymmetricLineDist a b) =
      fun p : ℝ × ℝ ↦ b * max (p.2 - p.1) 0 + a * max (p.1 - p.2) 0 := by
    ext ⟨x, z⟩
    exact asymmetricLineDist_eq_max_add_max a b x z
  rw [heq]
  fun_prop

/-! ### Forward and backward balls -/

/-- Forward open ball `B_x^+(r) = {z : X | d x z < r}` of radius `r` centered at `x`. -/
def forwardBall {X : Type*} (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {z : X | d x z < r}

/-- Backward open ball `B_x^-(r) = {z : X | d z x < r}` of radius `r` centered at `x`. -/
def backwardBall {X : Type*} (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {z : X | d z x < r}

theorem forwardBall_def {X : Type*} (d : X → X → ℝ) (x : X) (r : ℝ) :
    forwardBall d x r = {z : X | d x z < r} := by
  rfl

theorem backwardBall_def {X : Type*} (d : X → X → ℝ) (x : X) (r : ℝ) :
    backwardBall d x r = {z : X | d z x < r} := by
  rfl

@[simp, grind =]
theorem mem_forwardBall_iff {X : Type*} {d : X → X → ℝ} {x z : X} {r : ℝ} :
    z ∈ forwardBall d x r ↔ d x z < r := by
  simp [forwardBall_def]

@[simp, grind =]
theorem mem_backwardBall_iff {X : Type*} {d : X → X → ℝ} {x z : X} {r : ℝ} :
    z ∈ backwardBall d x r ↔ d z x < r := by
  simp [backwardBall_def]

theorem backwardBall_eq_forwardBall_reverse {X : Type*} (d : X → X → ℝ) (x : X) (r : ℝ) :
    backwardBall d x r = forwardBall (fun x₁ x₂ ↦ d x₂ x₁) x r := by
  rfl

theorem self_mem_forwardBall {X : Type*} {d : X → X → ℝ} (hd : IsIrreversibleMetric d)
    (x : X) {r : ℝ} (hr : 0 < r) : x ∈ forwardBall d x r := by
  simp [hd.self x, hr]

theorem self_mem_backwardBall {X : Type*} {d : X → X → ℝ} (hd : IsIrreversibleMetric d)
    (x : X) {r : ℝ} (hr : 0 < r) : x ∈ backwardBall d x r := by
  simp [hd.self x, hr]

theorem forwardBall_mono {X : Type*} (d : X → X → ℝ) (x : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    forwardBall d x r₁ ⊆ forwardBall d x r₂ :=
  fun _ hz ↦ lt_of_lt_of_le (mem_forwardBall_iff.mp hz) hr

theorem backwardBall_mono {X : Type*} (d : X → X → ℝ) (x : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    backwardBall d x r₁ ⊆ backwardBall d x r₂ :=
  fun _ hz ↦ lt_of_lt_of_le (mem_backwardBall_iff.mp hz) hr

/-- Forward balls are open whenever `d` is jointly continuous. -/
theorem isOpen_forwardBall {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hcont : Continuous (Function.uncurry d)) (x : X) (r : ℝ) :
    IsOpen (forwardBall d x r) := by
  have hx : Continuous (fun z ↦ d x z) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  exact isOpen_Iio.preimage hx

/-- Backward balls are open whenever `d` is jointly continuous. -/
theorem isOpen_backwardBall {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hcont : Continuous (Function.uncurry d)) (x : X) (r : ℝ) :
    IsOpen (backwardBall d x r) := by
  have hx : Continuous (fun z ↦ d z x) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  exact isOpen_Iio.preimage hx

/-! ### Irreversible metric measure spaces and open thickenings -/

/-- An irreversible metric measure space `(X, d, μ)` consists of an irreversible metric `d` that
is jointly continuous with respect to the topology of `X`, together with a Borel probability
measure `μ` (`OpensMeasurableSpace X` and `IsProbabilityMeasure μ`). -/
structure IsIrreversibleMetricMeasureSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) : Prop where
  /-- `d` satisfies nonnegativity, diagonal separation, and the directed triangle inequality. -/
  isIrreversibleMetric : IsIrreversibleMetric d
  /-- `d` is jointly continuous on `X × X`. -/
  continuous_dist : Continuous (Function.uncurry d)
  /-- Every open subset of `X` is measurable. -/
  opensMeasurable : OpensMeasurableSpace X
  /-- `μ` is a probability measure on `X`. -/
  isProbability : MeasureTheory.IsProbabilityMeasure μ

/-- Reversing the distance preserves `IsIrreversibleMetricMeasureSpace`. -/
theorem IsIrreversibleMetricMeasureSpace.reverse {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) :
    IsIrreversibleMetricMeasureSpace (fun x z ↦ d z x) μ where
  isIrreversibleMetric := hX.isIrreversibleMetric.reverse
  continuous_dist := hX.continuous_dist.comp continuous_swap
  opensMeasurable := hX.opensMeasurable
  isProbability := hX.isProbability

/-- Every standard Borel `MetricSpace` equipped with a probability measure is an irreversible
metric measure space. -/
theorem isIrreversibleMetricMeasureSpace_dist {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : MeasureTheory.Measure X) [IsProbabilityMeasure μ] :
    IsIrreversibleMetricMeasureSpace dist μ where
  isIrreversibleMetric := isIrreversibleMetric_dist X
  continuous_dist := continuous_dist
  opensMeasurable := inferInstance
  isProbability := inferInstance

/-- `(ℝ, asymmetricLineDist a b, gaussianReal m v)` is a genuinely irreversible metric measure
space for any `0 < a` and `0 < b`. -/
theorem isIrreversibleMetricMeasureSpace_asymmetricLineDist_gaussianReal {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (m : ℝ) (v : ℝ≥0) :
    IsIrreversibleMetricMeasureSpace (asymmetricLineDist a b)
      (ProbabilityTheory.gaussianReal m v) where
  isIrreversibleMetric := isIrreversibleMetric_asymmetricLineDist ha hb
  continuous_dist := continuous_uncurry_asymmetricLineDist a b
  opensMeasurable := inferInstance
  isProbability := inferInstance

/-- Concrete genuinely irreversible metric measure space `(ℝ, asymmetricLineDist 1 2, N(0, 1))`. -/
theorem isIrreversibleMetricMeasureSpace_asymmetricGaussian :
    IsIrreversibleMetricMeasureSpace (asymmetricLineDist 1 2)
      (ProbabilityTheory.gaussianReal 0 1) :=
  isIrreversibleMetricMeasureSpace_asymmetricLineDist_gaussianReal zero_lt_one zero_lt_two 0 1

/-- Forward open `r`-neighborhood `B^+(A, r)` of a subset `A ⊆ X`, defined via the `ℝ≥0∞`-valued
infimum so `A = ∅` evaluates cleanly to `∅` without real-infimum junk values. -/
noncomputable def forwardThickening {X : Type*} (d : X → X → ℝ) (A : Set X) (r : ℝ) : Set X :=
  {x : X | (⨅ z ∈ A, ENNReal.ofReal (d z x)) < ENNReal.ofReal r}

/-- Backward open `r`-neighborhood `B^-(A, r)` of a subset `A ⊆ X`. -/
noncomputable def backwardThickening {X : Type*} (d : X → X → ℝ) (A : Set X) (r : ℝ) : Set X :=
  {x : X | (⨅ z ∈ A, ENNReal.ofReal (d x z)) < ENNReal.ofReal r}

theorem forwardThickening_def {X : Type*} (d : X → X → ℝ) (A : Set X) (r : ℝ) :
    forwardThickening d A r = {x : X | (⨅ z ∈ A, ENNReal.ofReal (d z x)) < ENNReal.ofReal r} := by
  rfl

theorem backwardThickening_def {X : Type*} (d : X → X → ℝ) (A : Set X) (r : ℝ) :
    backwardThickening d A r = {x : X | (⨅ z ∈ A, ENNReal.ofReal (d x z)) < ENNReal.ofReal r} := by
  rfl

theorem backwardThickening_eq_forwardThickening_reverse {X : Type*} (d : X → X → ℝ)
    (A : Set X) (r : ℝ) :
    backwardThickening d A r = forwardThickening (fun x z ↦ d z x) A r := by
  rfl

@[simp]
theorem forwardThickening_empty {X : Type*} (d : X → X → ℝ) (r : ℝ) :
    forwardThickening d ∅ r = ∅ := by
  ext x
  simp [forwardThickening_def]

@[simp]
theorem backwardThickening_empty {X : Type*} (d : X → X → ℝ) (r : ℝ) :
    backwardThickening d ∅ r = ∅ := by
  ext x
  simp [backwardThickening_def]

theorem forwardThickening_of_nonpos {X : Type*} (d : X → X → ℝ) (A : Set X)
    {r : ℝ} (hr : r ≤ 0) : forwardThickening d A r = ∅ := by
  ext x
  simp [forwardThickening_def, ENNReal.ofReal_of_nonpos hr]

theorem backwardThickening_of_nonpos {X : Type*} (d : X → X → ℝ) (A : Set X)
    {r : ℝ} (hr : r ≤ 0) : backwardThickening d A r = ∅ := by
  ext x
  simp [backwardThickening_def, ENNReal.ofReal_of_nonpos hr]

/-- For `0 < r`, membership in `forwardThickening d A r` is equivalent to `∃ z ∈ A, d z x < r`. -/
theorem mem_forwardThickening_iff_of_pos {X : Type*} {d : X → X → ℝ} {A : Set X}
    {r : ℝ} (hr : 0 < r) {x : X} :
    x ∈ forwardThickening d A r ↔ ∃ z ∈ A, d z x < r := by
  simp [forwardThickening_def, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff hr]

/-- For `0 < r`, membership in `backwardThickening d A r` is equivalent to `∃ z ∈ A, d x z < r`. -/
theorem mem_backwardThickening_iff_of_pos {X : Type*} {d : X → X → ℝ} {A : Set X}
    {r : ℝ} (hr : 0 < r) {x : X} :
    x ∈ backwardThickening d A r ↔ ∃ z ∈ A, d x z < r :=
  mem_forwardThickening_iff_of_pos hr

/-- When `d` is nonnegative, `x ∈ forwardThickening d A r ↔ ∃ z ∈ A, d z x < r` for all `r : ℝ`. -/
theorem mem_forwardThickening_iff {X : Type*} {d : X → X → ℝ} (hd : ∀ z x, 0 ≤ d z x)
    {A : Set X} {r : ℝ} {x : X} :
    x ∈ forwardThickening d A r ↔ ∃ z ∈ A, d z x < r := by
  by_cases hr : 0 < r
  · exact mem_forwardThickening_iff_of_pos hr
  · have hr' : r ≤ 0 := le_of_not_gt hr
    rw [forwardThickening_of_nonpos d A hr']
    refine ⟨False.elim, ?_⟩
    rintro ⟨z, _, hzx⟩
    linarith [hd z x]

/-- When `d` is nonnegative, `x ∈ backwardThickening d A r ↔ ∃ z ∈ A, d x z < r` for all `r : ℝ`. -/
theorem mem_backwardThickening_iff {X : Type*} {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    {A : Set X} {r : ℝ} {x : X} :
    x ∈ backwardThickening d A r ↔ ∃ z ∈ A, d x z < r :=
  mem_forwardThickening_iff (fun z x ↦ hd x z)

/-- For nonempty `A` and nonnegative `d`, `forwardThickening d A r` agrees with the real-infimum
sublevel set `{x | sInf ((fun z ↦ d z x) '' A) < r}`. -/
theorem mem_forwardThickening_iff_csInf_lt {X : Type*} {d : X → X → ℝ}
    (hd : ∀ z x, 0 ≤ d z x) {A : Set X} (hA : A.Nonempty) {r : ℝ} {x : X} :
    x ∈ forwardThickening d A r ↔ sInf ((fun z ↦ d z x) '' A) < r := by
  rw [mem_forwardThickening_iff hd]
  have hbdd : BddBelow ((fun z ↦ d z x) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact hd z x
  rw [csInf_lt_iff hbdd (hA.image _)]
  simp

/-- For nonempty `A` and nonnegative `d`, `backwardThickening d A r` agrees with the real-infimum
sublevel set `{x | sInf ((fun z ↦ d x z) '' A) < r}`. -/
theorem mem_backwardThickening_iff_csInf_lt {X : Type*} {d : X → X → ℝ}
    (hd : ∀ x z, 0 ≤ d x z) {A : Set X} (hA : A.Nonempty) {r : ℝ} {x : X} :
    x ∈ backwardThickening d A r ↔ sInf ((fun z ↦ d x z) '' A) < r :=
  mem_forwardThickening_iff_csInf_lt (fun z x ↦ hd x z) hA

/-- `forwardThickening d A r` is the union of forward balls of radius `r` centered in `A`. -/
theorem forwardThickening_eq_biUnion {X : Type*} {d : X → X → ℝ} (hd : ∀ z x, 0 ≤ d z x)
    (A : Set X) (r : ℝ) :
    forwardThickening d A r = ⋃ z ∈ A, forwardBall d z r := by
  ext x
  simp [mem_forwardThickening_iff hd]

/-- `backwardThickening d A r` is the union of backward balls of radius `r` centered in `A`. -/
theorem backwardThickening_eq_biUnion {X : Type*} {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    (A : Set X) (r : ℝ) :
    backwardThickening d A r = ⋃ z ∈ A, backwardBall d z r := by
  ext x
  simp [mem_backwardThickening_iff hd]

/-- Forward open thickenings are open whenever `d` is nonnegative and jointly continuous. -/
theorem isOpen_forwardThickening {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : ∀ z x, 0 ≤ d z x) (hcont : Continuous (Function.uncurry d))
    (A : Set X) (r : ℝ) : IsOpen (forwardThickening d A r) := by
  rw [forwardThickening_eq_biUnion hd A r]
  exact isOpen_biUnion fun z _ ↦ isOpen_forwardBall hcont z r

/-- Backward open thickenings are open whenever `d` is nonnegative and jointly continuous. -/
theorem isOpen_backwardThickening {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : ∀ x z, 0 ≤ d x z) (hcont : Continuous (Function.uncurry d))
    (A : Set X) (r : ℝ) : IsOpen (backwardThickening d A r) := by
  rw [backwardThickening_eq_biUnion hd A r]
  exact isOpen_biUnion fun z _ ↦ isOpen_backwardBall hcont z r

/-- Forward open thickenings are Borel measurable under `OpensMeasurableSpace X`. -/
theorem measurableSet_forwardThickening {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {d : X → X → ℝ} (hd : ∀ z x, 0 ≤ d z x)
    (hcont : Continuous (Function.uncurry d)) (A : Set X) (r : ℝ) :
    MeasurableSet (forwardThickening d A r) :=
  (isOpen_forwardThickening hd hcont A r).measurableSet

/-- Backward open thickenings are Borel measurable under `OpensMeasurableSpace X`. -/
theorem measurableSet_backwardThickening {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    (hcont : Continuous (Function.uncurry d)) (A : Set X) (r : ℝ) :
    MeasurableSet (backwardThickening d A r) :=
  (isOpen_backwardThickening hd hcont A r).measurableSet

/-- Every set `A` is contained in its forward `r`-thickening for `0 < r`. -/
theorem subset_forwardThickening {X : Type*} {d : X → X → ℝ} (hd : IsIrreversibleMetric d)
    (A : Set X) {r : ℝ} (hr : 0 < r) : A ⊆ forwardThickening d A r :=
  fun x hx ↦ (mem_forwardThickening_iff hd.nonneg).mpr ⟨x, hx, by simpa [hd.self x] using hr⟩

/-- Every set `A` is contained in its backward `r`-thickening for `0 < r`. -/
theorem subset_backwardThickening {X : Type*} {d : X → X → ℝ} (hd : IsIrreversibleMetric d)
    (A : Set X) {r : ℝ} (hr : 0 < r) : A ⊆ backwardThickening d A r :=
  subset_forwardThickening hd.reverse A hr

/-- Monotonicity of `forwardThickening` in the set argument. -/
theorem forwardThickening_mono_set {X : Type*} {d : X → X → ℝ} {A B : Set X}
    (hAB : A ⊆ B) (r : ℝ) : forwardThickening d A r ⊆ forwardThickening d B r := by
  intro x hx
  simp only [forwardThickening_def, mem_ofPred_eq] at hx ⊢
  exact lt_of_le_of_lt (biInf_mono hAB) hx

/-- Monotonicity of `backwardThickening` in the set argument. -/
theorem backwardThickening_mono_set {X : Type*} {d : X → X → ℝ} {A B : Set X}
    (hAB : A ⊆ B) (r : ℝ) : backwardThickening d A r ⊆ backwardThickening d B r :=
  forwardThickening_mono_set hAB r

/-- Monotonicity of `forwardThickening` in the radius. -/
theorem forwardThickening_mono_radius {X : Type*} {d : X → X → ℝ} (A : Set X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : forwardThickening d A r₁ ⊆ forwardThickening d A r₂ := by
  intro x hx
  simp only [forwardThickening_def, mem_ofPred_eq] at hx ⊢
  exact lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hr)

/-- Monotonicity of `backwardThickening` in the radius. -/
theorem backwardThickening_mono_radius {X : Type*} {d : X → X → ℝ} (A : Set X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : backwardThickening d A r₁ ⊆ backwardThickening d A r₂ :=
  forwardThickening_mono_radius A hr

private lemma forwardThickening_eq_iUnion_sub_inv {X : Type*} {d : X → X → ℝ}
    (hd : ∀ z x, 0 ≤ d z x) (A : Set X) (r₀ : ℝ) :
    forwardThickening d A r₀ = ⋃ n : ℕ, forwardThickening d A (r₀ - 1 / ((n : ℝ) + 1)) := by
  apply Subset.antisymm
  · intro x hx
    rcases (mem_forwardThickening_iff hd).mp hx with ⟨z, hzA, hzx⟩
    rcases exists_nat_one_div_lt (sub_pos.mpr hzx) with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, (mem_forwardThickening_iff hd).mpr ⟨z, hzA, ?_⟩⟩
    linarith
  · refine iUnion_subset fun n ↦ forwardThickening_mono_radius A ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Left-continuity of `r ↦ μ (forwardThickening d A r)` at every `r₀ : ℝ`. -/
theorem continuousWithinAt_Iio_measure_forwardThickening {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd : ∀ z x, 0 ≤ d z x) (μ : MeasureTheory.Measure X)
    (A : Set X) (r₀ : ℝ) :
    ContinuousWithinAt (fun r ↦ μ (forwardThickening d A r)) (Iio r₀) r₀ := by
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro b hb
    have hseq_mono : Monotone (fun n : ℕ ↦ forwardThickening d A (r₀ - 1 / ((n : ℝ) + 1))) := by
      intro m n hmn
      apply forwardThickening_mono_radius A
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le hm (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hseq_mono
    rw [← forwardThickening_eq_iUnion_sub_inv hd A r₀] at htend
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend).1 b hb) with ⟨N, hN⟩
    have hbN : b < μ (forwardThickening d A (r₀ - 1 / ((N : ℝ) + 1))) := hN N le_rfl
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hnhds : Ioi (r₀ - 1 / ((N : ℝ) + 1)) ∈ 𝓝[<] r₀ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
    refine Filter.mem_of_superset hnhds fun r hr ↦ ?_
    exact lt_of_lt_of_le hbN
      (measure_mono (forwardThickening_mono_radius A (mem_Ioi.mp hr).le))
  · intro b hb
    refine Filter.mem_of_superset self_mem_nhdsWithin fun r hr ↦ ?_
    exact lt_of_le_of_lt (measure_mono (forwardThickening_mono_radius A (mem_Iio.mp hr).le)) hb

/-- Left-continuity of `r ↦ μ (backwardThickening d A r)` at every `r₀ : ℝ`. -/
theorem continuousWithinAt_Iio_measure_backwardThickening {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z) (μ : MeasureTheory.Measure X)
    (A : Set X) (r₀ : ℝ) :
    ContinuousWithinAt (fun r ↦ μ (backwardThickening d A r)) (Iio r₀) r₀ :=
  continuousWithinAt_Iio_measure_forwardThickening (fun z x ↦ hd x z) μ A r₀

/-- Left-continuity of `r ↦ μ.real (forwardThickening d A r)` on finite measure spaces. -/
theorem continuousWithinAt_Iio_measureReal_forwardThickening {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd : ∀ z x, 0 ≤ d z x) (μ : MeasureTheory.Measure X) [IsFiniteMeasure μ]
    (A : Set X) (r₀ : ℝ) :
    ContinuousWithinAt (fun r ↦ μ.real (forwardThickening d A r)) (Iio r₀) r₀ :=
  ContinuousAt.comp_continuousWithinAt (g := ENNReal.toReal)
    (f := fun r ↦ μ (forwardThickening d A r))
    (ENNReal.continuousAt_toReal (measure_ne_top μ _))
    (continuousWithinAt_Iio_measure_forwardThickening hd μ A r₀)

/-- Left-continuity of `r ↦ μ.real (backwardThickening d A r)` on finite measure spaces. -/
theorem continuousWithinAt_Iio_measureReal_backwardThickening {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z) (μ : MeasureTheory.Measure X) [IsFiniteMeasure μ]
    (A : Set X) (r₀ : ℝ) :
    ContinuousWithinAt (fun r ↦ μ.real (backwardThickening d A r)) (Iio r₀) r₀ :=
  continuousWithinAt_Iio_measureReal_forwardThickening (fun z x ↦ hd x z) μ A r₀

/-! ### Concentration function and concentration regimes -/

/-- Asymmetric concentration function
`\alpha_{(X, d, \mu)}(r) = \sup \{1 - \min(\mu(B^+(A, r)), \mu(B^-(A, r))) \mid \mu(A) \ge 1/2\}`
ranging over measurable sets `A ⊆ X` with `(1 / 2 : ℝ) ≤ μ.real A`. -/
noncomputable def concentrationFunction {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (r : ℝ) : ℝ :=
  sSup {1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) |
    (A : Set X) (_ : MeasurableSet A) (_ : (1 / 2 : ℝ) ≤ μ.real A)}

theorem concentrationFunction_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (r : ℝ) :
    concentrationFunction d μ r =
      sSup {1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) |
        (A : Set X) (_ : MeasurableSet A) (_ : (1 / 2 : ℝ) ≤ μ.real A)} := by
  rfl

private lemma bddAbove_concentrationSet {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (r : ℝ) :
    BddAbove {1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) |
      (A : Set X) (_ : MeasurableSet A) (_ : (1 / 2 : ℝ) ≤ μ.real A)} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, _, _, rfl⟩
  have hmin : 0 ≤ min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) :=
    le_min measureReal_nonneg measureReal_nonneg
  linarith

private lemma nonempty_concentrationSet {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    {1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) |
      (A : Set X) (_ : MeasurableSet A) (_ : (1 / 2 : ℝ) ≤ μ.real A)}.Nonempty := by
  refine ⟨_, univ, MeasurableSet.univ, ?_, rfl⟩
  rw [probReal_univ]
  norm_num

/-- Reversing the metric leaves `concentrationFunction` invariant. -/
@[simp]
theorem concentrationFunction_reverse {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (r : ℝ) :
    concentrationFunction (fun x z ↦ d z x) μ r = concentrationFunction d μ r := by
  simp only [concentrationFunction_def, backwardThickening_eq_forwardThickening_reverse]
  congr 1
  ext t
  constructor <;> rintro ⟨A, hA, hμA, rfl⟩ <;> exact ⟨A, hA, hμA, by rw [min_comm]⟩

/-- Every measurable set `A` with `1 / 2 ≤ μ.real A` bounds `concentrationFunction` from below. -/
theorem le_concentrationFunction {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) {A : Set X}
    (hA : MeasurableSet A) (hμA : (1 / 2 : ℝ) ≤ μ.real A) (r : ℝ) :
    1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) ≤
      concentrationFunction d μ r :=
  le_csSup (bddAbove_concentrationSet d μ r) ⟨A, hA, hμA, rfl⟩

/-- Upper-bound characterization of `concentrationFunction` on a probability space. -/
theorem concentrationFunction_le_iff {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) [IsProbabilityMeasure μ] {r b : ℝ} :
    concentrationFunction d μ r ≤ b ↔
      ∀ A : Set X, MeasurableSet A → (1 / 2 : ℝ) ≤ μ.real A →
        1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) ≤ b := by
  rw [concentrationFunction_def,
    csSup_le_iff (bddAbove_concentrationSet d μ r) (nonempty_concentrationSet d μ r)]
  constructor
  · intro h A hA hμA
    exact h _ ⟨A, hA, hμA, rfl⟩
  · rintro h _ ⟨A, hA, hμA, rfl⟩
    exact h A hA hμA

/-- Upper-bound characterization of `concentrationFunction` for `0 ≤ b` on arbitrary measures. -/
theorem concentrationFunction_le_iff_of_nonneg {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) {r b : ℝ} (hb : 0 ≤ b) :
    concentrationFunction d μ r ≤ b ↔
      ∀ A : Set X, MeasurableSet A → (1 / 2 : ℝ) ≤ μ.real A →
        1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) ≤ b := by
  let S : Set ℝ :=
    {1 - min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) |
      (A : Set X) (_ : MeasurableSet A) (_ : (1 / 2 : ℝ) ≤ μ.real A)}
  change sSup S ≤ b ↔ _
  by_cases hne : S.Nonempty
  · rw [csSup_le_iff (bddAbove_concentrationSet d μ r) hne]
    constructor
    · intro h A hA hμA
      exact h _ ⟨A, hA, hμA, rfl⟩
    · rintro h _ ⟨A, hA, hμA, rfl⟩
      exact h A hA hμA
  · have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Real.sSup_empty]
    refine ⟨fun _ A hA hμA ↦ ?_, fun _ ↦ hb⟩
    exact absurd ⟨_, A, hA, hμA, rfl⟩ hne

/-- The concentration function is nonnegative on any probability space. -/
theorem concentrationFunction_nonneg {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    0 ≤ concentrationFunction d μ r := by
  have hhalf : (1 / 2 : ℝ) ≤ μ.real univ := by rw [probReal_univ]; norm_num
  have hle : 1 - min (μ.real (forwardThickening d univ r))
      (μ.real (backwardThickening d univ r)) ≤ concentrationFunction d μ r :=
    le_concentrationFunction d μ MeasurableSet.univ hhalf r
  have h1 : min (μ.real (forwardThickening d univ r))
      (μ.real (backwardThickening d univ r)) ≤ 1 :=
    min_le_of_left_le measureReal_le_one
  linarith

/-- For `0 < r`, the concentration function of an irreversible metric probability space is at
most `1 / 2`. -/
theorem concentrationFunction_le_half {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd : IsIrreversibleMetric d) (μ : MeasureTheory.Measure X)
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    concentrationFunction d μ r ≤ 1 / 2 := by
  rw [concentrationFunction_le_iff]
  intro A _ hμA
  have hf : (1 / 2 : ℝ) ≤ μ.real (forwardThickening d A r) :=
    hμA.trans (measureReal_mono (subset_forwardThickening hd A hr))
  have hb : (1 / 2 : ℝ) ≤ μ.real (backwardThickening d A r) :=
    hμA.trans (measureReal_mono (subset_backwardThickening hd A hr))
  have hmin : (1 / 2 : ℝ) ≤
      min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) :=
    le_min hf hb
  linarith

/-- The concentration function is antitone on `ℝ` for any probability measure. -/
theorem antitone_concentrationFunction {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) [IsProbabilityMeasure μ] :
    Antitone (concentrationFunction d μ) := by
  intro r₁ r₂ hr
  rw [concentrationFunction_le_iff]
  intro A hA hμA
  have hf : μ.real (forwardThickening d A r₁) ≤ μ.real (forwardThickening d A r₂) :=
    measureReal_mono (forwardThickening_mono_radius A hr)
  have hb : μ.real (backwardThickening d A r₁) ≤ μ.real (backwardThickening d A r₂) :=
    measureReal_mono (backwardThickening_mono_radius A hr)
  have hmin : min (μ.real (forwardThickening d A r₁)) (μ.real (backwardThickening d A r₁)) ≤
      min (μ.real (forwardThickening d A r₂)) (μ.real (backwardThickening d A r₂)) :=
    min_le_min hf hb
  linarith [le_concentrationFunction d μ hA hμA r₁]

/-- The concentration function is antitone on `(0, ∞)`. -/
theorem antitoneOn_concentrationFunction {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) [IsProbabilityMeasure μ] :
    AntitoneOn (concentrationFunction d μ) (Ioi 0) :=
  (antitone_concentrationFunction d μ).antitoneOn (Ioi 0)

/-- If every pairwise distance is strictly less than `r`, the concentration function vanishes at
`r`. -/
theorem concentrationFunction_eq_zero_of_diam_lt {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z) (μ : MeasureTheory.Measure X)
    [IsProbabilityMeasure μ] {r : ℝ} (hdiam : ∀ x z, d x z < r) :
    concentrationFunction d μ r = 0 := by
  apply le_antisymm _ (concentrationFunction_nonneg d μ r)
  rw [concentrationFunction_le_iff]
  intro A _ hμA
  have hAne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hμA
    linarith
  rcases hAne with ⟨z₀, hz₀⟩
  have hf : forwardThickening d A r = univ :=
    eq_univ_of_forall fun x ↦ (mem_forwardThickening_iff hd).mpr ⟨z₀, hz₀, hdiam z₀ x⟩
  have hb : backwardThickening d A r = univ :=
    eq_univ_of_forall fun x ↦ (mem_backwardThickening_iff hd).mpr ⟨z₀, hz₀, hdiam x z₀⟩
  simp [hf, hb, probReal_univ]

/-- On any irreversible metric measure space, `\alpha_{(X, d, \mu)}(r) \to 0` as `r \to +\infty`. -/
theorem tendsto_concentrationFunction_atTop {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) :
    Tendsto (concentrationFunction d μ) atTop (𝓝 0) := by
  have hopens := hX.opensMeasurable
  have hprob := hX.isProbability
  have hne : Nonempty X := nonempty_of_isProbabilityMeasure μ
  rcases hne with ⟨x₀⟩
  let K : ℕ → Set X := fun n ↦ forwardBall d x₀ ((n : ℝ) + 1) ∩ backwardBall d x₀ ((n : ℝ) + 1)
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n ↦
    ((isOpen_forwardBall hX.continuous_dist x₀ _).inter
      (isOpen_backwardBall hX.continuous_dist x₀ _)).measurableSet
  have hK_mono : Monotone K := by
    intro m n hmn
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact inter_subset_inter (forwardBall_mono d x₀ hle) (backwardBall_mono d x₀ hle)
  have hK_iUnion : (⋃ n : ℕ, K n) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true, K, mem_inter_iff, mem_forwardBall_iff,
      mem_backwardBall_iff]
    rcases exists_nat_gt (max (d x₀ y) (d y x₀)) with ⟨n, hn⟩
    exact ⟨n, lt_of_le_of_lt (le_max_left _ _) (by linarith),
      lt_of_le_of_lt (le_max_right _ _) (by linarith)⟩
  have htend_meas : Tendsto (fun n ↦ μ (K n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hK_mono
    rwa [hK_iUnion, measure_univ] at h
  have htend_real : Tendsto (fun n ↦ μ.real (K n)) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact Filter.Tendsto.comp (g := ENNReal.toReal)
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto htend_meas
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have h1η : 1 - η < 1 := by linarith
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend_real).1 (1 - η) h1η) with ⟨N, hN⟩
  have hKN : 1 - η < μ.real (K N) := hN N le_rfl
  refine ⟨2 * ((N : ℝ) + 1), fun r hr ↦ ?_⟩
  have hnonneg : 0 ≤ concentrationFunction d μ r := concentrationFunction_nonneg d μ r
  have hle : concentrationFunction d μ r ≤ η := by
    rw [concentrationFunction_le_iff]
    intro A _ hμA
    have hinter : (A ∩ K N).Nonempty := by
      by_contra hempty
      have hdisj : Disjoint A (K N) := disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hempty)
      have hunion : μ.real (A ∪ K N) = μ.real A + μ.real (K N) :=
        measureReal_union hdisj (hK_meas N)
      have hle1 : μ.real (A ∪ K N) ≤ 1 := measureReal_le_one
      have hη_le : η ≤ 1 / 4 := min_le_right _ _
      linarith
    rcases hinter with ⟨z, hzA, hzK⟩
    have hf_sub : K N ⊆ forwardThickening d A r := by
      intro y hyK
      refine (mem_forwardThickening_iff hX.isIrreversibleMetric.nonneg).mpr ⟨z, hzA, ?_⟩
      have htri := hX.isIrreversibleMetric.triangle z x₀ y
      have h1 : d z x₀ < (N : ℝ) + 1 := mem_backwardBall_iff.mp hzK.2
      have h2 : d x₀ y < (N : ℝ) + 1 := mem_forwardBall_iff.mp hyK.1
      linarith
    have hb_sub : K N ⊆ backwardThickening d A r := by
      intro y hyK
      refine (mem_backwardThickening_iff hX.isIrreversibleMetric.nonneg).mpr ⟨z, hzA, ?_⟩
      have htri := hX.isIrreversibleMetric.triangle y x₀ z
      have h1 : d y x₀ < (N : ℝ) + 1 := mem_backwardBall_iff.mp hyK.2
      have h2 : d x₀ z < (N : ℝ) + 1 := mem_forwardBall_iff.mp hzK.1
      linarith
    have hmin : 1 - η ≤
        min (μ.real (forwardThickening d A r)) (μ.real (backwardThickening d A r)) :=
      le_min (hKN.le.trans (measureReal_mono hf_sub)) (hKN.le.trans (measureReal_mono hb_sub))
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  linarith

/-- For every `0 < ε` on an irreversible metric measure space, there exists `0 < r` with
`concentrationFunction d μ r ≤ ε`. -/
theorem exists_pos_concentrationFunction_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X}
    (hX : IsIrreversibleMetricMeasureSpace d μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ concentrationFunction d μ r ≤ ε := by
  have htend := tendsto_concentrationFunction_atTop hX
  rcases (Metric.tendsto_atTop.mp htend ε hε) with ⟨R, hR⟩
  let r := max R 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hdist := hR r (le_max_left R 1)
  have hprob := hX.isProbability
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (concentrationFunction_nonneg d μ r)] at hdist
  exact ⟨r, hr_pos, hdist.le⟩

/-- Normal concentration with explicit positive constants `C` and `c`:
`\alpha_{(X, d, \mu)}(r) \le C e^{-c r^2}` for all `r > 0`. -/
def HasNormalConcentrationWith {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (C c : ℝ) : Prop :=
  0 < C ∧ 0 < c ∧ ∀ r : ℝ, 0 < r → concentrationFunction d μ r ≤ C * Real.exp (-c * r ^ 2)

theorem hasNormalConcentrationWith_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (C c : ℝ) :
    HasNormalConcentrationWith d μ C c =
      (0 < C ∧ 0 < c ∧
        ∀ r : ℝ, 0 < r → concentrationFunction d μ r ≤ C * Real.exp (-c * r ^ 2)) := by
  rfl

@[simp, grind =]
theorem hasNormalConcentrationWith_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ} :
    HasNormalConcentrationWith d μ C c ↔
      0 < C ∧ 0 < c ∧
        ∀ r : ℝ, 0 < r → concentrationFunction d μ r ≤ C * Real.exp (-c * r ^ 2) :=
  Iff.rfl

theorem HasNormalConcentrationWith.C_pos {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasNormalConcentrationWith d μ C c) : 0 < C :=
  h.1

theorem HasNormalConcentrationWith.c_pos {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasNormalConcentrationWith d μ C c) : 0 < c :=
  h.2.1

theorem HasNormalConcentrationWith.bound {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasNormalConcentrationWith d μ C c) {r : ℝ} (hr : 0 < r) :
    concentrationFunction d μ r ≤ C * Real.exp (-c * r ^ 2) :=
  h.2.2 r hr

/-- Normal concentration on `(X, d, μ)`: existence of `C, c > 0` satisfying
`HasNormalConcentrationWith d μ C c`. -/
def HasNormalConcentration {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) : Prop :=
  ∃ C c : ℝ, HasNormalConcentrationWith d μ C c

theorem hasNormalConcentration_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) :
    HasNormalConcentration d μ = (∃ C c : ℝ, HasNormalConcentrationWith d μ C c) := by
  rfl

@[simp, grind =]
theorem hasNormalConcentration_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} :
    HasNormalConcentration d μ ↔ ∃ C c : ℝ, HasNormalConcentrationWith d μ C c :=
  Iff.rfl

theorem HasNormalConcentrationWith.hasNormalConcentration {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasNormalConcentrationWith d μ C c) : HasNormalConcentration d μ :=
  ⟨C, c, h⟩

/-- Exponential concentration with explicit positive constants `C` and `c`:
`\alpha_{(X, d, \mu)}(r) \le C e^{-c r}` for all `r > 0`. -/
def HasExponentialConcentrationWith {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (C c : ℝ) : Prop :=
  0 < C ∧ 0 < c ∧ ∀ r : ℝ, 0 < r → concentrationFunction d μ r ≤ C * Real.exp (-c * r)

theorem hasExponentialConcentrationWith_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) (C c : ℝ) :
    HasExponentialConcentrationWith d μ C c =
      (0 < C ∧ 0 < c ∧
        ∀ r : ℝ, 0 < r → concentrationFunction d μ r ≤ C * Real.exp (-c * r)) := by
  rfl

@[simp, grind =]
theorem hasExponentialConcentrationWith_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ} :
    HasExponentialConcentrationWith d μ C c ↔
      0 < C ∧ 0 < c ∧
        ∀ r : ℝ, 0 < r → concentrationFunction d μ r ≤ C * Real.exp (-c * r) :=
  Iff.rfl

theorem HasExponentialConcentrationWith.C_pos {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasExponentialConcentrationWith d μ C c) : 0 < C :=
  h.1

theorem HasExponentialConcentrationWith.c_pos {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasExponentialConcentrationWith d μ C c) : 0 < c :=
  h.2.1

theorem HasExponentialConcentrationWith.bound {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasExponentialConcentrationWith d μ C c) {r : ℝ} (hr : 0 < r) :
    concentrationFunction d μ r ≤ C * Real.exp (-c * r) :=
  h.2.2 r hr

/-- Exponential concentration on `(X, d, μ)`: existence of `C, c > 0` satisfying
`HasExponentialConcentrationWith d μ C c`. -/
def HasExponentialConcentration {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) : Prop :=
  ∃ C c : ℝ, HasExponentialConcentrationWith d μ C c

theorem hasExponentialConcentration_def {X : Type*} [MeasurableSpace X]
    (d : X → X → ℝ) (μ : MeasureTheory.Measure X) :
    HasExponentialConcentration d μ = (∃ C c : ℝ, HasExponentialConcentrationWith d μ C c) := by
  rfl

@[simp, grind =]
theorem hasExponentialConcentration_iff {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} :
    HasExponentialConcentration d μ ↔ ∃ C c : ℝ, HasExponentialConcentrationWith d μ C c :=
  Iff.rfl

theorem HasExponentialConcentrationWith.hasExponentialConcentration {X : Type*}
    [MeasurableSpace X] {d : X → X → ℝ} {μ : MeasureTheory.Measure X} {C c : ℝ}
    (h : HasExponentialConcentrationWith d μ C c) : HasExponentialConcentration d μ :=
  ⟨C, c, h⟩

/-- Normal concentration implies exponential concentration. -/
theorem HasNormalConcentration.hasExponentialConcentration {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} (h : HasNormalConcentration d μ) :
    HasExponentialConcentration d μ := by
  rcases h with ⟨C, c, hC, hc, hbound⟩
  refine ⟨C * Real.exp (c / 4), c, mul_pos hC (Real.exp_pos _), hc, fun r hr ↦ ?_⟩
  refine (hbound r hr).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have hsq : 0 ≤ c * (r - 1 / 2) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  nlinarith

/-! ### Asymmetric `L`-Lipschitz functions -/

/-- A function `f : X → ℝ` is `L`-Lipschitz on `(X, d)` if `f z - f x ≤ L * d x z` for all
`x, z : X`. -/
def IsIrrevLipschitz {X : Type*} (d : X → X → ℝ) (L : ℝ) (f : X → ℝ) : Prop :=
  ∀ x z : X, f z - f x ≤ L * d x z

theorem isIrrevLipschitz_def {X : Type*} (d : X → X → ℝ) (L : ℝ) (f : X → ℝ) :
    IsIrrevLipschitz d L f = (∀ x z : X, f z - f x ≤ L * d x z) := by
  rfl

@[simp, grind =]
theorem isIrrevLipschitz_iff {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ} :
    IsIrrevLipschitz d L f ↔ ∀ x z : X, f z - f x ≤ L * d x z :=
  Iff.rfl

/-- The set `\mathrm{Lip}_L(X)` of all `L`-Lipschitz real-valued functions on `(X, d)`. -/
def irrevLipSet {X : Type*} (d : X → X → ℝ) (L : ℝ) : Set (X → ℝ) :=
  {f | IsIrrevLipschitz d L f}

theorem irrevLipSet_def {X : Type*} (d : X → X → ℝ) (L : ℝ) :
    irrevLipSet d L = {f | IsIrrevLipschitz d L f} := by
  rfl

@[simp, grind =]
theorem mem_irrevLipSet_iff {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ} :
    f ∈ irrevLipSet d L ↔ IsIrrevLipschitz d L f := by
  simp [irrevLipSet_def]

theorem IsIrrevLipschitz.sub_le {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ}
    (hf : IsIrrevLipschitz d L f) (x z : X) : f z - f x ≤ L * d x z :=
  hf x z

theorem IsIrrevLipschitz.le_add_mul {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ}
    (hf : IsIrrevLipschitz d L f) (x z : X) : f z ≤ f x + L * d x z := by
  linarith [hf x z]

theorem isIrrevLipschitz_const {X : Type*} {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    {L : ℝ} (hL : 0 ≤ L) (c : ℝ) : IsIrrevLipschitz d L (fun _ ↦ c) :=
  fun x z ↦ by simpa using mul_nonneg hL (hd x z)

theorem IsIrrevLipschitz.mono {X : Type*} {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) {f : X → ℝ} (hf : IsIrrevLipschitz d L₁ f) :
    IsIrrevLipschitz d L₂ f :=
  fun x z ↦ (hf x z).trans (mul_le_mul_of_nonneg_right hL (hd x z))

theorem IsIrrevLipschitz.smul {X : Type*} {d : X → X → ℝ} {L c : ℝ} (hc : 0 ≤ c)
    {f : X → ℝ} (hf : IsIrrevLipschitz d L f) :
    IsIrrevLipschitz d (c * L) (fun x ↦ c * f x) := by
  intro x z
  have h := mul_le_mul_of_nonneg_left (hf x z) hc
  linarith

theorem IsIrrevLipschitz.add_const {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ}
    (hf : IsIrrevLipschitz d L f) (c : ℝ) : IsIrrevLipschitz d L (fun x ↦ f x + c) :=
  fun x z ↦ by linarith [hf x z]

theorem IsIrrevLipschitz.sub_const {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ}
    (hf : IsIrrevLipschitz d L f) (c : ℝ) : IsIrrevLipschitz d L (fun x ↦ f x - c) :=
  fun x z ↦ by linarith [hf x z]

/-- Negating `f` exchanges `d` with the reversed distance `fun x z ↦ d z x`. -/
theorem isIrrevLipschitz_neg_iff {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ} :
    IsIrrevLipschitz d L (fun x ↦ -f x) ↔ IsIrrevLipschitz (fun x z ↦ d z x) L f := by
  constructor
  · intro hf x z
    have h := hf z x
    linarith
  · intro hf x z
    have h := hf z x
    linarith

/-- Negating `f` is `L`-Lipschitz for the reversed distance if and only if `f` is `L`-Lipschitz
for `d`. -/
theorem isIrrevLipschitz_reverse_neg_iff {X : Type*} {d : X → X → ℝ} {L : ℝ} {f : X → ℝ} :
    IsIrrevLipschitz (fun x z ↦ d z x) L (fun x ↦ -f x) ↔ IsIrrevLipschitz d L f :=
  isIrrevLipschitz_neg_iff

/-- On a `MetricSpace`, `IsIrrevLipschitz dist L f` agrees with `LipschitzWith (NNReal.mk L hL) f`
for `0 ≤ L`. -/
theorem isIrrevLipschitz_dist_iff {X : Type*} [MetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {f : X → ℝ} : IsIrrevLipschitz dist L f ↔ LipschitzWith (NNReal.mk L hL) f := by
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro hf x z
    rw [Real.dist_eq, NNReal.coe_mk, abs_le]
    exact ⟨by linarith [hf x z], by rw [← dist_comm z x]; exact hf z x⟩
  · intro hf x z
    have h := hf z x
    rw [Real.dist_eq, NNReal.coe_mk, dist_comm] at h
    exact (le_abs_self _).trans h

/-- Every `L`-Lipschitz function on an irreversible metric space with jointly continuous distance
is continuous. -/
theorem IsIrrevLipschitz.continuous {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) (hcont : Continuous (Function.uncurry d))
    {L : ℝ} {f : X → ℝ} (hf : IsIrrevLipschitz d L f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max L 1
  have hLM : L ≤ M := le_max_left L 1
  let g : X → ℝ := fun x ↦ M * max (d x₀ x) (d x x₀)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x ↦ d x₀ x) := hcont.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun x ↦ d x x₀) := hcont.comp (continuous_id.prodMk continuous_const)
    exact continuous_const.mul (h1.max h2)
  have hg_open : IsOpen {x : X | g x < ε} := isOpen_Iio.preimage hg_cont
  have hx₀ : x₀ ∈ {x : X | g x < ε} := by
    simp [g, hd.self x₀, hε]
  refine Filter.mem_of_superset (hg_open.mem_nhds hx₀) fun x hx ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) (mem_ofPred.mp hx)
  · have h1 : f x₀ - f x ≤ L * d x x₀ := hf x x₀
    have h2 : L * d x x₀ ≤ M * d x x₀ := mul_le_mul_of_nonneg_right hLM (hd.nonneg x x₀)
    have h3 : M * d x x₀ ≤ g x :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans (le_max_right L 1))
    linarith
  · have h1 : f x - f x₀ ≤ L * d x₀ x := hf x₀ x
    have h2 : L * d x₀ x ≤ M * d x₀ x := mul_le_mul_of_nonneg_right hLM (hd.nonneg x₀ x)
    have h3 : M * d x₀ x ≤ g x :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans (le_max_right L 1))
    linarith

/-- Every `L`-Lipschitz function on an irreversible metric measure space is Borel measurable. -/
theorem IsIrrevLipschitz.measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} (hX : IsIrreversibleMetricMeasureSpace d μ)
    {L : ℝ} {f : X → ℝ} (hf : IsIrrevLipschitz d L f) : Measurable f := by
  have hopens := hX.opensMeasurable
  exact (hf.continuous hX.isIrreversibleMetric hX.continuous_dist).measurable

/-- Truncating an `L`-Lipschitz function from above by a constant preserves `L`-Lipschitzness. -/
theorem IsIrrevLipschitz.min_const {X : Type*} {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    {L : ℝ} (hL : 0 ≤ L) {f : X → ℝ} (hf : IsIrrevLipschitz d L f) (r : ℝ) :
    IsIrrevLipschitz d L (fun x ↦ min (f x) r) := by
  intro x z
  dsimp only
  have hnn : 0 ≤ L * d x z := mul_nonneg hL (hd x z)
  rcases le_total (f x) r with hfx | hfx
  · rw [min_eq_left hfx]
    linarith [min_le_left (f z) r, hf x z]
  · rw [min_eq_right hfx]
    linarith [min_le_right (f z) r]

/-- Truncating an `L`-Lipschitz function from below by a constant preserves `L`-Lipschitzness. -/
theorem IsIrrevLipschitz.max_const {X : Type*} {d : X → X → ℝ} (hd : ∀ x z, 0 ≤ d x z)
    {L : ℝ} (hL : 0 ≤ L) {f : X → ℝ} (hf : IsIrrevLipschitz d L f) (c : ℝ) :
    IsIrrevLipschitz d L (fun x ↦ max (f x) c) := by
  intro x z
  dsimp only
  have hnn : 0 ≤ L * d x z := mul_nonneg hL (hd x z)
  rcases le_total (f z) c with hfz | hfz
  · rw [max_eq_right hfz]
    linarith [le_max_right (f x) c]
  · rw [max_eq_left hfz]
    linarith [le_max_left (f x) c, hf x z]

/-- Forward distance `x ↦ \inf_{z \in A} d(z, x)` from a nonempty set `A` is `1`-Lipschitz. -/
theorem isIrrevLipschitz_csInf_dist_right {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) {A : Set X} (hA : A.Nonempty) :
    IsIrrevLipschitz d 1 (fun x ↦ sInf ((fun z ↦ d z x) '' A)) := by
  intro x₁ x₂
  dsimp only
  rw [one_mul, sub_le_iff_le_add']
  suffices h : sInf ((fun z ↦ d z x₂) '' A) - d x₁ x₂ ≤ sInf ((fun z ↦ d z x₁) '' A) by linarith
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨z, hzA, rfl⟩
  have hbdd : BddBelow ((fun w ↦ d w x₂) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact hd.nonneg w x₂
  have hle : sInf ((fun w ↦ d w x₂) '' A) ≤ d z x₂ :=
    csInf_le hbdd ⟨z, hzA, rfl⟩
  linarith [hd.triangle z x₁ x₂]

/-- Negated backward distance `x ↦ -\inf_{z \in A} d(x, z)` to a nonempty set `A` is
`1`-Lipschitz. -/
theorem isIrrevLipschitz_neg_csInf_dist_left {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) {A : Set X} (hA : A.Nonempty) :
    IsIrrevLipschitz d 1 (fun x ↦ -sInf ((fun z ↦ d x z) '' A)) :=
  isIrrevLipschitz_neg_iff.mpr (isIrrevLipschitz_csInf_dist_right hd.reverse hA)

/-- Truncated forward set distance `x ↦ \min(\inf_{z \in A} d(z, x), r)` is `1`-Lipschitz for any
nonempty `A`. -/
theorem isIrrevLipschitz_min_csInf_dist_right {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) {A : Set X} (hA : A.Nonempty) (r : ℝ) :
    IsIrrevLipschitz d 1 (fun x ↦ min (sInf ((fun z ↦ d z x) '' A)) r) :=
  (isIrrevLipschitz_csInf_dist_right hd hA).min_const hd.nonneg zero_le_one r

/-- Truncated negated backward set distance `x ↦ \max(-\inf_{z \in A} d(x, z), -r)` is
`1`-Lipschitz for any nonempty `A`. -/
theorem isIrrevLipschitz_max_neg_csInf_dist_left {X : Type*} {d : X → X → ℝ}
    (hd : IsIrreversibleMetric d) {A : Set X} (hA : A.Nonempty) (r : ℝ) :
    IsIrrevLipschitz d 1 (fun x ↦ max (-sInf ((fun z ↦ d x z) '' A)) (-r)) :=
  (isIrrevLipschitz_neg_csInf_dist_left hd hA).max_const hd.nonneg zero_le_one (-r)

/-! ### Medians and concentration inequalities around a median -/

/-- A real number `m` is a median of `f : X → ℝ` with respect to `μ` if both `{x | f x ≤ m}` and
`{x | m ≤ f x}` have measure at least `1 / 2`. -/
def IsMedian {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (f : X → ℝ) (m : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ μ.real {x : X | f x ≤ m} ∧ (1 / 2 : ℝ) ≤ μ.real {x : X | m ≤ f x}

theorem isMedian_def {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (f : X → ℝ) (m : ℝ) :
    IsMedian μ f m =
      ((1 / 2 : ℝ) ≤ μ.real {x : X | f x ≤ m} ∧ (1 / 2 : ℝ) ≤ μ.real {x : X | m ≤ f x}) := by
  rfl

@[simp, grind =]
theorem isMedian_iff {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {f : X → ℝ} {m : ℝ} :
    IsMedian μ f m ↔
      (1 / 2 : ℝ) ≤ μ.real {x : X | f x ≤ m} ∧ (1 / 2 : ℝ) ≤ μ.real {x : X | m ≤ f x} :=
  Iff.rfl

theorem IsMedian.measureReal_le {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {f : X → ℝ} {m : ℝ} (hm : IsMedian μ f m) : (1 / 2 : ℝ) ≤ μ.real {x : X | f x ≤ m} :=
  hm.1

theorem IsMedian.measureReal_ge {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {f : X → ℝ} {m : ℝ} (hm : IsMedian μ f m) : (1 / 2 : ℝ) ≤ μ.real {x : X | m ≤ f x} :=
  hm.2

/-- If `m` is a median of `f`, then `-m` is a median of `-f`. -/
theorem IsMedian.neg {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {f : X → ℝ} {m : ℝ} (hm : IsMedian μ f m) : IsMedian μ (fun x ↦ -f x) (-m) := by
  have h1 : {x : X | -f x ≤ -m} = {x : X | m ≤ f x} := by ext x; simp [neg_le_neg_iff]
  have h2 : {x : X | -m ≤ -f x} = {x : X | f x ≤ m} := by ext x; simp [neg_le_neg_iff]
  exact ⟨h1 ▸ hm.2, h2 ▸ hm.1⟩

/-- Every measurable real-valued function on a probability space admits a median. -/
theorem exists_isMedian {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    ∃ m : ℝ, IsMedian μ f m := by
  let S : Set ℝ := {t : ℝ | (1 / 2 : ℝ) ≤ μ.real {x : X | f x ≤ t}}
  have hS_ne : S.Nonempty := by
    let E : ℕ → Set X := fun n ↦ {x : X | f x ≤ (n : ℝ)}
    have hE_mono : Monotone E := by
      intro m n hmn x hx
      simp only [E, mem_ofPred_eq] at hx ⊢
      exact hx.trans (Nat.cast_le.mpr hmn)
    have hE_union : (⋃ n : ℕ, E n) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true, E, mem_ofPred_eq]
      exact exists_nat_ge (f x)
    have htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hE_mono
      rwa [hE_union, measure_univ] at h
    have htend_real : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 1) := by
      rw [← ENNReal.toReal_one]
      exact Filter.Tendsto.comp (g := ENNReal.toReal)
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto htend
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend_real).1 (1 / 2) (by norm_num)) with
      ⟨N, hN⟩
    exact ⟨(N : ℝ), (hN N le_rfl).le⟩
  have hS_bdd : BddBelow S := by
    let F : ℕ → Set X := fun n ↦ {x : X | f x ≤ -(n : ℝ)}
    have hF_meas : ∀ n, NullMeasurableSet (F n) μ :=
      fun n ↦ (hf measurableSet_Iic).nullMeasurableSet
    have hF_anti : Antitone F := by
      intro m n hmn x hx
      simp only [F, mem_ofPred_eq] at hx ⊢
      exact hx.trans (neg_le_neg (Nat.cast_le.mpr hmn))
    have hF_inter : (⋂ n : ℕ, F n) = ∅ := by
      ext x
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, F, mem_ofPred_eq, not_le]
      rcases exists_nat_gt (-f x) with ⟨n, hn⟩
      exact ⟨n, by linarith⟩
    have htend : Tendsto (fun n ↦ μ (F n)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) hF_meas hF_anti ⟨0, measure_ne_top μ _⟩
      rwa [hF_inter, measure_empty] at h
    have htend_real : Tendsto (fun n ↦ μ.real (F n)) atTop (𝓝 0) := by
      rw [← ENNReal.toReal_zero]
      exact Filter.Tendsto.comp (g := ENNReal.toReal)
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto htend
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend_real).2 (1 / 2) (by norm_num)) with
      ⟨M, hM⟩
    have hFM : μ.real (F M) < 1 / 2 := hM M le_rfl
    refine ⟨-(M : ℝ), fun t ht ↦ ?_⟩
    by_contra hlt
    have hsub : {x : X | f x ≤ t} ⊆ F M := fun x hx ↦
      (mem_ofPred.mp hx).trans (le_of_not_ge hlt)
    have hle : μ.real {x : X | f x ≤ t} ≤ μ.real (F M) := measureReal_mono hsub
    linarith [mem_ofPred.mp ht]
  let m : ℝ := sInf S
  refine ⟨m, ?_, ?_⟩
  · let G : ℕ → Set X := fun n ↦ {x : X | f x ≤ m + 1 / ((n : ℝ) + 1)}
    have hG_meas : ∀ n, NullMeasurableSet (G n) μ :=
      fun n ↦ (hf measurableSet_Iic).nullMeasurableSet
    have hG_anti : Antitone G := by
      intro i j hij x hx
      simp only [G, mem_ofPred_eq] at hx ⊢
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le hi (by exact_mod_cast Nat.add_le_add_right hij 1)
      linarith
    have hG_inter : (⋂ n : ℕ, G n) = {x : X | f x ≤ m} := by
      ext x
      simp only [mem_iInter, G, mem_ofPred_eq]
      constructor
      · intro hx
        by_contra hgt
        rcases exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hgt)) with ⟨n, hn⟩
        linarith [hx n]
      · intro hx n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have htend : Tendsto (fun n ↦ μ (G n)) atTop (𝓝 (μ {x : X | f x ≤ m})) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) hG_meas hG_anti ⟨0, measure_ne_top μ _⟩
      rwa [hG_inter] at h
    have htend_real : Tendsto (fun n ↦ μ.real (G n)) atTop (𝓝 (μ.real {x : X | f x ≤ m})) :=
      Filter.Tendsto.comp (g := ENNReal.toReal)
        (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto htend
    refine ge_of_tendsto' htend_real fun n ↦ ?_
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_csInf_lt hS_ne hlt with ⟨t, htS, htm⟩
    refine (mem_ofPred.mp htS).trans (measureReal_mono fun x hx ↦ ?_)
    exact mem_ofPred.mpr ((mem_ofPred.mp hx).trans htm.le)
  · let H : ℕ → Set X := fun n ↦ {x : X | f x ≤ m - 1 / ((n : ℝ) + 1)}
    have hH_mono : Monotone H := by
      intro i j hij x hx
      simp only [H, mem_ofPred_eq] at hx ⊢
      refine hx.trans ?_
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le hi (by exact_mod_cast Nat.add_le_add_right hij 1)
      linarith
    have hH_union : (⋃ n : ℕ, H n) = {x : X | f x < m} := by
      ext x
      simp only [mem_iUnion, H, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hx⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hlt
        rcases exists_nat_one_div_lt (sub_pos.mpr hlt) with ⟨n, hn⟩
        exact ⟨n, by linarith⟩
    have htend : Tendsto (fun n ↦ μ (H n)) atTop (𝓝 (μ {x : X | f x < m})) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hH_mono
      rwa [hH_union] at h
    have htend_real : Tendsto (fun n ↦ μ.real (H n)) atTop (𝓝 (μ.real {x : X | f x < m})) :=
      Filter.Tendsto.comp (g := ENNReal.toReal)
        (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto htend
    have hlt_le : μ.real {x : X | f x < m} ≤ 1 / 2 := by
      refine le_of_tendsto' htend_real fun n ↦ ?_
      by_contra hge
      have hmem : m - 1 / ((n : ℝ) + 1) ∈ S := mem_ofPred.mpr (not_le.mp hge).le
      have hle : m ≤ m - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd hmem
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hmeas_lt : MeasurableSet {x : X | f x < m} := hf measurableSet_Iio
    have hcompl : ({x : X | f x < m} : Set X)ᶜ = {x : X | m ≤ f x} := by ext x; simp
    have hsum := measureReal_add_measureReal_compl (μ := μ) hmeas_lt
    rw [hcompl, probReal_univ] at hsum
    linarith

/-- Upper-tail concentration inequality above a median: for `0 < L`, `L`-Lipschitz `f`, median `m`,
and `0 < r`, `μ.real {z | m + r ≤ f z} ≤ concentrationFunction d μ (r / L)`. -/
theorem measureReal_ge_median_add_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} (hX : IsIrreversibleMetricMeasureSpace d μ)
    {L : ℝ} (hL : 0 < L) {f : X → ℝ} (hf : IsIrrevLipschitz d L f)
    {m : ℝ} (hm : IsMedian μ f m) {r : ℝ} (hr : 0 < r) :
    μ.real {z : X | m + r ≤ f z} ≤ concentrationFunction d μ (r / L) := by
  have hprob := hX.isProbability
  have hf_meas : Measurable f := hf.measurable hX
  let A : Set X := {x : X | f x ≤ m}
  have hA_meas : MeasurableSet A := hf_meas measurableSet_Iic
  have hsub : forwardThickening d A (r / L) ⊆ {z : X | f z < m + r} := by
    intro z hz
    rcases (mem_forwardThickening_iff_of_pos (div_pos hr hL)).mp hz with ⟨x, hxA, hxz⟩
    have hmul : L * d x z < r := by
      have := mul_lt_mul_of_pos_left hxz hL
      rwa [mul_div_cancel₀ r hL.ne'] at this
    exact mem_ofPred.mpr (lt_of_le_of_lt (hf.le_add_mul x z) (by linarith [mem_ofPred.mp hxA]))
  have hmeas_lt : MeasurableSet {z : X | f z < m + r} := hf_meas measurableSet_Iio
  have hcompl : ({z : X | f z < m + r} : Set X)ᶜ = {z : X | m + r ≤ f z} := by ext z; simp
  have hsum := measureReal_add_measureReal_compl (μ := μ) hmeas_lt
  rw [hcompl, probReal_univ] at hsum
  have hmono : μ.real (forwardThickening d A (r / L)) ≤ μ.real {z : X | f z < m + r} :=
    measureReal_mono hsub
  have hmin : min (μ.real (forwardThickening d A (r / L)))
      (μ.real (backwardThickening d A (r / L))) ≤ μ.real (forwardThickening d A (r / L)) :=
    min_le_left _ _
  have hconc := le_concentrationFunction d μ hA_meas hm.measureReal_le (r / L)
  linarith

/-- Lower-tail concentration inequality below a median: for `0 < L`, `L`-Lipschitz `f`, median `m`,
and `0 < r`, `μ.real {z | f z ≤ m - r} ≤ concentrationFunction d μ (r / L)`. -/
theorem measureReal_le_median_sub_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} (hX : IsIrreversibleMetricMeasureSpace d μ)
    {L : ℝ} (hL : 0 < L) {f : X → ℝ} (hf : IsIrrevLipschitz d L f)
    {m : ℝ} (hm : IsMedian μ f m) {r : ℝ} (hr : 0 < r) :
    μ.real {z : X | f z ≤ m - r} ≤ concentrationFunction d μ (r / L) := by
  have hneg : IsIrrevLipschitz (fun x z ↦ d z x) L (fun x ↦ -f x) :=
    isIrrevLipschitz_reverse_neg_iff.mpr hf
  have h := measureReal_ge_median_add_le hX.reverse hL hneg hm.neg hr
  rw [concentrationFunction_reverse] at h
  have hset : {z : X | -m + r ≤ -f z} = {z : X | f z ≤ m - r} := by
    ext z; simp only [mem_ofPred_eq]; constructor <;> intro hz <;> linarith
  rwa [hset] at h

/-- Two-sided concentration inequality around a median: for `0 < L`, `L`-Lipschitz `f`, median `m`,
and `0 < r`, `μ.real {z | r ≤ |f z - m|} ≤ 2 * concentrationFunction d μ (r / L)`. -/
theorem measureReal_abs_sub_median_ge_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : X → X → ℝ} {μ : MeasureTheory.Measure X} (hX : IsIrreversibleMetricMeasureSpace d μ)
    {L : ℝ} (hL : 0 < L) {f : X → ℝ} (hf : IsIrrevLipschitz d L f)
    {m : ℝ} (hm : IsMedian μ f m) {r : ℝ} (hr : 0 < r) :
    μ.real {z : X | r ≤ |f z - m|} ≤ 2 * concentrationFunction d μ (r / L) := by
  have hprob := hX.isProbability
  have hsub : {z : X | r ≤ |f z - m|} ⊆
      {z : X | m + r ≤ f z} ∪ {z : X | f z ≤ m - r} := by
    intro z hz
    rcases le_abs.mp (mem_ofPred.mp hz) with h1 | h2
    · exact Or.inl (mem_ofPred.mpr (by linarith))
    · exact Or.inr (mem_ofPred.mpr (by linarith))
  have h1 := measureReal_ge_median_add_le hX hL hf hm hr
  have h2 := measureReal_le_median_sub_le hX hL hf hm hr
  have hunion : μ.real ({z : X | m + r ≤ f z} ∪ {z : X | f z ≤ m - r}) ≤
      μ.real {z : X | m + r ≤ f z} + μ.real {z : X | f z ≤ m - r} :=
    measureReal_union_le _ _
  have hmono : μ.real {z : X | r ≤ |f z - m|} ≤
      μ.real ({z : X | m + r ≤ f z} ∪ {z : X | f z ≤ m - r}) :=
    measureReal_mono hsub
  linarith

end Papers.arxiv_2512_00703
