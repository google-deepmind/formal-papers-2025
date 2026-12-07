module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Papers.arxiv_2508_18747.Defs

/-! # Function Spaces $M(T, X)$, $B(T, X)$, $(\lambda, \varphi)$-Operators, and Voronoi Cells

Distance-measurability $M(T, X)$, bounded measurable maps $B(T, X)$ with uniform metric and
algebraic operations, positively homogeneous Lipschitz maps $\mathcal{H}(X, Y)$, monotone
functionals $\mathcal{M}(T)$, $(\lambda, \varphi)$-type operators $\mathcal{L}(\lambda, \varphi)$,
and disjoint Voronoi partitions (`arXiv:2508.18747v1`).

## Main declarations
* `IsDistMeasurable`, `isDistMeasurable_iff_measurable`, `IsDistMeasurable.dist`.
* `IsMetricBounded`, `BoundedMeasurableFun`, `BoundedMeasurableFun.ofHoelder`,
  `BoundedMeasurableFun.smulFun`, `BoundedMeasurableFun.indicatorOne`,
  `BoundedMeasurableFun.signedLift`.
* `IsPosHomogeneous`, `IsHomogeneousLipschitz`, `IsMonotoneFunctional`, `IsLambdaPhiOperator`.
* `voronoiRawCell`, `voronoiCell`, `pairwiseDisjoint_voronoiCell`, `iUnion_voronoiCell_eq_univ`,
  `omega_eq_infi_of_mem_voronoiCell`.

## Source correspondence
* Section 1 & Section 2.2 (`M(T, X)`, `B(T, X)`): `IsDistMeasurable`,
  `isDistMeasurable_iff_measurable`, `IsDistMeasurable.dist`, `IsMetricBounded`,
  `BoundedMeasurableFun`.
* Section 2.5: `IsPosHomogeneous`,
  `IsHomogeneousLipschitz`, `IsMonotoneFunctional`, `IsLambdaPhiOperator`.
* Section 4.2: `voronoiRawCell`, `voronoiCell`, `pairwiseDisjoint_voronoiCell`,
  `iUnion_voronoiCell_eq_univ`, `exists_unique_mem_voronoiCell`, `omega_eq_infi_of_mem_voronoiCell`.

## Formalization Notes
None.
-/

public section

open TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Function Spaces $M(T, X)$ and $B(T, X)$ -/

section DistMeasurable

variable {T X Y : Type*} [MeasurableSpace T]

section Pseudo

variable [PseudoMetricSpace X]

/-- Distance-measurability `f ∈ M(T, X)`: `t ↦ dist (f t) x` is measurable for every `x : X`. -/
def IsDistMeasurable (f : T → X) : Prop := ∀ x : X, Measurable fun t ↦ dist (f t) x

theorem isDistMeasurable_iff {f : T → X} :
    IsDistMeasurable f ↔ ∀ x : X, Measurable fun t ↦ dist (f t) x := by exact Iff.rfl

@[simp] theorem isDistMeasurable_const (x₀ : X) :
    IsDistMeasurable (fun _ : T ↦ x₀) := fun _ ↦ measurable_const

theorem Measurable.isDistMeasurable [MeasurableSpace X] [OpensMeasurableSpace X] {f : T → X}
    (hf : Measurable f) : IsDistMeasurable f :=
  fun _ ↦ (continuous_id.dist continuous_const).measurable.comp hf

theorem Continuous.isDistMeasurable [TopologicalSpace T] [OpensMeasurableSpace T] {f : T → X}
    (hf : Continuous f) : IsDistMeasurable f := fun _ ↦ (hf.dist continuous_const).measurable

end Pseudo

section Separable

variable [MetricSpace X] [SeparableSpace X]

/-- Into separable Borel metric `X`, `IsDistMeasurable f` is equivalent to `Measurable f`. -/
theorem isDistMeasurable_iff_measurable [MeasurableSpace X] [BorelSpace X] {f : T → X} :
    IsDistMeasurable f ↔ Measurable f := ⟨fun hf ↦ by
  rw [BorelSpace.measurable_eq (α := X), borel]; refine measurable_generateFrom fun U hU ↦ ?_
  rcases TopologicalSpace.exists_countable_dense X with ⟨D, hDc, hDd⟩
  have _ : Countable D := hDc.to_subtype
  suffices h : U = ⋃ (x : D) (q : {q : ℚ // (0 : ℝ) < q ∧ Metric.ball x.1 q ⊆ U}),
      Metric.ball x.1 q by
    rw [h, Set.preimage_iUnion]; refine MeasurableSet.iUnion fun x ↦ ?_
    rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion fun _ ↦ hf x.1 isOpen_Iio.measurableSet
  ext y; simp only [Set.mem_iUnion, Subtype.exists]
  refine ⟨fun hy ↦ ?_, fun ⟨_, _, _, hq, hyx⟩ ↦ hq.2 hyx⟩
  rcases Metric.isOpen_iff.mp hU y hy with ⟨ε, hε, hyε⟩
  rcases exists_rat_btwn (half_pos hε) with ⟨q, hq0, hqε⟩
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq0
  rcases hDd.inter_open_nonempty _ Metric.isOpen_ball ⟨y, Metric.mem_ball_self hqp⟩ with
    ⟨x, hxy, hxD⟩
  exact ⟨x, hxD, q, ⟨hqp, fun z hzx ↦ hyε (Metric.mem_ball.mpr <| by
    rw [Metric.mem_ball] at hxy hzx; linarith [dist_triangle z x y])⟩,
    by simpa [Metric.mem_ball, dist_comm] using hxy⟩, Measurable.isDistMeasurable⟩

private lemma measurable2_of_isDistMeasurable {Z : Type*} [MetricSpace Y] [SeparableSpace Y]
    [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z] {op : X → Y → Z}
    (hop : Continuous fun p : X × Y ↦ op p.1 p.2) {f : T → X} {g : T → Y}
    (hf : IsDistMeasurable f) (hg : IsDistMeasurable g) : Measurable fun t ↦ op (f t) (g t) := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y; have _ : BorelSpace Y := ⟨rfl⟩
  have _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact hop.measurable2 (isDistMeasurable_iff_measurable.mp hf)
    (isDistMeasurable_iff_measurable.mp hg)

/-- For `f, g ∈ M(T, X)` into separable `X`, `t ↦ dist (f t) (g t)` is measurable. -/
theorem IsDistMeasurable.dist {f g : T → X} (hf : IsDistMeasurable f) (hg : IsDistMeasurable g) :
    Measurable fun t ↦ dist (f t) (g t) := measurable2_of_isDistMeasurable continuous_dist hf hg

theorem IsDistMeasurable.comp_continuous [PseudoMetricSpace Y] {lam : X → Y} (hlam : Continuous lam)
    {f : T → X} (hf : IsDistMeasurable f) : IsDistMeasurable fun t ↦ lam (f t) := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  exact fun _ ↦ (hlam.dist continuous_const).measurable.comp (isDistMeasurable_iff_measurable.mp hf)

end Separable

variable [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

theorem IsDistMeasurable.add {f g : T → X} (hf : IsDistMeasurable f) (hg : IsDistMeasurable g) :
    IsDistMeasurable fun t ↦ f t + g t := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  exact Measurable.isDistMeasurable <|
    measurable2_of_isDistMeasurable continuous_add_of_isLSpace hf hg

theorem IsDistMeasurable.smul {u : T → ℝ} {f : T → X} (hu : IsDistMeasurable u)
    (hf : IsDistMeasurable f) : IsDistMeasurable fun t ↦ u t • f t := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  exact Measurable.isDistMeasurable (measurable2_of_isDistMeasurable continuous_smul hu hf)

end DistMeasurable

section MetricBounded

variable {T X Y : Type*}

section Pseudo

variable [PseudoMetricSpace X]

/-- Metric boundedness: `∃ C > 0, ∃ x : X, ∀ t : T, dist (f t) x < C`. -/
def IsMetricBounded (f : T → X) : Prop := ∃ C > 0, ∃ x : X, ∀ t : T, dist (f t) x < C

theorem isMetricBounded_iff {f : T → X} :
    IsMetricBounded f ↔ ∃ C > 0, ∃ x : X, ∀ t : T, dist (f t) x < C := by exact Iff.rfl

theorem isMetricBounded_iff_forall_exists_lt [Nonempty X] {f : T → X} :
    IsMetricBounded f ↔ ∀ x : X, ∃ C > 0, ∀ t : T, dist (f t) x < C := by
  refine ⟨fun ⟨C, hC, x₀, hf⟩ x ↦ ⟨C + dist x₀ x, add_pos_of_pos_of_nonneg hC dist_nonneg,
    fun t ↦ by linarith [dist_triangle (f t) x₀ x, hf t]⟩, fun h ↦ ?_⟩
  rcases ‹Nonempty X› with ⟨x₀⟩; rcases h x₀ with ⟨C, hC, hf⟩; exact ⟨C, hC, x₀, hf⟩

theorem IsMetricBounded.exists_lt {f : T → X} (hf : IsMetricBounded f) (x : X) :
    ∃ C > 0, ∀ t : T, dist (f t) x < C := by
  have _ : Nonempty X := ⟨x⟩; exact isMetricBounded_iff_forall_exists_lt.mp hf x

theorem IsMetricBounded.of_dist_le {f : T → X} {C : ℝ} (x : X) (h : ∀ t : T, dist (f t) x ≤ C) :
    IsMetricBounded f :=
  ⟨max C 0 + 1, by positivity, x, fun t ↦ (h t).trans_lt (by linarith [le_max_left C 0])⟩

@[simp] theorem isMetricBounded_const (x₀ : X) :
    IsMetricBounded (fun _ : T ↦ x₀) := ⟨1, zero_lt_one, x₀, fun _ ↦ by simp⟩

/-- Post-composition with a Lipschitz map preserves metric boundedness. -/
theorem IsMetricBounded.comp_lipschitz [PseudoMetricSpace Y] {K : ℝ≥0} {lam : X → Y}
    (hlam : LipschitzWith K lam) {f : T → X} (hf : IsMetricBounded f) :
    IsMetricBounded fun t ↦ lam (f t) := by
  rcases hf with ⟨C, _, x₀, hf0⟩; exact IsMetricBounded.of_dist_le (C := (K : ℝ) * C) (lam x₀)
    fun t ↦ (hlam.dist_le_mul (f t) x₀).trans (mul_le_mul_of_nonneg_left (hf0 t).le K.coe_nonneg)

/-- Every continuous map from a compact space `T` into nonempty `X` is metrically bounded. -/
theorem Continuous.isMetricBounded [TopologicalSpace T] [CompactSpace T] [Nonempty X] {f : T → X}
    (hf : Continuous f) : IsMetricBounded f := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  rcases (isCompact_univ.image (hf.dist continuous_const)).bddAbove with ⟨M, hM⟩
  exact IsMetricBounded.of_dist_le x₀ fun t ↦ hM ⟨t, Set.mem_univ t, rfl⟩

end Pseudo

variable [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

/-- Pointwise sum of metrically bounded maps into an $L$-space is metrically bounded. -/
theorem IsMetricBounded.add {f g : T → X} (hf : IsMetricBounded f) (hg : IsMetricBounded g) :
    IsMetricBounded fun t ↦ f t + g t := by
  rcases hf.exists_lt 0 with ⟨C₁, hC₁, hf0⟩; rcases hg.exists_lt 0 with ⟨C₂, hC₂, hg0⟩
  exact ⟨C₁ + C₂, add_pos hC₁ hC₂, 0, fun t ↦ by
    simpa using (dist_add_add_le (f t) 0 (g t) 0).trans_lt (add_lt_add (hf0 t) (hg0 t))⟩

/-- Pointwise scalar product of metrically bounded `u : T → ℝ` and `f : T → X` in an $L$-space. -/
theorem IsMetricBounded.smul {u : T → ℝ} {f : T → X} (hu : IsMetricBounded u)
    (hf : IsMetricBounded f) : IsMetricBounded fun t ↦ u t • f t := by
  rcases hu.exists_lt 0 with ⟨C₁, hC₁, hu0⟩; rcases hf.exists_lt 0 with ⟨C₂, _, hf0⟩
  exact IsMetricBounded.of_dist_le (C := C₁ * C₂) 0 fun t ↦
    (dist_smul_zero_of_isLSpace _ _).trans_le
      (mul_le_mul (by simpa [Real.dist_eq] using (hu0 t).le) (hf0 t).le dist_nonneg hC₁.le)

end MetricBounded

/-- The space `B(T, X)` of bounded distance-measurable maps `f : T → X`. -/
structure BoundedMeasurableFun (T X : Type*) [MeasurableSpace T] [MetricSpace X] where
  /-- Underlying function `T → X`. -/ toFun : T → X
  /-- Distance-measurability `toFun ∈ M(T, X)`. -/ distMeasurable' : IsDistMeasurable toFun
  /-- Metric boundedness of `toFun`. -/ bounded' : IsMetricBounded toFun

namespace BoundedMeasurableFun

/-- Constant bounded measurable map `t ↦ x`. -/
def const (T : Type*) [MeasurableSpace T] {X : Type*} [MetricSpace X] (x : X) :
    BoundedMeasurableFun T X := ⟨fun _ ↦ x, isDistMeasurable_const x, isMetricBounded_const x⟩

section Metric

variable {T X Y : Type*} [MeasurableSpace T] [MetricSpace X] (f g : BoundedMeasurableFun T X)

/-- Function-like coercion for `BoundedMeasurableFun T X`. -/
instance instFunLike : FunLike (BoundedMeasurableFun T X) T X :=
  ⟨toFun, fun f g h ↦ by cases f; cases g; congr⟩

@[ext] theorem ext {f g : BoundedMeasurableFun T X} (h : ∀ t : T, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (u : T → X) (hm hb) : ⇑(mk u hm hb) = u := by rfl

@[simp, grind =] theorem const_apply (x : X) (t : T) : const T x t = x := by rfl

theorem distMeasurable : IsDistMeasurable f := f.distMeasurable'

theorem isMetricBounded : IsMetricBounded f := f.bounded'

theorem bddAbove_range_dist : BddAbove (Set.range fun t : T ↦ dist (f t) (g t)) := by
  rcases f.isMetricBounded with ⟨C₁, _, x₁, hf⟩
  rcases g.isMetricBounded.exists_lt x₁ with ⟨C₂, _, hg⟩; refine ⟨C₁ + C₂, ?_⟩; rintro _ ⟨t, rfl⟩
  exact (dist_triangle_right _ _ x₁).trans (add_lt_add (hf t) (hg t)).le

/-- Uniform metric space structure `dist f g = ⨆ t : T, dist (f t) (g t)` on `B(T, X)`. -/
noncomputable instance instMetricSpace : MetricSpace (BoundedMeasurableFun T X) where
  dist u v := ⨆ t : T, dist (u t) (v t); dist_self _ := (by simp)
  dist_comm _ _ := (by simp only [dist_comm])
  dist_triangle u v w := by
    by_cases hT : Nonempty T
    · exact ciSup_le fun t ↦ (dist_triangle _ (v t) _).trans
        (add_le_add (le_ciSup (bddAbove_range_dist u v) t) (le_ciSup (bddAbove_range_dist v w) t))
    · rw [not_nonempty_iff] at hT; simp
  eq_of_dist_eq_zero {u v} h := ext fun t ↦ dist_eq_zero.mp <|
    le_antisymm ((le_ciSup (bddAbove_range_dist u v) t).trans_eq h) dist_nonneg

theorem dist_eq_iSup : dist f g = ⨆ t : T, dist (f t) (g t) := by rfl

theorem dist_apply_le_dist (t : T) : dist (f t) (g t) ≤ dist f g :=
  le_ciSup (bddAbove_range_dist f g) t

theorem dist_le_iff {f g : BoundedMeasurableFun T X} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ t : T, dist (f t) (g t) ≤ C := by
  by_cases hT : Nonempty T; · exact ciSup_le_iff (bddAbove_range_dist f g)
  · rw [not_nonempty_iff] at hT; simp [dist_eq_iSup, hC]

end Metric

section Separable

variable {T X Y : Type*} [MeasurableSpace T] [MetricSpace X] [SeparableSpace X]

/-- Pointwise distance `t ↦ dist (f t) (g t)` in `B(T, ℝ)` when `X` is separable. -/
def distFun (f g : BoundedMeasurableFun T X) : BoundedMeasurableFun T ℝ :=
  ⟨fun t ↦ dist (f t) (g t), Measurable.isDistMeasurable (f.distMeasurable.dist g.distMeasurable),
    IsMetricBounded.of_dist_le (C := dist f g) 0 fun t ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := f t) (y := g t))] using
        dist_apply_le_dist f g t⟩

@[simp, grind =] theorem distFun_apply (f g : BoundedMeasurableFun T X) (t : T) :
    distFun f g t = dist (f t) (g t) := by rfl

variable [MetricSpace Y]

/-- Post-composition of `f ∈ B(T, X)` (separable `X`) with a Lipschitz map `lam : X → Y`. -/
def compLipschitz {K : ℝ≥0} (lam : X → Y) (hlam : LipschitzWith K lam)
    (f : BoundedMeasurableFun T X) : BoundedMeasurableFun T Y :=
  ⟨fun t ↦ lam (f t), f.distMeasurable.comp_continuous hlam.continuous,
    f.isMetricBounded.comp_lipschitz hlam⟩

@[simp, grind =] theorem compLipschitz_apply {K : ℝ≥0} (lam : X → Y) (hlam : LipschitzWith K lam)
    (f : BoundedMeasurableFun T X) (t : T) : compLipschitz lam hlam f t = lam (f t) := by rfl

/-- Post-composition of `f ∈ B(T, X)` (separable `X`) with a nonexpansive map `lam : X → Y`. -/
def compNonexpansive (lam : X → Y) (hlam : IsNonexpansiveMap lam)
    (f : BoundedMeasurableFun T X) : BoundedMeasurableFun T Y :=
  compLipschitz lam hlam.lipschitzWith f

@[simp, grind =] theorem compNonexpansive_apply (lam : X → Y) (hlam : IsNonexpansiveMap lam)
    (f : BoundedMeasurableFun T X) (t : T) : compNonexpansive lam hlam f t = lam (f t) := by rfl

end Separable

section HoelderEmbed

variable {T X : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [Nonempty X] {ω : ModulusOfContinuity} {f : T → X}

/-- Embedding of any `H^ω(T, X)` map on a compact Borel metric space `T` into `B(T, X)`. -/
def ofHoelder (hf : f ∈ hoelderClass ω T X) : BoundedMeasurableFun T X :=
  ⟨f, Continuous.isDistMeasurable (continuous_of_mem_hoelderClass hf),
    Continuous.isMetricBounded (continuous_of_mem_hoelderClass hf)⟩

@[simp, grind =] theorem ofHoelder_apply (hf : f ∈ hoelderClass ω T X) (t : T) :
    ofHoelder hf t = f t := by rfl

end HoelderEmbed

section ZeroFun

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [Zero X]

/-- Zero element `t ↦ 0` of `B(T, X)`. -/
instance instZero : Zero (BoundedMeasurableFun T X) := ⟨const T 0⟩

@[simp, grind =] theorem zero_apply (t : T) : (0 : BoundedMeasurableFun T X) t = 0 := by rfl

end ZeroFun

section LSpaceAlgebra

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X]
  [DistribMulAction ℝ X] [IsLSpace X] (u : BoundedMeasurableFun T ℝ)
  (f g : BoundedMeasurableFun T X)

/-- Pointwise addition on `B(T, X)`. -/
instance instAdd : Add (BoundedMeasurableFun T X) :=
  ⟨fun f g ↦ ⟨fun t ↦ f t + g t, f.distMeasurable.add g.distMeasurable,
    f.isMetricBounded.add g.isMetricBounded⟩⟩

@[simp, grind =] theorem add_apply (t : T) : (f + g) t = f t + g t := by rfl

/-- Pointwise `AddCommMonoid` structure on `B(T, X)` for an $L$-space `X`. -/
instance instAddCommMonoid : AddCommMonoid (BoundedMeasurableFun T X) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := nsmulRec

/-- Pointwise scalar multiplication `u • f` of `u ∈ B(T, ℝ)` and `f ∈ B(T, X)`. -/
def smulFun : BoundedMeasurableFun T X :=
  ⟨fun t ↦ u t • f t, u.distMeasurable.smul f.distMeasurable,
    u.isMetricBounded.smul f.isMetricBounded⟩

@[simp, grind =] theorem smulFun_apply (t : T) : smulFun u f t = u t • f t := by rfl

/-- Pointwise scalar product `t ↦ u t • x` of `u ∈ B(T, ℝ)` with `x : X`. -/
def smulConst (x : X) : BoundedMeasurableFun T X := smulFun u (const T x)

@[simp, grind =] theorem smulConst_apply (x : X) (t : T) : smulConst u x t = u t • x := by rfl

/-- Constant real scalar multiplication on `B(T, X)`. -/
instance instSMulReal : SMul ℝ (BoundedMeasurableFun T X) := ⟨fun α h ↦ smulFun (const T α) h⟩

@[simp, grind =] theorem smul_apply (α : ℝ) (t : T) : (α • f) t = α • f t := by rfl

/-- Distributive real scalar action on `B(T, X)`. -/
instance instDistribMulAction : DistribMulAction ℝ (BoundedMeasurableFun T X) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp [zero_apply, smul_apply]
  smul_add _ _ _ := by ext; simp [add_apply, smul_apply, smul_add]

/-- `B(T, X)` is a semilinear space whenever `X` is an $L$-space. -/
instance instIsSemilinearSpace : IsSemilinearSpace (BoundedMeasurableFun T X) :=
  ⟨fun _ ↦ by ext; simp [zero_apply, smul_apply]⟩

end LSpaceAlgebra

section RealAlgebra

variable {T : Type*} [MeasurableSpace T] (u v : BoundedMeasurableFun T ℝ)

/-- Pointwise negation on `B(T, ℝ)`. -/
instance instNegReal : Neg (BoundedMeasurableFun T ℝ) := ⟨fun w ↦ (-1 : ℝ) • w⟩

@[simp, grind =] theorem neg_apply (t : T) : (-u) t = -u t := by
  change ((-1 : ℝ) • u) t = -u t; simp

/-- Pointwise subtraction on `B(T, ℝ)`. -/
instance instSubReal : Sub (BoundedMeasurableFun T ℝ) := ⟨fun a b ↦ a + -b⟩

@[simp, grind =] theorem sub_apply (t : T) : (u - v) t = u t - v t := by
  change (u + -v) t = u t - v t; simp [sub_eq_add_neg]

/-- Pointwise additive group structure on `B(T, ℝ)`. -/
instance instAddCommGroupReal : AddCommGroup (BoundedMeasurableFun T ℝ) where
  neg := Neg.neg
  sub := Sub.sub
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := by rfl
  neg_add_cancel _ := by ext; simp

/-- Real module structure on `B(T, ℝ)`. -/
instance instModuleReal : Module ℝ (BoundedMeasurableFun T ℝ) where
  add_smul _ _ _ := by ext; simp [add_apply, smul_apply, add_mul]
  zero_smul _ := by ext; simp [zero_apply]

/-- Pointwise multiplication on `B(T, ℝ)`. -/
instance instMulReal : Mul (BoundedMeasurableFun T ℝ) := ⟨smulFun⟩

@[simp, grind =] theorem mul_apply (t : T) : (u * v) t = u t * v t := by rfl

/-- Characteristic function `χ_Q : B(T, ℝ)` of a measurable set `Q ⊆ T`. -/
noncomputable def indicatorOne {Q : Set T} (hQ : MeasurableSet Q) : BoundedMeasurableFun T ℝ :=
  ⟨Q.indicator fun _ ↦ (1 : ℝ),
    Measurable.isDistMeasurable ((measurable_const (a := (1 : ℝ))).indicator hQ),
    IsMetricBounded.of_dist_le (C := 1) 0 fun t ↦ by by_cases ht : t ∈ Q <;> simp [ht]⟩

@[simp, grind =] theorem indicatorOne_apply {Q : Set T} (hQ : MeasurableSet Q) (t : T) :
    indicatorOne hQ t = Q.indicator (fun _ ↦ (1 : ℝ)) t := by rfl

/-- Positive part `u_+ ∈ B(T, ℝ)` of `u ∈ B(T, ℝ)`. -/
def posPart : BoundedMeasurableFun T ℝ :=
  compLipschitz Papers.arxiv_2508_18747.posPart lipschitzWith_posPart u

@[simp, grind =] theorem posPart_apply (t : T) :
    u.posPart t = Papers.arxiv_2508_18747.posPart (u t) := by rfl

/-- Negative part `u_- ∈ B(T, ℝ)` of `u ∈ B(T, ℝ)`. -/
def negPart : BoundedMeasurableFun T ℝ :=
  compLipschitz Papers.arxiv_2508_18747.negPart lipschitzWith_negPart u

@[simp, grind =] theorem negPart_apply (t : T) :
    u.negPart t = Papers.arxiv_2508_18747.negPart (u t) := by rfl

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

/-- Bundled signed lift `u_x ∈ B(T, X)` of `u ∈ B(T, ℝ)` along `x : X` in an $L$-space. -/
noncomputable def signedLift (x : X) : BoundedMeasurableFun T X :=
  u.posPart.smulConst x + u.negPart.smulConst (invElem x)

@[simp, grind =] theorem signedLift_apply (x : X) (t : T) :
    u.signedLift x t = Papers.arxiv_2508_18747.signedLift u x t := by
  simp [signedLift, Papers.arxiv_2508_18747.signedLift_apply]

end RealAlgebra

end BoundedMeasurableFun

/-! ### 2. Operators of $(\lambda, \varphi)$-Type -/

section HomogeneousLipschitz

variable {X Y : Type*} [SMul ℝ X] [SMul ℝ Y] {lam : X → Y}

/-- Positive homogeneity: `lam (α • x) = α • lam x` for all `α ≥ 0` and `x : X`. -/
def IsPosHomogeneous (lam : X → Y) : Prop := ∀ ⦃α : ℝ⦄, 0 ≤ α → ∀ x : X, lam (α • x) = α • lam x

theorem isPosHomogeneous_iff :
    IsPosHomogeneous lam ↔ ∀ ⦃α : ℝ⦄, 0 ≤ α → ∀ x, lam (α • x) = α • lam x := by exact Iff.rfl

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Membership in `𝓗(X, Y)`: positively homogeneous and nonexpansive ($1$-Lipschitz). -/
def IsHomogeneousLipschitz (lam : X → Y) : Prop := IsPosHomogeneous lam ∧ IsNonexpansiveMap lam

theorem isHomogeneousLipschitz_iff :
    IsHomogeneousLipschitz lam ↔ IsPosHomogeneous lam ∧ IsNonexpansiveMap lam := by exact Iff.rfl

theorem IsHomogeneousLipschitz.isPosHomogeneous (h : IsHomogeneousLipschitz lam) :
    IsPosHomogeneous lam := h.1

theorem IsHomogeneousLipschitz.isNonexpansiveMap (h : IsHomogeneousLipschitz lam) :
    IsNonexpansiveMap lam := h.2

end HomogeneousLipschitz

/-- Any positively homogeneous map into a semilinear space maps `0` to `0`. -/
theorem IsPosHomogeneous.map_zero {X Y : Type*} [AddCommMonoid X] [DistribMulAction ℝ X]
    [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsSemilinearSpace Y]
    {lam : X → Y} (h : IsPosHomogeneous lam) : lam 0 = 0 := by simpa using h le_rfl (0 : X)

theorem ConvexifyingOperator.isHomogeneousLipschitz {X : Type*} [MetricSpace X] [AddCommMonoid X]
    [DistribMulAction ℝ X] [IsSemilinearSpace X] (P : ConvexifyingOperator X) :
    IsHomogeneousLipschitz P := ⟨fun α _ x ↦ P.map_smul α x, P.nonexpansive⟩

section MonotoneFunctional

variable {T : Type*} [MeasurableSpace T] {φ : BoundedMeasurableFun T ℝ → ℝ}

/-- Monotone functional `φ ∈ 𝓜(T)`: `0 ≤ f ≤ g` pointwise implies `φ f ≤ φ g`. -/
def IsMonotoneFunctional (φ : BoundedMeasurableFun T ℝ → ℝ) : Prop :=
  ∀ ⦃f g : BoundedMeasurableFun T ℝ⦄, (∀ t, 0 ≤ f t) → (∀ t, f t ≤ g t) → φ f ≤ φ g

theorem isMonotoneFunctional_iff : IsMonotoneFunctional φ ↔
    ∀ ⦃f g : BoundedMeasurableFun T ℝ⦄, (∀ t, 0 ≤ f t) → (∀ t, f t ≤ g t) → φ f ≤ φ g := by
  exact Iff.rfl

end MonotoneFunctional

section LambdaPhi

variable {T X Y : Type*} [MeasurableSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [MetricSpace Y] [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsLSpace Y]

/-- Operator `Λ : B(T, X) → Y` of `(lam, φ)`-type (`Λ ∈ 𝓛(lam, φ)`). -/
structure IsLambdaPhiOperator (lam : X → Y) (φ : BoundedMeasurableFun T ℝ → ℝ)
    (Λ : BoundedMeasurableFun T X → Y) : Prop where
  /-- `lam ∈ 𝓗(X, Y)`. -/ homogeneousLipschitz : IsHomogeneousLipschitz lam
  /-- Monotonicity of `φ`. -/ monotoneFunctional : IsMonotoneFunctional φ
  /-- Majorization of `dist (Λ f) (Λ g)`. -/ dist_map_le (f g : BoundedMeasurableFun T X) :
    dist (Λ f) (Λ g) ≤ φ (BoundedMeasurableFun.distFun
      (f.compNonexpansive lam homogeneousLipschitz.isNonexpansiveMap)
      (g.compNonexpansive lam homogeneousLipschitz.isNonexpansiveMap))
  /-- Factorization on `u • x`. -/ map_smulConst (u : BoundedMeasurableFun T ℝ) :
    (∀ t : T, 0 ≤ u t) → ∀ x : X, Λ (u.smulConst x) = φ u • lam x

variable {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ} {Λ : BoundedMeasurableFun T X → Y}

/-- For any `(lam, φ)`-operator, `0 ≤ φ 0`. -/
theorem IsLambdaPhiOperator.apply_zero_nonneg (hΛ : IsLambdaPhiOperator lam φ Λ) : 0 ≤ φ 0 := by
  have h0 : BoundedMeasurableFun.distFun
    ((0 : BoundedMeasurableFun T X).compNonexpansive lam hΛ.homogeneousLipschitz.isNonexpansiveMap)
    ((0 : BoundedMeasurableFun T X).compNonexpansive lam hΛ.homogeneousLipschitz.isNonexpansiveMap)
    = 0 := BoundedMeasurableFun.ext fun _ ↦ by simp
  simpa [h0] using hΛ.dist_map_le 0 0

/-- For any `(lam, φ)`-operator and nonnegative `u ∈ B(T, ℝ)`, `0 ≤ φ u`. -/
theorem IsLambdaPhiOperator.apply_nonneg_of_nonneg (hΛ : IsLambdaPhiOperator lam φ Λ)
    {u : BoundedMeasurableFun T ℝ} (hu : ∀ t : T, 0 ≤ u t) : 0 ≤ φ u :=
  hΛ.apply_zero_nonneg.trans (hΛ.monotoneFunctional (fun _ ↦ le_rfl) hu)

theorem IsLambdaPhiOperator.map_zero (hΛ : IsLambdaPhiOperator lam φ Λ) : Λ 0 = 0 := by
  have h0 : (0 : BoundedMeasurableFun T ℝ).smulConst (0 : X) = 0 :=
    BoundedMeasurableFun.ext fun _ ↦ by simp
  rw [← h0, hΛ.map_smulConst 0 (fun _ ↦ le_rfl) 0,
    hΛ.homogeneousLipschitz.isPosHomogeneous.map_zero, smul_zero]

end LambdaPhi

/-! ### 3. Disjoint Voronoi Partition -/

section Voronoi

variable {T : Type*} [PseudoMetricSpace T] {n : ℕ}

/-- Raw closed Voronoi cell `T̃_i = {t : T | ∀ j, dist t (x i) ≤ dist t (x j)}` around `x i`. -/
def voronoiRawCell (x : Fin n → T) (i : Fin n) : Set T :=
  {t : T | ∀ j : Fin n, dist t (x i) ≤ dist t (x j)}

/-- Disjointified Voronoi cell `T_j = T̃_j \ ⋃_{i < j} T̃_i`. -/
def voronoiCell (x : Fin n → T) (j : Fin n) : Set T :=
  voronoiRawCell x j \ ⋃ (i : Fin n) (_ : i < j), voronoiRawCell x i

theorem voronoiRawCell_def (x : Fin n → T) (i : Fin n) :
    voronoiRawCell x i = {t : T | ∀ j : Fin n, dist t (x i) ≤ dist t (x j)} := by rfl

theorem voronoiCell_def (x : Fin n → T) (j : Fin n) :
    voronoiCell x j = voronoiRawCell x j \ ⋃ (i : Fin n) (_ : i < j), voronoiRawCell x i := by rfl

@[simp, grind =] theorem mem_voronoiRawCell_iff {x : Fin n → T} {i : Fin n} {t : T} :
    t ∈ voronoiRawCell x i ↔ ∀ j : Fin n, dist t (x i) ≤ dist t (x j) := by exact Iff.rfl

@[simp, grind =] theorem mem_voronoiCell_iff {x : Fin n → T} {j : Fin n} {t : T} :
    t ∈ voronoiCell x j ↔
      t ∈ voronoiRawCell x j ∧ ∀ i : Fin n, i < j → t ∉ voronoiRawCell x i := by simp [voronoiCell]

/-- Every raw Voronoi cell `T̃_i` is closed. -/
theorem isClosed_voronoiRawCell (x : Fin n → T) (i : Fin n) : IsClosed (voronoiRawCell x i) := by
  rw [show voronoiRawCell x i = ⋂ j : Fin n, {t : T | dist t (x i) ≤ dist t (x j)} by
    ext; simp [voronoiRawCell]]; exact isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Every disjointified Voronoi cell `T_j` is measurable when open sets are measurable. -/
theorem measurableSet_voronoiCell [MeasurableSpace T] [OpensMeasurableSpace T] (x : Fin n → T)
    (j : Fin n) : MeasurableSet (voronoiCell x j) :=
  (isClosed_voronoiRawCell x j).measurableSet.diff <| MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun _ ↦ (isClosed_voronoiRawCell x i).measurableSet

/-- The Voronoi cells `(voronoiCell x j)_{j : Fin n}` are pairwise disjoint. -/
theorem pairwiseDisjoint_voronoiCell (x : Fin n → T) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (voronoiCell x) := by
  intro i _ j _ hij; refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (mem_voronoiCell_iff.mp htj).2 i hlt (mem_voronoiCell_iff.mp hti).1
  · exact (mem_voronoiCell_iff.mp hti).2 j hgt (mem_voronoiCell_iff.mp htj).1

/-- For `n ≥ 1`, the disjointified Voronoi cells cover `T`. -/
theorem iUnion_voronoiCell_eq_univ [NeZero n] (x : Fin n → T) :
    (⋃ j : Fin n, voronoiCell x j) = Set.univ := by
  classical
  ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n ↦ dist t (x i))
      Finset.univ_nonempty with ⟨i₀, _, hi₀⟩
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ t ∈ voronoiRawCell x j
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi₀ j (by simp)⟩⟩
  exact ⟨S.min' hS, mem_voronoiCell_iff.mpr ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun i hi h ↦
    not_le_of_gt hi (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩⟩

/-- For `n ≥ 1`, every point `t : T` belongs to a unique Voronoi cell `voronoiCell x j`. -/
theorem exists_unique_mem_voronoiCell [NeZero n] (x : Fin n → T) (t : T) :
    ∃! j : Fin n, t ∈ voronoiCell x j := by
  have hex : ∃ j : Fin n, t ∈ voronoiCell x j := by
    simpa using (Set.ext_iff.mp (iUnion_voronoiCell_eq_univ x) t).mpr trivial
  rcases hex with ⟨j, hj⟩; exact ⟨j, hj, fun k hk ↦ by_contra fun hkj ↦ Set.disjoint_left.mp
    (pairwiseDisjoint_voronoiCell x (Set.mem_univ k) (Set.mem_univ j) hkj) hk hj⟩

/-- Any point `t ∈ voronoiCell x i` is at least as close to `x i` as to every `x j`. -/
theorem dist_le_of_mem_voronoiCell {x : Fin n → T} {t : T} {i : Fin n} (ht : t ∈ voronoiCell x i)
    (j : Fin n) : dist t (x i) ≤ dist t (x j) := (mem_voronoiCell_iff.mp ht).1 j

/-- On `voronoiCell x i`, `ω (dist (x i) t)` equals `⨅ j, ω (dist (x j) t)`. -/
theorem omega_eq_infi_of_mem_voronoiCell [NeZero n] (ω : ModulusOfContinuity) {x : Fin n → T}
    {t : T} {i : Fin n} (ht : t ∈ voronoiCell x i) :
    ω (dist (x i) t) = ⨅ j : Fin n, ω (dist (x j) t) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  refine le_antisymm (le_ciInf fun j ↦ ω.mono dist_nonneg ?_)
    (ciInf_le (bddBelow_range_omega_dist ω x t) i)
  simpa [dist_comm] using dist_le_of_mem_voronoiCell ht j

end Voronoi

end Papers.arxiv_2508_18747
