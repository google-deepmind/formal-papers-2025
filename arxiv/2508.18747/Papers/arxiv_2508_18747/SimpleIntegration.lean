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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2508_18747.FunctionSpaces
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! # Egorov's Theorem, Simple Function Approximation, and Simple $L$-Space Integration

Egorov's theorem and simple-function approximation on $M(T, X)$, together with the Lebesgue
integral of simple functions on $T \to X$ via a convexifying operator $P$ (`arXiv:2508.18747v1`).

## Main declarations
* `isDistMeasurable_of_tendsto_ae`, `egorov_distMeasurable`, `IsSimpleFunction`,
  `exists_disjoint_partition_of_isSimpleFunction`, `exists_simple_tendsto_ae_of_isDistMeasurable`.
* `simpleLIntegral`, `simpleLIntegral_eq_sum_of_partition`, `simpleLIntegral_linear`,
  `simpleLIntegral_comp_convexifying`, `dist_simpleLIntegral_le`.

## Source correspondence
* Section 2.2:
  `isDistMeasurable_of_tendsto_ae`, `egorov_distMeasurable`, `IsSimpleFunction`,
  `exists_disjoint_partition_of_isSimpleFunction`, `exists_simple_tendsto_ae_of_isDistMeasurable`.
* Section 2.3 (simple integral properties 1–4): `simpleLIntegral`,
  `simpleLIntegral_eq_sum_of_partition`, `simpleLIntegral_linear`,
  `simpleLIntegral_comp_convexifying`, `simpleLIntegral_restrict_union`, `dist_simpleLIntegral_le`.

## Formalization Notes
None.
-/

public section

open Filter TopologicalSpace
open MeasureTheory (Measure IsFiniteMeasure Integrable AEStronglyMeasurable SimpleFunc)
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Egorov's Theorem and Approximation by Simple Functions -/

section Egorov

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [SeparableSpace X]

/-- On a complete measure space `(T, μ)`, any `μ`-a.e. limit of `M(T, X)` maps is in `M(T, X)`. -/
theorem isDistMeasurable_of_tendsto_ae {μ : Measure T} [μ.IsComplete] {fSeq : ℕ → T → X}
    {f : T → X} (hfSeq : ∀ i, IsDistMeasurable (fSeq i))
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun i ↦ fSeq i t) atTop (nhds (f t))) : IsDistMeasurable f := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hsm := fun i ↦ (isDistMeasurable_iff_measurable.mp (hfSeq i)).aestronglyMeasurable (μ := μ)
  exact isDistMeasurable_iff_measurable.mpr ((aemeasurable_iff_measurable (μ := μ)).mp
    (aestronglyMeasurable_of_tendsto_ae atTop hsm hlim).aemeasurable)

/-- Egorov's theorem for `M(T, X)` into separable `X` on a complete finite measure space. -/
theorem egorov_distMeasurable (μ : Measure T) [μ.IsComplete] [IsFiniteMeasure μ]
    {fSeq : ℕ → T → X} {f : T → X} (hfSeq : ∀ i, IsDistMeasurable (fSeq i))
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun i ↦ fSeq i t) atTop (nhds (f t))) :
    IsDistMeasurable f ∧ ∀ ε : ℝ, 0 < ε → ∃ Tε : Set T,
      MeasurableSet Tε ∧ μ (Set.univ \ Tε) < ENNReal.ofReal ε ∧
        μ.real (Set.univ \ Tε) < ε ∧ TendstoUniformlyOn fSeq f atTop Tε := by
  refine ⟨isDistMeasurable_of_tendsto_ae hfSeq hlim, fun ε hε ↦ ?_⟩
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hsm := fun i ↦ (isDistMeasurable_iff_measurable.mp (hfSeq i)).aestronglyMeasurable (μ := μ)
  rcases MeasureTheory.tendstoUniformlyOn_of_ae_tendsto' hsm hlim
    (ENNReal.ofReal_pos.mpr (half_pos hε)) with ⟨B, hBm, hBμ, hunif⟩
  have hdiff : Set.univ \ Bᶜ = B := by ext; simp
  refine ⟨Bᶜ, hBm.compl, ?_, ?_, hunif⟩
  · rw [hdiff]; exact hBμ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  · rw [hdiff, MeasureTheory.measureReal_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBμ
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle; exact hle.trans_lt (half_lt_self hε)

end Egorov

section SimpleFunctions

variable {T X Y : Type*} [MeasurableSpace T]

/-- A map `s : T → X` is simple if its range is finite and every singleton fiber is measurable. -/
def IsSimpleFunction (s : T → X) : Prop := (Set.range s).Finite ∧ ∀ x : X, MeasurableSet (s ⁻¹' {x})

theorem isSimpleFunction_iff {s : T → X} :
    IsSimpleFunction s ↔ (Set.range s).Finite ∧ ∀ x : X, MeasurableSet (s ⁻¹' {x}) := Iff.rfl

/-- Finite range of a simple function `s : T → X` packaged as a `Finset X`. -/
noncomputable def IsSimpleFunction.rangeToFinset {s : T → X} (hs : IsSimpleFunction s) : Finset X :=
  hs.1.toFinset

@[simp, grind =] theorem IsSimpleFunction.mem_rangeToFinset_iff {s : T → X}
    (hs : IsSimpleFunction s) {x : X} : x ∈ hs.rangeToFinset ↔ x ∈ Set.range s :=
  Set.Finite.mem_toFinset hs.1

/-- Convert a simple function `s : T → X` satisfying `IsSimpleFunction s` into a Mathlib
`MeasureTheory.SimpleFunc T X`. -/
def toSimpleFunc {s : T → X} (hs : IsSimpleFunction s) : SimpleFunc T X := ⟨s, hs.2, hs.1⟩

@[simp, grind =] theorem coe_toSimpleFunc {s : T → X} (hs : IsSimpleFunction s) :
    ⇑(toSimpleFunc hs) = s := by rfl

/-- Any Mathlib `MeasureTheory.SimpleFunc T X` satisfies `IsSimpleFunction`. -/
theorem isSimpleFunction_of_simpleFunc (F : SimpleFunc T X) : IsSimpleFunction F :=
  ⟨F.finite_range, F.measurableSet_fiber⟩

@[simp] theorem isSimpleFunction_const (x : X) : IsSimpleFunction (fun _ : T ↦ x) :=
  isSimpleFunction_of_simpleFunc (SimpleFunc.const T x)

/-- Composition of a simple map `s : T → X` with any map `g : X → Y` is simple. -/
theorem IsSimpleFunction.comp (g : X → Y) {s : T → X} (hs : IsSimpleFunction s) :
    IsSimpleFunction (g ∘ s) := isSimpleFunction_of_simpleFunc ((toSimpleFunc hs).map g)

theorem IsSimpleFunction.comp_fun (g : X → Y) {s : T → X} (hs : IsSimpleFunction s) :
    IsSimpleFunction (fun t ↦ g (s t)) := hs.comp g

theorem IsSimpleFunction.pair {s₁ : T → X} {s₂ : T → Y} (hs₁ : IsSimpleFunction s₁)
    (hs₂ : IsSimpleFunction s₂) : IsSimpleFunction (fun t ↦ (s₁ t, s₂ t)) :=
  isSimpleFunction_of_simpleFunc ((toSimpleFunc hs₁).pair (toSimpleFunc hs₂))

/-- Pointwise sum of two simple functions is simple. -/
theorem IsSimpleFunction.add [Add X] {s₁ s₂ : T → X} (hs₁ : IsSimpleFunction s₁)
    (hs₂ : IsSimpleFunction s₂) : IsSimpleFunction (fun t ↦ s₁ t + s₂ t) :=
  isSimpleFunction_of_simpleFunc (toSimpleFunc hs₁ + toSimpleFunc hs₂)

/-- Constant scalar multiple of a simple function is simple. -/
theorem IsSimpleFunction.const_smul {K : Type*} [SMul K X] (c : K) {s : T → X}
    (hs : IsSimpleFunction s) : IsSimpleFunction (fun t ↦ c • s t) :=
  isSimpleFunction_of_simpleFunc (c • toSimpleFunc hs)

/-- Pointwise scalar product of a scalar simple function and a vector simple function is simple. -/
theorem IsSimpleFunction.smul {K : Type*} [SMul K X] {u : T → K} {s : T → X}
    (hu : IsSimpleFunction u) (hs : IsSimpleFunction s) : IsSimpleFunction (fun t ↦ u t • s t) :=
  (hu.pair hs).comp_fun fun p ↦ p.1 • p.2

/-- Indicator `Q.indicator (fun _ ↦ x)` of a measurable set `Q` is a simple function. -/
theorem isSimpleFunction_indicator [Zero X] {Q : Set T} (hQ : MeasurableSet Q) (x : X) :
    IsSimpleFunction (Q.indicator fun _ ↦ x) := by
  classical
  have hpiece : Q.indicator (fun _ ↦ x) =
      ⇑((SimpleFunc.const T x).piecewise Q hQ (SimpleFunc.const T 0)) := by
    ext t; by_cases ht : t ∈ Q <;> simp [SimpleFunc.piecewise_apply, ht]
  exact hpiece ▸ isSimpleFunction_of_simpleFunc _

/-- Representation of any simple map as constant values on a finite disjoint measurable cover. -/
theorem exists_disjoint_partition_of_isSimpleFunction {s : T → X} (hs : IsSimpleFunction s) :
    ∃ (n : ℕ) (A : Fin n → Set T) (v : Fin n → X),
      (∀ i, MeasurableSet (A i)) ∧ Set.PairwiseDisjoint (Set.univ : Set (Fin n)) A ∧
        (⋃ i, A i) = Set.univ ∧ ∀ i, ∀ t ∈ A i, s t = v i := by
  let R := hs.rangeToFinset; let e : Fin R.card ≃ {x // x ∈ R} := R.equivFin.symm
  refine ⟨R.card, fun i ↦ s ⁻¹' {(e i).1}, fun i ↦ (e i).1, fun i ↦ hs.2 _, ?_, ?_, fun _ _ h ↦ h⟩
  · intro i _ j _ hij; exact Set.disjoint_left.mpr fun _ hti htj ↦
      hij (e.injective (Subtype.ext (hti.symm.trans htj)))
  · ext t; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]; exact ⟨e.symm ⟨s t, hs.mem_rangeToFinset_iff.mpr ⟨t, rfl⟩⟩, by simp⟩

/-- Any map taking finitely many values on a measurable cover of `T` is simple. -/
theorem isSimpleFunction_of_disjoint_partition {n : ℕ} {A : Fin n → Set T} {v : Fin n → X}
    {s : T → X} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_cov : (⋃ i, A i) = Set.univ) (hsA : ∀ i, ∀ t ∈ A i, s t = v i) : IsSimpleFunction s := by
  have hcov : ∀ t : T, ∃ i : Fin n, t ∈ A i := fun t ↦ by
    simpa using (Set.ext_iff.mp hA_cov t).mpr trivial
  refine ⟨(Set.finite_range v).subset ?_, fun x ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩; rcases hcov t with ⟨i, hti⟩; exact ⟨i, (hsA i t hti).symm⟩
  · have hpre : s ⁻¹' {x} = ⋃ (i : Fin n) (_ : v i = x), A i := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun hst ↦ let ⟨i, hti⟩ := hcov t; ⟨i, (hsA i t hti).symm.trans hst, hti⟩,
        fun ⟨i, hvi, hti⟩ ↦ (hsA i t hti).trans hvi⟩
    rw [hpre]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hA_meas i

/-- Equivalence between `IsSimpleFunction` and finite disjoint measurable partition form. -/
theorem isSimpleFunction_iff_exists_disjoint_partition {s : T → X} :
    IsSimpleFunction s ↔ ∃ (n : ℕ) (A : Fin n → Set T) (v : Fin n → X),
      (∀ i, MeasurableSet (A i)) ∧ Set.PairwiseDisjoint (Set.univ : Set (Fin n)) A ∧
        (⋃ i, A i) = Set.univ ∧ ∀ i, ∀ t ∈ A i, s t = v i :=
  ⟨exists_disjoint_partition_of_isSimpleFunction,
    fun ⟨_, _, _, hm, _, hc, hsA⟩ ↦ isSimpleFunction_of_disjoint_partition hm hc hsA⟩

/-- Every simple map into a pseudometric space is distance-measurable (`s ∈ M(T, X)`). -/
theorem IsSimpleFunction.isDistMeasurable [PseudoMetricSpace X] {s : T → X}
    (hs : IsSimpleFunction s) : IsDistMeasurable s :=
  isDistMeasurable_iff.mpr fun x ↦ ((toSimpleFunc hs).map fun y ↦ dist y x).measurable

/-- Every simple map into a nonempty pseudometric space is metrically bounded. -/
theorem IsSimpleFunction.isMetricBounded [PseudoMetricSpace X] [Nonempty X] {s : T → X}
    (hs : IsSimpleFunction s) : IsMetricBounded s := by
  rcases ‹Nonempty X› with ⟨x₀⟩; rcases (hs.1.image fun y ↦ dist y x₀).bddAbove with ⟨C, hC⟩
  exact IsMetricBounded.of_dist_le x₀ fun t ↦ hC ⟨s t, ⟨t, rfl⟩, rfl⟩

/-- Pointwise distance between two simple maps is integrable on any finite measure space. -/
theorem integrable_dist_of_isSimpleFunction [PseudoMetricSpace X] (μ : Measure T)
    [IsFiniteMeasure μ] {s₁ s₂ : T → X} (hs₁ : IsSimpleFunction s₁) (hs₂ : IsSimpleFunction s₂) :
    Integrable (fun t ↦ dist (s₁ t) (s₂ t)) μ := by
  let d : SimpleFunc T ℝ := ((toSimpleFunc hs₁).pair (toSimpleFunc hs₂)).map fun p ↦ dist p.1 p.2
  change Integrable ⇑d μ
  rcases (isSimpleFunction_of_simpleFunc d).isMetricBounded.exists_lt 0 with ⟨C, _, hC⟩
  refine Integrable.mono' (MeasureTheory.integrable_const C) d.measurable.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_); simpa [Real.dist_eq] using (hC t).le

end SimpleFunctions

section SimpleApproximation

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [SeparableSpace X] [Nonempty X]

/-- Pointwise approximation of `f ∈ M(T, X)` by simple functions, uniformly bounded if `f` is. -/
theorem exists_simple_tendsto_of_isDistMeasurable {f : T → X} (hf : IsDistMeasurable f) :
    ∃ s : ℕ → T → X, (∀ k, IsSimpleFunction (s k)) ∧
      (∀ t, Tendsto (fun k ↦ s k t) atTop (nhds (f t))) ∧
      (IsMetricBounded f → ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C) := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  rcases ‹Nonempty X› with ⟨x₀⟩; have hfm : Measurable f := isDistMeasurable_iff_measurable.mp hf
  let F : ℕ → SimpleFunc T X := SimpleFunc.approxOn f hfm Set.univ x₀ (Set.mem_univ x₀)
  refine ⟨fun k ↦ ⇑(F k), fun k ↦ isSimpleFunction_of_simpleFunc (F k),
    fun t ↦ SimpleFunc.tendsto_approxOn hfm (Set.mem_univ x₀) (by simp), fun hbdd ↦ ?_⟩
  rcases hbdd.exists_lt x₀ with ⟨C, hC, hfC⟩; refine ⟨2 * C, by positivity, x₀, fun k t ↦ ?_⟩
  have hed := SimpleFunc.edist_approxOn_le hfm (Set.mem_univ x₀) t k
  rw [edist_dist, edist_dist, dist_comm x₀ (f t)] at hed
  linarith [(ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed, dist_triangle (F k t) (f t) x₀,
    hfC t]

/-- Almost-everywhere simple approximation of `f ∈ M(T, X)`, uniformly bounded if `f` is. -/
theorem exists_simple_tendsto_ae_of_isDistMeasurable (μ : Measure T) {f : T → X}
    (hf : IsDistMeasurable f) : ∃ s : ℕ → T → X, (∀ k, IsSimpleFunction (s k)) ∧
      (∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds (f t))) ∧
      (IsMetricBounded f → ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C) := by
  rcases exists_simple_tendsto_of_isDistMeasurable hf with ⟨s, hs, hlim, hbdd⟩
  exact ⟨s, hs, Eventually.of_forall hlim, hbdd⟩

end SimpleApproximation

/-! ### 2. Lebesgue Integral of Simple Functions in $L$-Spaces -/

section ConvexFinsetAux

variable {X : Type*} [AddCommMonoid X] [DistribMulAction ℝ X]

private lemma isConvexElem_finset_sum {ι : Type*} (S : Finset ι) (g : ι → X)
    (hg : ∀ i ∈ S, IsConvexElem (g i)) : IsConvexElem (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact isConvexElem_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]; exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Factoring a sum of nonnegative weights scaling a convex element `y ∈ X^c`. -/
theorem sum_nonneg_smul_of_isConvexElem [IsSemilinearSpace X] {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {y : X} (hy : IsConvexElem y) :
    (∑ i ∈ S, w i) • y = ∑ i ∈ S, w i • y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, isConvexElem_iff.mp hy
      (hw a (Finset.mem_insert_self a S))
      (Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

end ConvexFinsetAux

section SimpleLIntegralDefs

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X]
  (P : ConvexifyingOperator X) (μ : Measure T)

/-- Lebesgue integral `∑ x ∈ range(s), μ.real (s ⁻¹' {x}) • P x` of a simple map `s : T → X`. -/
noncomputable def simpleLIntegral (s : T → X) : X := @dite X (IsSimpleFunction s) (Classical.dec _)
  (fun hs ↦ ∑ x ∈ hs.rangeToFinset, μ.real (s ⁻¹' {x}) • P x) (fun _ ↦ 0)

theorem simpleLIntegral_def (s : T → X) : simpleLIntegral P μ s =
    @dite X (IsSimpleFunction s) (Classical.dec _)
      (fun hs ↦ ∑ x ∈ hs.rangeToFinset, μ.real (s ⁻¹' {x}) • P x) (fun _ ↦ 0) := by rfl

/-- Canonical range-sum formula for `simpleLIntegral` on a simple map `s`. -/
theorem simpleLIntegral_eq_sum {s : T → X} (hs : IsSimpleFunction s) :
    simpleLIntegral P μ s = ∑ x ∈ hs.rangeToFinset, μ.real (s ⁻¹' {x}) • P x := by
  simp only [simpleLIntegral, hs, ↓reduceDIte]

/-- Every value of `simpleLIntegral` is a convex element of `X`. -/
@[simp] theorem isConvexElem_simpleLIntegral (s : T → X) :
    IsConvexElem (simpleLIntegral P μ s) := by
  by_cases hs : IsSimpleFunction s
  · rw [simpleLIntegral_eq_sum P μ hs]
    exact isConvexElem_finset_sum _ _ fun x _ ↦ (P.isConvexElem_apply x).smul _
  · simp [simpleLIntegral, hs]

@[simp, grind =] theorem apply_simpleLIntegral_eq (s : T → X) :
    P (simpleLIntegral P μ s) = simpleLIntegral P μ s :=
  P.apply_eq_self_of_isConvexElem (isConvexElem_simpleLIntegral P μ s)

/-- Additivity of `simpleLIntegral` with respect to sum of finite measures. -/
theorem simpleLIntegral_add_measure (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : T → X} (hs : IsSimpleFunction s) :
    simpleLIntegral P (μ + ν) s = simpleLIntegral P μ s + simpleLIntegral P ν s := by
  rw [simpleLIntegral_eq_sum P (μ + ν) hs, simpleLIntegral_eq_sum P μ hs,
    simpleLIntegral_eq_sum P ν hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.measureReal_add_apply, isConvexElem_iff.mp (P.isConvexElem_apply x)
    MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg]

/-- Disjoint set additivity of `simpleLIntegral` on restricted measures. -/
theorem simpleLIntegral_restrict_union [IsFiniteMeasure μ] {Q₁ Q₂ : Set T} (hdisj : Disjoint Q₁ Q₂)
    (hQ₂ : MeasurableSet Q₂) {s : T → X} (hs : IsSimpleFunction s) :
    simpleLIntegral P (μ.restrict (Q₁ ∪ Q₂)) s =
      simpleLIntegral P (μ.restrict Q₁) s + simpleLIntegral P (μ.restrict Q₂) s := by
  rw [Measure.restrict_union hdisj hQ₂]
  exact simpleLIntegral_add_measure P (μ.restrict Q₁) (μ.restrict Q₂) hs

end SimpleLIntegralDefs

section SimpleLIntegralSemilinear

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X]
  [DistribMulAction ℝ X] [IsSemilinearSpace X]

private lemma simpleLIntegral_eq_sum_of_superset (P : ConvexifyingOperator X) (μ : Measure T)
    {s : T → X} (hs : IsSimpleFunction s) {V : Finset X} (hV : hs.rangeToFinset ⊆ V) :
    simpleLIntegral P μ s = ∑ x ∈ V, μ.real (s ⁻¹' {x}) • P x := by
  rw [simpleLIntegral_eq_sum P μ hs, Finset.sum_subset hV]
  intro x _ hx; rw [hs.mem_rangeToFinset_iff] at hx
  have hpre : s ⁻¹' {x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hx ⟨t, ht⟩
  simp [hpre]

@[simp, grind =] theorem simpleLIntegral_zero_measure (P : ConvexifyingOperator X) (s : T → X) :
    simpleLIntegral P (0 : Measure T) s = 0 := by
  by_cases hs : IsSimpleFunction s <;> simp [simpleLIntegral, hs]

variable (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ]

/-- Partition-independence of `simpleLIntegral` across any finite disjoint measurable cover. -/
theorem simpleLIntegral_eq_sum_of_partition {n : ℕ} {A : Fin n → Set T} {v : Fin n → X} {s : T → X}
    (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) A)
    (hA_cov : (⋃ i, A i) = Set.univ) (hsA : ∀ i, ∀ t ∈ A i, s t = v i) :
    simpleLIntegral P μ s = ∑ i : Fin n, μ.real (A i) • P (v i) := by
  classical
  have hs : IsSimpleFunction s := isSimpleFunction_of_disjoint_partition hA_meas hA_cov hsA
  let V : Finset X := hs.rangeToFinset ∪ Finset.univ.image v
  have hsub : hs.rangeToFinset ⊆ V := Finset.subset_union_left
  rw [simpleLIntegral_eq_sum_of_superset P μ hs hsub]
  have hcov : ∀ t : T, ∃ i : Fin n, t ∈ A i := fun t ↦ by
    simpa using (Set.ext_iff.mp hA_cov t).mpr trivial
  have hterm : ∀ x ∈ V, μ.real (s ⁻¹' {x}) • P x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = x), μ.real (A i) • P (v i) := by
    intro x _
    have hpre : s ⁻¹' {x} = ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = x), A i := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun hst ↦ let ⟨i, hti⟩ := hcov t; ⟨i, (hsA i t hti).symm.trans hst, hti⟩,
        fun ⟨i, hvi, hti⟩ ↦ (hsA i t hti).trans hvi⟩
    have hd : (↑(Finset.univ.filter (fun i : Fin n ↦ v i = x)) : Set (Fin n)).PairwiseDisjoint A :=
      hA_disj.subset (Set.subset_univ _)
    rw [hpre, MeasureTheory.measureReal_biUnion_finset hd (fun i _ ↦ hA_meas i)
      (fun i _ ↦ MeasureTheory.measure_ne_top μ (A i)),
      sum_nonneg_smul_of_isConvexElem _ _ (fun _ _ ↦ MeasureTheory.measureReal_nonneg)
        (P.isConvexElem_apply x)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hterm]; exact Finset.sum_fiberwise_of_maps_to
    (fun i _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))
    fun i ↦ μ.real (A i) • P (v i)

theorem simpleLIntegral_const (x : X) :
    simpleLIntegral P μ (fun _ : T ↦ x) = μ.real Set.univ • P x := by
  have hcov : (⋃ _ : Fin 1, (Set.univ : Set T)) = Set.univ := by ext; simp
  simpa using simpleLIntegral_eq_sum_of_partition P μ (n := 1) (A := fun _ ↦ Set.univ)
    (v := fun _ ↦ x) (s := fun _ ↦ x) (fun _ ↦ MeasurableSet.univ)
    (fun i _ j _ hij ↦ (hij (Subsingleton.elim i j)).elim) hcov (fun _ _ _ ↦ rfl)

/-- Linearity of `simpleLIntegral` over real linear combinations of simple functions. -/
theorem simpleLIntegral_linear (α β : ℝ) {s₁ s₂ : T → X} (hs₁ : IsSimpleFunction s₁)
    (hs₂ : IsSimpleFunction s₂) : simpleLIntegral P μ (α • s₁ + β • s₂) =
      α • simpleLIntegral P μ s₁ + β • simpleLIntegral P μ s₂ := by
  rcases exists_disjoint_partition_of_isSimpleFunction (hs₁.pair hs₂) with
    ⟨n, A, v, hA_meas, hA_disj, hA_cov, hv⟩
  have hv₁ : ∀ i, ∀ t ∈ A i, s₁ t = (v i).1 := fun i t ht ↦ congrArg Prod.fst (hv i t ht)
  have hv₂ : ∀ i, ∀ t ∈ A i, s₂ t = (v i).2 := fun i t ht ↦ congrArg Prod.snd (hv i t ht)
  have hvlin : ∀ i, ∀ t ∈ A i, (α • s₁ + β • s₂) t = α • (v i).1 + β • (v i).2 := fun i t ht ↦ by
    simp [hv₁ i t ht, hv₂ i t ht]
  rw [simpleLIntegral_eq_sum_of_partition P μ hA_meas hA_disj hA_cov hvlin,
    simpleLIntegral_eq_sum_of_partition P μ hA_meas hA_disj hA_cov hv₁,
    simpleLIntegral_eq_sum_of_partition P μ hA_meas hA_disj hA_cov hv₂,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [P.map_linear, smul_add, smul_comm (μ.real (A i)) α, smul_comm (μ.real (A i)) β]

/-- Pre-composing a simple map `s` with `P` preserves `simpleLIntegral`. -/
theorem simpleLIntegral_comp_convexifying {s : T → X} (hs : IsSimpleFunction s) :
    simpleLIntegral P μ (P ∘ s) = simpleLIntegral P μ s := by
  rcases exists_disjoint_partition_of_isSimpleFunction hs with ⟨n, A, v, hA_m, hA_d, hA_c, hv⟩
  have hvP : ∀ i, ∀ t ∈ A i, (P ∘ s) t = P (v i) := fun i t ht ↦ by simp [hv i t ht]
  rw [simpleLIntegral_eq_sum_of_partition P μ hA_m hA_d hA_c hvP,
    simpleLIntegral_eq_sum_of_partition P μ hA_m hA_d hA_c hv]; simp only [P.idem]

end SimpleLIntegralSemilinear

section SimpleLIntegralLSpace

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X]
  [DistribMulAction ℝ X] [IsLSpace X]

/-- Partition sum formula for the Bochner integral of an integrable simple real function. -/
theorem integral_simpleFunc_real_eq_sum_of_partition (μ : Measure T) [IsFiniteMeasure μ]
    (d : SimpleFunc T ℝ) (hd_int : Integrable d μ) {n : ℕ} {A : Fin n → Set T} {v : Fin n → ℝ}
    (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) A)
    (hA_cov : (⋃ i, A i) = Set.univ) (hvd : ∀ i, ∀ t ∈ A i, (d : T → ℝ) t = v i) :
    (∫ t, d t ∂μ) = ∑ i : Fin n, μ.real (A i) * v i := by
  have hsum := SimpleFunc.integral_eq_sum d hd_int
  have hpart := simpleLIntegral_eq_sum_of_partition (ConvexifyingOperator.id ℝ) μ hA_meas hA_disj
    hA_cov hvd
  have hR : (isSimpleFunction_of_simpleFunc d).rangeToFinset = d.range :=
    Finset.ext fun x ↦ by simp [IsSimpleFunction.mem_rangeToFinset_iff, SimpleFunc.mem_range]
  have heq : simpleLIntegral (ConvexifyingOperator.id ℝ) μ d =
      ∑ x ∈ d.range, μ.real (d ⁻¹' {x}) • x := by
    rw [simpleLIntegral_eq_sum (ConvexifyingOperator.id ℝ) μ (isSimpleFunction_of_simpleFunc d), hR]
    simp [ConvexifyingOperator.id_apply]
  exact hsum.trans (heq.symm.trans (by simpa using hpart))

/-- Distance between `simpleLIntegral`s of two simple maps is bounded by `∫ dist(s₁, s₂) dμ`. -/
theorem dist_simpleLIntegral_le (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ]
    {s₁ s₂ : T → X} (hs₁ : IsSimpleFunction s₁) (hs₂ : IsSimpleFunction s₂) :
    dist (simpleLIntegral P μ s₁) (simpleLIntegral P μ s₂) ≤ ∫ t, dist (s₁ t) (s₂ t) ∂μ := by
  rcases exists_disjoint_partition_of_isSimpleFunction (hs₁.pair hs₂) with
    ⟨n, A, v, hA_meas, hA_disj, hA_cov, hv⟩
  have hv₁ : ∀ i, ∀ t ∈ A i, s₁ t = (v i).1 := fun i t ht ↦ congrArg Prod.fst (hv i t ht)
  have hv₂ : ∀ i, ∀ t ∈ A i, s₂ t = (v i).2 := fun i t ht ↦ congrArg Prod.snd (hv i t ht)
  let d : SimpleFunc T ℝ := ((toSimpleFunc hs₁).pair (toSimpleFunc hs₂)).map fun p ↦ dist p.1 p.2
  have hvd : ∀ i, ∀ t ∈ A i, (d : T → ℝ) t = dist (v i).1 (v i).2 := fun i t ht ↦ by
    change dist (s₁ t) (s₂ t) = dist (v i).1 (v i).2; rw [hv₁ i t ht, hv₂ i t ht]
  have hint : (∫ t, dist (s₁ t) (s₂ t) ∂μ) = ∑ i : Fin n, μ.real (A i) * dist (v i).1 (v i).2 :=
    integral_simpleFunc_real_eq_sum_of_partition μ d
      (integrable_dist_of_isSimpleFunction μ hs₁ hs₂) hA_meas hA_disj hA_cov hvd
  rw [simpleLIntegral_eq_sum_of_partition P μ hA_meas hA_disj hA_cov hv₁,
    simpleLIntegral_eq_sum_of_partition P μ hA_meas hA_disj hA_cov hv₂, hint]
  refine (dist_sum_sum_le Finset.univ _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [IsLSpace.dist_smul_eq, abs_of_nonneg MeasureTheory.measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (P.dist_apply_le _ _) MeasureTheory.measureReal_nonneg

/-- On a Banach space `E`, `simpleLIntegral (id E) μ s` equals the Bochner integral
`∫ t, s t ∂μ` for any integrable simple function `s`. -/
theorem simpleLIntegral_id_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure T) {s : T → E} (hs : IsSimpleFunction s)
    (hint : Integrable (toSimpleFunc hs) μ) :
    simpleLIntegral (ConvexifyingOperator.id E) μ s = ∫ t, s t ∂μ := by
  have hR : hs.rangeToFinset = (toSimpleFunc hs).range :=
    Finset.ext fun x ↦ by simp [IsSimpleFunction.mem_rangeToFinset_iff, SimpleFunc.mem_range]
  have h1 := simpleLIntegral_eq_sum (ConvexifyingOperator.id E) μ hs
  simp only [ConvexifyingOperator.id_apply, hR] at h1
  have h2 := SimpleFunc.integral_eq_sum (toSimpleFunc hs) hint
  simp only [coe_toSimpleFunc] at h2
  exact h1.trans h2.symm

end SimpleLIntegralLSpace

end Papers.arxiv_2508_18747
