module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujun Huang, Marius Furter, Gioele Zardini,
   "On Composable and Parametric Uncertainty in Systems Co-Design", arXiv:2504.02766 (v2),
   https://arxiv.org/abs/2504.02766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.DesignProblem
public import PaperLib.Order.UpperLower.UpperSetSigma

/-!
# Distributional Framework for Uncertainty in Co-Design (`arXiv:2504.02766v2`, Section 3.1)

This module formalizes Section 3.1 (`chapters/uncertain_dp.tex:16-65`) and the corresponding proofs
in Appendix (`chapters/appendix.tex:7-21`) of
*On Composable and Parametric Uncertainty in Systems Co-Design* (`arXiv:2504.02766v2`):
- **Probability distributions on posets**: `PosetDist P` as
  probability measures on `(P, upperSet P)`.
- **Dirac inclusion and pushforward lifting**:
  `posetDiracInclusion` (`P ↪ PosetDist P`) and `distPushforward` (`D(f)`).
- **Measurability of DP composition operations**:
  unconditional measurability of `trace` on `upperSet`, unconditional measurability of binary
  `series`, `parallel`, `⊔`, and `⊓` with respect to `upperSet (DP₁ × DP₂)`, and
  product-$\sigma$-algebra measurability (`upperSet DP₁ ⊗ upperSet DP₂`) under
  product-$\sigma$-algebra coincidence (in particular whenever the design-problem spaces themselves
  are countable, e.g., when the underlying posets are finite).
- **Lifting composition operations to distributions**:
  unconditional `distDPTrace` and joint-distribution pushforward `distDPJointBinary` on
  `PosetDist (DP₁ × DP₂)`, and independent-product operations `distDPSeries`, `distDPParallel`,
  `distDPUnion`, `distDPInter` under product-$\sigma$-algebra coincidence (together with
  countable design-problem / finite-poset specializations `*Countable`).

## Main declarations

- `Papers.arxiv_2504_02766.PosetDist`
- `Papers.arxiv_2504_02766.posetDiracInclusion`,
  `Papers.arxiv_2504_02766.distPushforward`
- `Papers.arxiv_2504_02766.dp_trace_measurable`,
  `Papers.arxiv_2504_02766.dp_series_measurable_upperSetProd`,
  `Papers.arxiv_2504_02766.dp_parallel_measurable_upperSetProd`,
  `Papers.arxiv_2504_02766.dp_union_measurable_upperSetProd`,
  `Papers.arxiv_2504_02766.dp_inter_measurable_upperSetProd`,
  `Papers.arxiv_2504_02766.dp_series_measurable_prod`,
  `Papers.arxiv_2504_02766.dp_parallel_measurable_prod`,
  `Papers.arxiv_2504_02766.dp_union_measurable_prod`,
  `Papers.arxiv_2504_02766.dp_inter_measurable_prod`
- `Papers.arxiv_2504_02766.distDPTrace`,
  `Papers.arxiv_2504_02766.distDPJointBinary`,
  `Papers.arxiv_2504_02766.distDPProdBinary`,
  `Papers.arxiv_2504_02766.distDPSeries`,
  `Papers.arxiv_2504_02766.distDPParallel`,
  `Papers.arxiv_2504_02766.distDPUnion`,
  `Papers.arxiv_2504_02766.distDPInter`

## Source correspondence

Compiled source `chapters/uncertain_dp.tex` and
`chapters/appendix.tex` (`arXiv:2504.02766v2`):
- Definition 14 (`uncertain_dp.tex:22-25`): `PosetDist`.
- Lemma 2 (`uncertain_dp.tex:29-39`, `appendix.tex:7-9`):
  `posetDiracInclusion`, `posetDiracInclusion_apply`, `posetDiracInclusion_injective`,
  `distPushforward`, `distPushforward_apply`, `distPushforward_dirac`, `distPushforward_comp`.
- Lemma 3 (`uncertain_dp.tex:47-49`, `appendix.tex:11-16`):
  `dp_trace_measurable`, `dp_series_measurable_upperSetProd`,
  `dp_parallel_measurable_upperSetProd`, `dp_union_measurable_upperSetProd`,
  `dp_inter_measurable_upperSetProd`, `dp_series_measurable_prod`, `dp_parallel_measurable_prod`,
  `dp_union_measurable_prod`, `dp_inter_measurable_prod`, and countable-DP specializations.
- Proposition 4 (`uncertain_dp.tex:51-61`,
  `appendix.tex:18-21`): `distDPTrace`, `distDPJointBinary`, `distDPProdBinary`, `distDPSeries`,
  `distDPParallel`, `distDPUnion`, `distDPInter`, countable-DP specializations, and Dirac
  compatibility lemmas.
-/

public section

namespace Papers.arxiv_2504_02766

open MeasureTheory MeasurableSpace Order ProbabilityTheory Set

/-- Probability distributions on a poset `P` equipped with its upper-set $\sigma$-algebra
`upperSet P` (Definition 14, `uncertain_dp.tex:22-25`). -/
abbrev PosetDist (P : Type*) [PartialOrder P] :=
  @ProbabilityMeasure P (upperSet P)

section InclusionAndPushforward

/-- Canonical Dirac embedding `P ↪ PosetDist P` (Lemma 2,
`uncertain_dp.tex:30-37`). -/
@[expose]
noncomputable def posetDiracInclusion (P : Type*) [PartialOrder P] : P ↪ PosetDist P where
  toFun := upperSetDirac
  inj' := upperSetDirac_injective P

theorem posetDiracInclusion_def (P : Type*) [PartialOrder P] (x : P) :
    posetDiracInclusion P x = upperSetDirac x :=
  rfl

@[simp]
theorem posetDiracInclusion_apply {P : Type*} [PartialOrder P] (x : P)
    {s : Set P} (hs : MeasurableSet[upperSet P] s) :
    ((posetDiracInclusion P x : @Measure P (upperSet P)) s) =
      s.indicator (fun _ ↦ (1 : ENNReal)) x :=
  upperSetDirac_apply x hs

/-- Value of `posetDiracInclusion` on measurable sets containing `x` (`uncertain_dp.tex:34`). -/
theorem posetDiracInclusion_apply_of_mem {P : Type*} [PartialOrder P] (x : P)
    {s : Set P} (hs : MeasurableSet[upperSet P] s) (hx : x ∈ s) :
    ((posetDiracInclusion P x : @Measure P (upperSet P)) s) = 1 := by
  rw [posetDiracInclusion_apply x hs, indicator_of_mem hx]

/-- Value of `posetDiracInclusion` on measurable sets not containing `x` (`uncertain_dp.tex:35`). -/
theorem posetDiracInclusion_apply_of_notMem {P : Type*} [PartialOrder P] (x : P)
    {s : Set P} (hs : MeasurableSet[upperSet P] s) (hx : x ∉ s) :
    ((posetDiracInclusion P x : @Measure P (upperSet P)) s) = 0 := by
  rw [posetDiracInclusion_apply x hs, indicator_of_notMem hx]

theorem posetDiracInclusion_injective (P : Type*) [PartialOrder P] :
    Function.Injective (posetDiracInclusion P) :=
  (posetDiracInclusion P).injective

/-- Functorial pushforward `D(f) : PosetDist P → PosetDist Q` along an upper-set measurable
map `f : P → Q` (Lemma 2, `uncertain_dp.tex:38-39`). -/
@[expose]
noncomputable def distPushforward {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : @Measurable P Q (upperSet P) (upperSet Q) f) :
    PosetDist P → PosetDist Q :=
  upperSetPushforward f hf

theorem distPushforward_def {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : @Measurable P Q (upperSet P) (upperSet Q) f) (μ : PosetDist P) :
    distPushforward f hf μ = upperSetPushforward f hf μ :=
  rfl

@[simp]
theorem distPushforward_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : @Measurable P Q (upperSet P) (upperSet Q) f)
    (μ : PosetDist P) {s : Set Q} (hs : MeasurableSet[upperSet Q] s) :
    ((distPushforward f hf μ : @Measure Q (upperSet Q)) s) =
      (μ : @Measure P (upperSet P)) (f ⁻¹' s) :=
  upperSetPushforward_apply f hf μ hs

@[simp]
theorem distPushforward_dirac {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : @Measurable P Q (upperSet P) (upperSet Q) f) (x : P) :
    distPushforward f hf (posetDiracInclusion P x) = posetDiracInclusion Q (f x) :=
  upperSetPushforward_dirac f hf x

@[simp]
theorem distPushforward_comp {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (g : Q → R) (hg : @Measurable Q R (upperSet Q) (upperSet R) g)
    (f : P → Q) (hf : @Measurable P Q (upperSet P) (upperSet Q) f)
    (μ : PosetDist P) :
    distPushforward g hg (distPushforward f hf μ) =
      distPushforward (g ∘ f) (hg.comp hf) μ :=
  upperSetPushforward_comp g hg f hf μ

end InclusionAndPushforward

section MeasurableOperations

variable {F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Finite posets induce finite (hence countable) spaces of design problems. -/
scoped instance instFiniteDesignProblem [Finite F] [Finite R] : Finite (DesignProblem F R) :=
  Finite.of_injective (fun dp : DesignProblem F R ↦ (dp : Set (F × R))) SetLike.coe_injective

/-- Feedback/trace is unconditionally measurable with respect to `upperSet`
(Lemma 3, `uncertain_dp.tex:47-49`, `appendix.tex:14-16`). -/
theorem dp_trace_measurable :
    @Measurable (DesignProblem (P × R) (Q × R)) (DesignProblem P Q)
      (upperSet _) (upperSet _) DesignProblem.trace :=
  Monotone.measurable_upperSet (f := DesignProblem.trace) fun _ _ h ↦
    DesignProblem.trace_mono h

/-- Series composition is measurable with respect to `upperSet` on the product poset
`DesignProblem P Q × DesignProblem Q R` (Lemma 3,
`appendix.tex:15-16`). -/
theorem dp_series_measurable_upperSetProd :
    @Measurable (DesignProblem P Q × DesignProblem Q R) (DesignProblem P R)
      (upperSet _) (upperSet _) (fun p ↦ p.1.series p.2) :=
  Monotone.measurable_upperSet (f := fun p : DesignProblem P Q × DesignProblem Q R ↦
    p.1.series p.2) fun _ _ h ↦ DesignProblem.series_mono h.1 h.2

/-- Parallel composition is measurable with respect to `upperSet` on the product poset
(Lemma 3, `appendix.tex:15-16`). -/
theorem dp_parallel_measurable_upperSetProd :
    @Measurable (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂)
      (DesignProblem (P₁ × P₂) (Q₁ × Q₂))
      (upperSet _) (upperSet _) (fun p ↦ p.1.parallel p.2) :=
  Monotone.measurable_upperSet (f := fun p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ ↦
    p.1.parallel p.2) fun _ _ h ↦ DesignProblem.parallel_mono h.1 h.2

/-- Binary union (`⊔`) is measurable with respect to `upperSet` on the product poset
(Lemma 3, `appendix.tex:15-16`). -/
theorem dp_union_measurable_upperSetProd :
    @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
      (upperSet _) (upperSet _) (fun p ↦ p.1 ⊔ p.2) :=
  Monotone.measurable_upperSet (f := fun p : DesignProblem F R × DesignProblem F R ↦ p.1 ⊔ p.2)
    fun _ _ h ↦ sup_le_sup h.1 h.2

/-- Binary intersection (`⊓`) is measurable with respect to `upperSet` on the product poset
(Lemma 3, `appendix.tex:15-16`). -/
theorem dp_inter_measurable_upperSetProd :
    @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
      (upperSet _) (upperSet _) (fun p ↦ p.1 ⊓ p.2) :=
  Monotone.measurable_upperSet (f := fun p : DesignProblem F R × DesignProblem F R ↦ p.1 ⊓ p.2)
    fun _ _ h ↦ inf_le_inf h.1 h.2

/-- Series composition is measurable with respect to the product $\sigma$-algebra
`upperSet (DesignProblem P Q) ⊗ upperSet (DesignProblem Q R)` whenever the product $\sigma$-algebra
coincides with `upperSet (DesignProblem P Q × DesignProblem Q R)`. -/
theorem dp_series_measurable_prod
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R))) :
    @Measurable (DesignProblem P Q × DesignProblem Q R) (DesignProblem P R)
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
      (upperSet _) (fun p ↦ p.1.series p.2) :=
  hprod ▸ dp_series_measurable_upperSetProd

/-- Parallel composition is measurable with respect to the product $\sigma$-algebra whenever the
product $\sigma$-algebra coincides with `upperSet` of the product poset. -/
theorem dp_parallel_measurable_prod
    (hprod : upperSet (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂))) :
    @Measurable (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂)
      (DesignProblem (P₁ × P₂) (Q₁ × Q₂))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂)))
      (upperSet _) (fun p ↦ p.1.parallel p.2) :=
  hprod ▸ dp_parallel_measurable_upperSetProd

/-- Union (`⊔`) is measurable with respect to the product $\sigma$-algebra whenever the product
$\sigma$-algebra coincides with `upperSet` of the product poset. -/
theorem dp_union_measurable_prod
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R))) :
    @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
      (upperSet _) (fun p ↦ p.1 ⊔ p.2) :=
  hprod ▸ dp_union_measurable_upperSetProd

/-- Intersection (`⊓`) is measurable with respect to the product $\sigma$-algebra whenever the
product $\sigma$-algebra coincides with `upperSet` of the product poset. -/
theorem dp_inter_measurable_prod
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R))) :
    @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
      (upperSet _) (fun p ↦ p.1 ⊓ p.2) :=
  hprod ▸ dp_inter_measurable_upperSetProd

/-- For countable (in particular finite) design-problem spaces, all four binary operations are
automatically product-measurable. -/
theorem dp_series_measurable_prod_of_countable
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)] :
    @Measurable (DesignProblem P Q × DesignProblem Q R) (DesignProblem P R)
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
      (upperSet _) (fun p ↦ p.1.series p.2) :=
  dp_series_measurable_prod
    (upperSet_prod_eq_prod_upperSet_of_countable (DesignProblem P Q) (DesignProblem Q R))

theorem dp_parallel_measurable_prod_of_countable
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)] :
    @Measurable (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂)
      (DesignProblem (P₁ × P₂) (Q₁ × Q₂))
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂)))
      (upperSet _) (fun p ↦ p.1.parallel p.2) :=
  dp_parallel_measurable_prod
    (upperSet_prod_eq_prod_upperSet_of_countable (DesignProblem P₁ Q₁) (DesignProblem P₂ Q₂))

theorem dp_union_measurable_prod_of_countable [Countable (DesignProblem F R)] :
    @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
      (upperSet _) (fun p ↦ p.1 ⊔ p.2) :=
  dp_union_measurable_prod
    (upperSet_prod_eq_prod_upperSet_of_countable (DesignProblem F R) (DesignProblem F R))

theorem dp_inter_measurable_prod_of_countable [Countable (DesignProblem F R)] :
    @Measurable (DesignProblem F R × DesignProblem F R) (DesignProblem F R)
      (@Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
      (upperSet _) (fun p ↦ p.1 ⊓ p.2) :=
  dp_inter_measurable_prod
    (upperSet_prod_eq_prod_upperSet_of_countable (DesignProblem F R) (DesignProblem F R))

end MeasurableOperations

section DistributionalLifting

variable {F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Unconditional lifted feedback/trace on distributions of design problems
(Proposition 4, `uncertain_dp.tex:56`). -/
@[expose]
noncomputable def distDPTrace (μ : PosetDist (DesignProblem (P × R) (Q × R))) :
    PosetDist (DesignProblem P Q) :=
  distPushforward DesignProblem.trace dp_trace_measurable μ

theorem distDPTrace_def (μ : PosetDist (DesignProblem (P × R) (Q × R))) :
    distDPTrace μ = distPushforward DesignProblem.trace dp_trace_measurable μ :=
  rfl

@[simp]
theorem distDPTrace_apply (μ : PosetDist (DesignProblem (P × R) (Q × R)))
    {Y : Set (DesignProblem P Q)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPTrace μ : @Measure (DesignProblem P Q) (upperSet _)) Y) =
      (μ : @Measure (DesignProblem (P × R) (Q × R)) (upperSet _))
        { dp | dp.trace ∈ Y } :=
  distPushforward_apply DesignProblem.trace dp_trace_measurable μ hY

@[simp]
theorem distDPTrace_dirac (dp : DesignProblem (P × R) (Q × R)) :
    distDPTrace (posetDiracInclusion _ dp) = posetDiracInclusion _ dp.trace :=
  distPushforward_dirac DesignProblem.trace dp_trace_measurable dp

/-- Unconditional lifting of an upper-set measurable binary operation to joint distributions on
`upperSet (DP₁ × DP₂)`. -/
@[expose]
noncomputable def distDPJointBinary
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃ (upperSet _) (upperSet _) op)
    (π : PosetDist (DP₁ × DP₂)) :
    PosetDist DP₃ :=
  distPushforward op hop π

@[simp]
theorem distDPJointBinary_apply
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃ (upperSet _) (upperSet _) op)
    (π : PosetDist (DP₁ × DP₂))
    {Y : Set DP₃} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPJointBinary op hop π : @Measure DP₃ (upperSet _)) Y) =
      (π : @Measure (DP₁ × DP₂) (upperSet _)) (op ⁻¹' Y) :=
  distPushforward_apply op hop π hY

/-- Lifting a product-measurable binary operation `op : DP₁ × DP₂ → DP₃` to independent
distributions `μ` and `ν` via their product measure `μ × ν`
(Proposition 4, `uncertain_dp.tex:55`). -/
@[expose]
noncomputable def distDPProdBinary
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (_hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (μ : PosetDist DP₁) (ν : PosetDist DP₂) :
    PosetDist DP₃ :=
  let mProd : MeasurableSpace (DP₁ × DP₂) :=
    @Prod.instMeasurableSpace DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
  let pMeas : @ProbabilityMeasure (DP₁ × DP₂) mProd :=
    ⟨@Measure.prod DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
      (μ : @Measure DP₁ (upperSet DP₁)) (ν : @Measure DP₂ (upperSet DP₂)),
      @Measure.prod.instIsProbabilityMeasure DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
        (μ : @Measure DP₁ (upperSet DP₁)) (ν : @Measure DP₂ (upperSet DP₂)) μ.prop ν.prop⟩
  @ProbabilityMeasure.map (DP₁ × DP₂) DP₃ mProd (upperSet DP₃) pMeas op

@[simp]
theorem distDPProdBinary_apply
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (μ : PosetDist DP₁) (ν : PosetDist DP₂)
    {Y : Set DP₃} (hY : MeasurableSet[upperSet DP₃] Y) :
    ((distDPProdBinary op hop μ ν : @Measure DP₃ (upperSet DP₃)) Y) =
      (@Measure.prod DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
        (μ : @Measure DP₁ (upperSet DP₁)) (ν : @Measure DP₂ (upperSet DP₂))) (op ⁻¹' Y) :=
  @Measure.map_apply (DP₁ × DP₂) DP₃
    (@Prod.instMeasurableSpace DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃)
    (@Measure.prod DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
      (μ : @Measure DP₁ (upperSet DP₁)) (ν : @Measure DP₂ (upperSet DP₂)))
    op hop Y hY

@[simp]
theorem distDPProdBinary_dirac
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (x : DP₁) (y : DP₂) :
    distDPProdBinary op hop (posetDiracInclusion DP₁ x) (posetDiracInclusion DP₂ y) =
      posetDiracInclusion DP₃ (op (x, y)) := by
  refine Subtype.ext (@Measure.ext DP₃ (upperSet DP₃) _ _ fun Y hY ↦ ?_)
  change ((distDPProdBinary op hop (posetDiracInclusion DP₁ x)
    (posetDiracInclusion DP₂ y) : @Measure DP₃ (upperSet DP₃)) Y) =
    ((posetDiracInclusion DP₃ (op (x, y)) : @Measure DP₃ (upperSet DP₃)) Y)
  rw [distDPProdBinary_apply op hop _ _ hY]
  have hdirac : (@Measure.prod DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
      (posetDiracInclusion DP₁ x : @Measure DP₁ (upperSet DP₁))
      (posetDiracInclusion DP₂ y : @Measure DP₂ (upperSet DP₂))) =
      @Measure.dirac (DP₁ × DP₂)
        (@Prod.instMeasurableSpace DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)) (x, y) :=
    @Measure.dirac_prod_dirac DP₁ DP₂ (upperSet DP₁) (upperSet DP₂) x y
  rw [hdirac, @Measure.dirac_apply' (DP₁ × DP₂)
    (@Prod.instMeasurableSpace DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)) (op ⁻¹' Y) (x, y) (hop hY),
    posetDiracInclusion_apply (op (x, y)) hY]
  rfl

/-- Lifted series composition on independent distributions of design problems under product
$\sigma$-algebra coincidence (Proposition 4, `uncertain_dp.tex:55`). -/
@[expose]
noncomputable def distDPSeries
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
    (μ : PosetDist (DesignProblem P Q)) (ν : PosetDist (DesignProblem Q R)) :
    PosetDist (DesignProblem P R) :=
  distDPProdBinary (fun p ↦ p.1.series p.2) (dp_series_measurable_prod hprod) μ ν

@[simp]
theorem distDPSeries_apply
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
    (μ : PosetDist (DesignProblem P Q)) (ν : PosetDist (DesignProblem Q R))
    {Y : Set (DesignProblem P R)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPSeries hprod μ ν : @Measure (DesignProblem P R) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem P Q) (DesignProblem Q R)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem P Q) (upperSet _))
        (ν : @Measure (DesignProblem Q R) (upperSet _)))
        { p : DesignProblem P Q × DesignProblem Q R | p.1.series p.2 ∈ Y } :=
  distDPProdBinary_apply (fun p : DesignProblem P Q × DesignProblem Q R ↦ p.1.series p.2)
    (dp_series_measurable_prod hprod) μ ν hY

/-- Lifted parallel composition on independent distributions of design problems under product
$\sigma$-algebra coincidence (Proposition 4, `uncertain_dp.tex:55`). -/
@[expose]
noncomputable def distDPParallel
    (hprod : upperSet (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂)))
    (μ : PosetDist (DesignProblem P₁ Q₁)) (ν : PosetDist (DesignProblem P₂ Q₂)) :
    PosetDist (DesignProblem (P₁ × P₂) (Q₁ × Q₂)) :=
  distDPProdBinary (fun p ↦ p.1.parallel p.2) (dp_parallel_measurable_prod hprod) μ ν

@[simp]
theorem distDPParallel_apply
    (hprod : upperSet (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂)))
    (μ : PosetDist (DesignProblem P₁ Q₁)) (ν : PosetDist (DesignProblem P₂ Q₂))
    {Y : Set (DesignProblem (P₁ × P₂) (Q₁ × Q₂))} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPParallel hprod μ ν : @Measure (DesignProblem (P₁ × P₂) (Q₁ × Q₂)) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem P₁ Q₁) (DesignProblem P₂ Q₂)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem P₁ Q₁) (upperSet _))
        (ν : @Measure (DesignProblem P₂ Q₂) (upperSet _)))
        { p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ | p.1.parallel p.2 ∈ Y } :=
  distDPProdBinary_apply (fun p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ ↦ p.1.parallel p.2)
    (dp_parallel_measurable_prod hprod) μ ν hY

/-- Lifted union (`⊔`) on independent distributions of design problems under product
$\sigma$-algebra coincidence (Proposition 4, `uncertain_dp.tex:55`). -/
@[expose]
noncomputable def distDPUnion
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (μ ν : PosetDist (DesignProblem F R)) :
    PosetDist (DesignProblem F R) :=
  distDPProdBinary (fun p ↦ p.1 ⊔ p.2) (dp_union_measurable_prod hprod) μ ν

@[simp]
theorem distDPUnion_apply
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (μ ν : PosetDist (DesignProblem F R))
    {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPUnion hprod μ ν : @Measure (DesignProblem F R) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem F R) (upperSet _))
        (ν : @Measure (DesignProblem F R) (upperSet _)))
        { p : DesignProblem F R × DesignProblem F R | p.1 ⊔ p.2 ∈ Y } :=
  distDPProdBinary_apply (fun p ↦ p.1 ⊔ p.2) (dp_union_measurable_prod hprod) μ ν hY

/-- Lifted intersection (`⊓`) on independent distributions of design problems under product
$\sigma$-algebra coincidence (Proposition 4, `uncertain_dp.tex:55`). -/
@[expose]
noncomputable def distDPInter
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (μ ν : PosetDist (DesignProblem F R)) :
    PosetDist (DesignProblem F R) :=
  distDPProdBinary (fun p ↦ p.1 ⊓ p.2) (dp_inter_measurable_prod hprod) μ ν

@[simp]
theorem distDPInter_apply
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (μ ν : PosetDist (DesignProblem F R))
    {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPInter hprod μ ν : @Measure (DesignProblem F R) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem F R) (upperSet _))
        (ν : @Measure (DesignProblem F R) (upperSet _)))
        { p : DesignProblem F R × DesignProblem F R | p.1 ⊓ p.2 ∈ Y } :=
  distDPProdBinary_apply (fun p ↦ p.1 ⊓ p.2) (dp_inter_measurable_prod hprod) μ ν hY

/-- Countable-DP specialization of `distDPSeries`. -/
@[expose]
noncomputable def distDPSeriesCountable
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
    (μ : PosetDist (DesignProblem P Q)) (ν : PosetDist (DesignProblem Q R)) :
    PosetDist (DesignProblem P R) :=
  distDPSeries (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν

theorem distDPSeriesCountable_def
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
    (μ : PosetDist (DesignProblem P Q)) (ν : PosetDist (DesignProblem Q R)) :
    distDPSeriesCountable μ ν =
      distDPSeries (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν :=
  rfl

@[simp]
theorem distDPSeriesCountable_apply
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
    (μ : PosetDist (DesignProblem P Q)) (ν : PosetDist (DesignProblem Q R))
    {Y : Set (DesignProblem P R)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPSeriesCountable μ ν : @Measure (DesignProblem P R) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem P Q) (DesignProblem Q R)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem P Q) (upperSet _))
        (ν : @Measure (DesignProblem Q R) (upperSet _)))
        { p : DesignProblem P Q × DesignProblem Q R | p.1.series p.2 ∈ Y } :=
  distDPSeries_apply (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν hY

/-- Countable-DP specialization of `distDPParallel`. -/
@[expose]
noncomputable def distDPParallelCountable
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)]
    (μ : PosetDist (DesignProblem P₁ Q₁)) (ν : PosetDist (DesignProblem P₂ Q₂)) :
    PosetDist (DesignProblem (P₁ × P₂) (Q₁ × Q₂)) :=
  distDPParallel (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν

theorem distDPParallelCountable_def
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)]
    (μ : PosetDist (DesignProblem P₁ Q₁)) (ν : PosetDist (DesignProblem P₂ Q₂)) :
    distDPParallelCountable μ ν =
      distDPParallel (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν :=
  rfl

@[simp]
theorem distDPParallelCountable_apply
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)]
    (μ : PosetDist (DesignProblem P₁ Q₁)) (ν : PosetDist (DesignProblem P₂ Q₂))
    {Y : Set (DesignProblem (P₁ × P₂) (Q₁ × Q₂))} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPParallelCountable μ ν :
        @Measure (DesignProblem (P₁ × P₂) (Q₁ × Q₂)) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem P₁ Q₁) (DesignProblem P₂ Q₂)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem P₁ Q₁) (upperSet _))
        (ν : @Measure (DesignProblem P₂ Q₂) (upperSet _)))
        { p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ | p.1.parallel p.2 ∈ Y } :=
  distDPParallel_apply (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν hY

/-- Countable-DP specialization of `distDPUnion`. -/
@[expose]
noncomputable def distDPUnionCountable
    [Countable (DesignProblem F R)]
    (μ ν : PosetDist (DesignProblem F R)) :
    PosetDist (DesignProblem F R) :=
  distDPUnion (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν

theorem distDPUnionCountable_def
    [Countable (DesignProblem F R)]
    (μ ν : PosetDist (DesignProblem F R)) :
    distDPUnionCountable μ ν =
      distDPUnion (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν :=
  rfl

@[simp]
theorem distDPUnionCountable_apply
    [Countable (DesignProblem F R)]
    (μ ν : PosetDist (DesignProblem F R))
    {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPUnionCountable μ ν : @Measure (DesignProblem F R) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem F R) (upperSet _))
        (ν : @Measure (DesignProblem F R) (upperSet _)))
        { p : DesignProblem F R × DesignProblem F R | p.1 ⊔ p.2 ∈ Y } :=
  distDPUnion_apply (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν hY

/-- Countable-DP specialization of `distDPInter`. -/
@[expose]
noncomputable def distDPInterCountable
    [Countable (DesignProblem F R)]
    (μ ν : PosetDist (DesignProblem F R)) :
    PosetDist (DesignProblem F R) :=
  distDPInter (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν

theorem distDPInterCountable_def
    [Countable (DesignProblem F R)]
    (μ ν : PosetDist (DesignProblem F R)) :
    distDPInterCountable μ ν =
      distDPInter (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν :=
  rfl

@[simp]
theorem distDPInterCountable_apply
    [Countable (DesignProblem F R)]
    (μ ν : PosetDist (DesignProblem F R))
    {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    ((distDPInterCountable μ ν : @Measure (DesignProblem F R) (upperSet _)) Y) =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R)
        (upperSet _) (upperSet _)
        (μ : @Measure (DesignProblem F R) (upperSet _))
        (ν : @Measure (DesignProblem F R) (upperSet _)))
        { p : DesignProblem F R × DesignProblem F R | p.1 ⊓ p.2 ∈ Y } :=
  distDPInter_apply (upperSet_prod_eq_prod_upperSet_of_countable _ _) μ ν hY

end DistributionalLifting

end Papers.arxiv_2504_02766

end
