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

public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2504_02766.Distributional

/-!
# Parameterized and Uncertain Parameterized Co-Design (`arXiv:2504.02766v2`, Sections 3.2–3.4)

This module formalizes Sections 3.2–3.4 (`chapters/uncertain_dp.tex:75-346`) of
*On Composable and Parametric Uncertainty in Systems Co-Design* (`arXiv:2504.02766v2`):
- **Deterministic parameterized design problems**:
  `ParamDP A F R`, elementwise lifted composition operations
  (`paramSeries`, `paramParallel`, `paramTrace`, `paramUnion`, `paramInter`), and
  re-parameterization `reparamDP` along maps `r : B → A`, including the series re-parameterization
  diagram.
- **Markov kernels and uncertain parameterized design problems**: canonical Mathlib
  `ProbabilityTheory.Kernel`,
  deterministic kernel embedding, product kernel
  (`Kernel.parallelComp`), composition (`Kernel.comp`), uncertain parameterized design problems
  `UncertainParamDP A F R`, kernel re-parameterization
  `reparamUncertainDP`, unconditional `kernelTrace`, and binary kernel liftings (`kernelSeries`,
  `kernelParallel`, `kernelUnion`, `kernelInter`) under product-$\sigma$-algebra coincidence
  (together with countable-DP specializations `*Countable`).
- **Queries with uncertainty and parameterization**: feasibility event measurability
  (`feasibleEvent`), pre-observation success probability (`successProb`), monotonicity in
  resources and antitonicity in functionalities, and comparison between pre- and post-observation
  union queries.

## Main declarations

- `Papers.arxiv_2504_02766.ParamDP`, `Papers.arxiv_2504_02766.reparamDP`,
  `Papers.arxiv_2504_02766.paramSeries`, `Papers.arxiv_2504_02766.paramParallel`,
  `Papers.arxiv_2504_02766.paramTrace`, `Papers.arxiv_2504_02766.paramUnion`,
  `Papers.arxiv_2504_02766.paramInter`
- `Papers.arxiv_2504_02766.UncertainParamDP`,
  `Papers.arxiv_2504_02766.deterministicKernel`,
  `Papers.arxiv_2504_02766.reparamUncertainDP`,
  `Papers.arxiv_2504_02766.kernelTrace`,
  `Papers.arxiv_2504_02766.kernelProdBinary`,
  `Papers.arxiv_2504_02766.kernelSeries`,
  `Papers.arxiv_2504_02766.kernelParallel`,
  `Papers.arxiv_2504_02766.kernelUnion`,
  `Papers.arxiv_2504_02766.kernelInter`
- `Papers.arxiv_2504_02766.feasibleEvent`,
  `Papers.arxiv_2504_02766.successProb`,
  `Papers.arxiv_2504_02766.distDPUnion_feasibleEvent_ge_max`

## Source correspondence

Compiled source `chapters/uncertain_dp.tex` (`arXiv:2504.02766v2`):
- Section 3.2:
  `ParamDP`, `reparamDP`, `paramSeries`, `paramParallel`, `paramTrace`, `paramUnion`, `paramInter`,
  `reparamDP_paramSeries_apply`.
- Section 3.3: `deterministicKernel`, `prodKernel_apply_prod`,
  `compKernel_apply`, `UncertainParamDP`, `reparamUncertainDP`, `kernelTrace`, `kernelProdBinary`,
  `kernelSeries`, `kernelParallel`, `kernelUnion`, `kernelInter`, countable-DP specializations, and
  deterministic-embedding commutation laws.
- Section 3.4: `feasibleEvent`,
  `measurableSet_feasibleEvent`, `successProb`, `measurable_successProb`,
  `successProb_antitone_functionality`, `successProb_monotone_resource`, `successProb_le_one`,
  `distDPUnion_feasibleEvent_ge_max`.

## Formalization Notes

Lifting binary operations on `UncertainParamDP` via product Markov kernels
(`uncertain_dp.tex:250-256`) requires the binary operation to be measurable from
`upperSet DP₁ ⊗ upperSet DP₂` to `upperSet DP₃`. Over general uncountable posets (`ℝ`, `ℝ≥0`),
this measurability fails; see `Papers.arxiv_2504_02766.Errata` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_02766

open MeasureTheory MeasurableSpace Order ProbabilityTheory Set

/-- Parameterized design problems from `F` to `R` indexed by parameter set `A`
(Definition 15, `uncertain_dp.tex:99-101`). -/
abbrev ParamDP (A F R : Type*) [PartialOrder F] [PartialOrder R] :=
  A → DesignProblem F R

section DeterministicParameterized

variable {A B D F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Re-parameterization of a parameterized design problem `a : ParamDP A F R` along `r : B → A`
(`uncertain_dp.tex:132-135`). -/
@[expose]
def reparamDP (r : B → A) (a : ParamDP A F R) : ParamDP B F R :=
  a ∘ r

theorem reparamDP_def (r : B → A) (a : ParamDP A F R) : reparamDP r a = a ∘ r :=
  rfl

@[simp]
theorem reparamDP_apply (r : B → A) (a : ParamDP A F R) (b : B) :
    reparamDP r a b = a (r b) :=
  rfl

@[simp]
theorem reparamDP_id (a : ParamDP A F R) : reparamDP (fun x ↦ x) a = a :=
  rfl

@[simp]
theorem reparamDP_comp {C : Type*} (s : C → B) (r : B → A) (a : ParamDP A F R) :
    reparamDP s (reparamDP r a) = reparamDP (r ∘ s) a :=
  rfl

/-- Elementwise series composition of parameterized design problems (`uncertain_dp.tex:104-116`). -/
@[expose]
def paramSeries (a : ParamDP A P Q) (b : ParamDP B Q R) : ParamDP (A × B) P R :=
  fun ab ↦ (a ab.1).series (b ab.2)

@[simp]
theorem paramSeries_apply (a : ParamDP A P Q) (b : ParamDP B Q R) (x : A) (y : B) :
    paramSeries a b (x, y) = (a x).series (b y) :=
  rfl

/-- Re-parameterized series composition (`uncertain_dp.tex:138-140`). -/
theorem reparamDP_paramSeries_apply (a : ParamDP A P Q) (b : ParamDP B Q R)
    (r : D → A × B) (d : D) :
    reparamDP r (paramSeries a b) d = (a (r d).1).series (b (r d).2) :=
  rfl

/-- Elementwise parallel composition of parameterized design problems (`uncertain_dp.tex:127`). -/
@[expose]
def paramParallel (a : ParamDP A P₁ Q₁) (b : ParamDP B P₂ Q₂) :
    ParamDP (A × B) (P₁ × P₂) (Q₁ × Q₂) :=
  fun ab ↦ (a ab.1).parallel (b ab.2)

@[simp]
theorem paramParallel_apply (a : ParamDP A P₁ Q₁) (b : ParamDP B P₂ Q₂) (x : A) (y : B) :
    paramParallel a b (x, y) = (a x).parallel (b y) :=
  rfl

/-- Elementwise feedback/trace of a parameterized design problem (`uncertain_dp.tex:127`). -/
@[expose]
def paramTrace (a : ParamDP A (P × R) (Q × R)) : ParamDP A P Q :=
  fun x ↦ (a x).trace

@[simp]
theorem paramTrace_apply (a : ParamDP A (P × R) (Q × R)) (x : A) :
    paramTrace a x = (a x).trace :=
  rfl

/-- Elementwise union of parameterized design problems (`uncertain_dp.tex:127`). -/
@[expose]
def paramUnion (a : ParamDP A F R) (b : ParamDP B F R) : ParamDP (A × B) F R :=
  fun ab ↦ a ab.1 ⊔ b ab.2

@[simp]
theorem paramUnion_apply (a : ParamDP A F R) (b : ParamDP B F R) (x : A) (y : B) :
    paramUnion a b (x, y) = a x ⊔ b y :=
  rfl

/-- Elementwise intersection of parameterized design problems (`uncertain_dp.tex:127`). -/
@[expose]
def paramInter (a : ParamDP A F R) (b : ParamDP B F R) : ParamDP (A × B) F R :=
  fun ab ↦ a ab.1 ⊓ b ab.2

@[simp]
theorem paramInter_apply (a : ParamDP A F R) (b : ParamDP B F R) (x : A) (y : B) :
    paramInter a b (x, y) = a x ⊓ b y :=
  rfl

end DeterministicParameterized

section MarkovKernelFoundations

variable {A A' B B' C : Type*}
  [mA : MeasurableSpace A] [mA' : MeasurableSpace A']
  [mB : MeasurableSpace B] [mB' : MeasurableSpace B'] [mC : MeasurableSpace C]

/-- Any measurable map `f : A → B` lifts to a deterministic Markov kernel
`Kernel.deterministic f hf` (Lemma 5, `uncertain_dp.tex:187-196`). -/
@[expose]
noncomputable def deterministicKernel (f : A → B) (hf : Measurable f) : Kernel A B :=
  Kernel.deterministic f hf

theorem deterministicKernel_def (f : A → B) (hf : Measurable f) :
    deterministicKernel f hf = Kernel.deterministic f hf :=
  rfl

theorem deterministicKernel_isMarkov (f : A → B) (hf : Measurable f) :
    IsMarkovKernel (deterministicKernel f hf) :=
  Kernel.isMarkovKernel_deterministic hf

@[simp]
theorem deterministicKernel_apply (f : A → B) (hf : Measurable f) (a : A) :
    deterministicKernel f hf a = Measure.dirac (f a) :=
  rfl

/-- Piecewise Dirac formula for `deterministicKernel` (`uncertain_dp.tex:190-193`):
`1` when `f a ∈ Y` and `0` otherwise. -/
theorem deterministicKernel_apply_of_mem {f : A → B} {hf : Measurable f} (a : A)
    {Y : Set B} (hY : MeasurableSet Y) (hmem : f a ∈ Y) :
    deterministicKernel f hf a Y = 1 := by
  rw [deterministicKernel_def, Kernel.deterministic_apply' hf a hY, indicator_of_mem hmem]

theorem deterministicKernel_apply_of_notMem {f : A → B} {hf : Measurable f} (a : A)
    {Y : Set B} (hY : MeasurableSet Y) (hnot : f a ∉ Y) :
    deterministicKernel f hf a Y = 0 := by
  rw [deterministicKernel_def, Kernel.deterministic_apply' hf a hY, indicator_of_notMem hnot]

/-- Product of Markov kernels on rectangles equals the product of marginal kernel values
(Definition 18, `uncertain_dp.tex:201-217`). -/
theorem prodKernel_apply_prod (κ : Kernel A B) [IsMarkovKernel κ]
    (η : Kernel A' B') [IsMarkovKernel η] (a : A) (a' : A') (s : Set B) (t : Set B') :
    (κ.parallelComp η) (a, a') (s ×ˢ t) = κ a s * η a' t :=
  Kernel.parallelComp_apply_prod s t

/-- Composition of Markov kernels marginalizes the intermediate variable via Lebesgue integration
(Definition 19, `uncertain_dp.tex:219-225`). -/
theorem compKernel_apply (g : Kernel B C) (f : Kernel A B) (a : A)
    {Z : Set C} (hZ : MeasurableSet Z) :
    (g.comp f) a Z = ∫⁻ b, g b Z ∂(f a) :=
  Kernel.comp_apply' g f a hZ

end MarkovKernelFoundations

/-- Uncertain parameterized design problems as Markov kernels into `(DesignProblem F R, upperSet)`
(Definition 20, `uncertain_dp.tex:237-239`). -/
abbrev UncertainParamDP (A F R : Type*) [MeasurableSpace A] [PartialOrder F] [PartialOrder R] :=
  @Kernel A (DesignProblem F R) _ (upperSet (DesignProblem F R))

section UncertainParameterizedDP

variable {A B D F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Deterministic embedding of an upper-set measurable parameterized DP into `UncertainParamDP`. -/
@[expose]
noncomputable def detUncertainDP [mA : MeasurableSpace A]
    (a : ParamDP A F R) (ha : @Measurable A (DesignProblem F R) mA (upperSet _) a) :
    UncertainParamDP A F R :=
  @Kernel.deterministic A (DesignProblem F R) mA (upperSet _) a ha

instance instIsMarkovKernelDetUncertainDP [mA : MeasurableSpace A] (a : ParamDP A F R)
    (ha : @Measurable A (DesignProblem F R) mA (upperSet _) a) :
    @IsMarkovKernel A (DesignProblem F R) mA (upperSet _) (detUncertainDP a ha) :=
  @Kernel.isMarkovKernel_deterministic A (DesignProblem F R) mA (upperSet _) a ha

@[simp]
theorem detUncertainDP_apply [mA : MeasurableSpace A] (a : ParamDP A F R)
    (ha : @Measurable A (DesignProblem F R) mA (upperSet _) a) (x : A) :
    detUncertainDP a ha x = @Measure.dirac (DesignProblem F R) (upperSet _) (a x) :=
  rfl

/-- Re-parameterization of an uncertain parameterized design problem along a Markov kernel
`r : Kernel B A` (`uncertain_dp.tex:243-245`). -/
@[expose]
noncomputable def reparamUncertainDP [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (κ : UncertainParamDP A F R) (r : @Kernel B A mB mA) :
    UncertainParamDP B F R :=
  @Kernel.comp B A (DesignProblem F R) mB mA (upperSet _) κ r

instance instIsMarkovKernelReparam [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (κ : UncertainParamDP A F R) (r : @Kernel B A mB mA)
    [hκ : @IsMarkovKernel A (DesignProblem F R) mA (upperSet _) κ]
    [hr : @IsMarkovKernel B A mB mA r] :
    @IsMarkovKernel B (DesignProblem F R) mB (upperSet _) (reparamUncertainDP κ r) :=
  @Kernel.IsMarkovKernel.comp B A (DesignProblem F R) mB mA (upperSet _) κ hκ r hr

@[simp]
theorem reparamUncertainDP_det [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (a : ParamDP A F R) (ha : @Measurable A (DesignProblem F R) mA (upperSet _) a)
    (r : B → A) (hr : Measurable r) :
    reparamUncertainDP (detUncertainDP a ha) (deterministicKernel r hr) =
      detUncertainDP (reparamDP r a) (ha.comp hr) := by
  let _ : MeasurableSpace (DesignProblem F R) := upperSet (DesignProblem F R)
  exact Kernel.deterministic_comp_deterministic hr ha

/-- Unconditional lifted feedback/trace on uncertain parameterized design problems. -/
@[expose]
noncomputable def kernelTrace [mA : MeasurableSpace A]
    (κ : UncertainParamDP A (P × R) (Q × R)) :
    UncertainParamDP A P Q :=
  @Kernel.comp A (DesignProblem (P × R) (Q × R)) (DesignProblem P Q)
    mA (upperSet _) (upperSet _)
    (@Kernel.deterministic (DesignProblem (P × R) (Q × R)) (DesignProblem P Q)
      (upperSet _) (upperSet _) DesignProblem.trace dp_trace_measurable)
    κ

instance instIsMarkovKernelTrace [mA : MeasurableSpace A]
    (κ : UncertainParamDP A (P × R) (Q × R))
    [hκ : @IsMarkovKernel A (DesignProblem (P × R) (Q × R)) mA (upperSet _) κ] :
    @IsMarkovKernel A (DesignProblem P Q) mA (upperSet _) (kernelTrace κ) :=
  @Kernel.IsMarkovKernel.comp A (DesignProblem (P × R) (Q × R)) (DesignProblem P Q)
    mA (upperSet _) (upperSet _) _
    (@Kernel.isMarkovKernel_deterministic (DesignProblem (P × R) (Q × R)) (DesignProblem P Q)
      (upperSet _) (upperSet _) DesignProblem.trace dp_trace_measurable)
    κ hκ

@[simp]
theorem kernelTrace_det [mA : MeasurableSpace A]
    (a : ParamDP A (P × R) (Q × R))
    (ha : @Measurable A (DesignProblem (P × R) (Q × R)) mA (upperSet _) a) :
    kernelTrace (detUncertainDP a ha) =
      detUncertainDP (paramTrace a) (dp_trace_measurable.comp ha) := by
  let _ : MeasurableSpace (DesignProblem (P × R) (Q × R)) := upperSet _
  let _ : MeasurableSpace (DesignProblem P Q) := upperSet _
  exact Kernel.deterministic_comp_deterministic ha dp_trace_measurable

/-- Generic lifting of a product-measurable binary operation `op : DP₁ × DP₂ → DP₃` to
uncertain parameterized design problems (`uncertain_dp.tex:250-256`). -/
@[expose]
noncomputable def kernelProdBinary [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (κ : @Kernel A DP₁ mA (upperSet DP₁))
    (η : @Kernel B DP₂ mB (upperSet DP₂)) :
    @Kernel (A × B) DP₃ (mA.prod mB) (upperSet DP₃) :=
  let mProd : MeasurableSpace (DP₁ × DP₂) :=
    @Prod.instMeasurableSpace DP₁ DP₂ (upperSet DP₁) (upperSet DP₂)
  let opKer : @Kernel (DP₁ × DP₂) DP₃ mProd (upperSet DP₃) :=
    @Kernel.deterministic (DP₁ × DP₂) DP₃ mProd (upperSet DP₃) op hop
  let parKer : @Kernel (A × B) (DP₁ × DP₂) (mA.prod mB) mProd :=
    @Kernel.parallelComp A DP₁ B DP₂ mA (upperSet DP₁) mB (upperSet DP₂) κ η
  @Kernel.comp (A × B) (DP₁ × DP₂) DP₃ (mA.prod mB) mProd (upperSet DP₃) opKer parKer

instance instIsMarkovKernelProdBinary [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (κ : @Kernel A DP₁ mA (upperSet DP₁))
    (η : @Kernel B DP₂ mB (upperSet DP₂))
    [@IsMarkovKernel A DP₁ mA (upperSet DP₁) κ]
    [@IsMarkovKernel B DP₂ mB (upperSet DP₂) η] :
    @IsMarkovKernel (A × B) DP₃ (mA.prod mB) (upperSet DP₃)
      (kernelProdBinary op hop κ η) := by
  let _ : MeasurableSpace DP₁ := upperSet DP₁
  let _ : MeasurableSpace DP₂ := upperSet DP₂
  let _ : MeasurableSpace DP₃ := upperSet DP₃
  exact Kernel.IsMarkovKernel.comp _ _

/-- Lifted series composition for uncertain parameterized design problems under product
$\sigma$-algebra coincidence (`uncertain_dp.tex:250-256`). -/
@[expose]
noncomputable def kernelSeries [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
    (κ : UncertainParamDP A P Q) (η : UncertainParamDP B Q R) :
    UncertainParamDP (A × B) P R :=
  kernelProdBinary (fun p ↦ p.1.series p.2) (dp_series_measurable_prod hprod) κ η

/-- Lifted parallel composition for uncertain parameterized design problems under product
$\sigma$-algebra coincidence. -/
@[expose]
noncomputable def kernelParallel [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂)))
    (κ : UncertainParamDP A P₁ Q₁) (η : UncertainParamDP B P₂ Q₂) :
    UncertainParamDP (A × B) (P₁ × P₂) (Q₁ × Q₂) :=
  kernelProdBinary (fun p ↦ p.1.parallel p.2) (dp_parallel_measurable_prod hprod) κ η

/-- Lifted union (`⊔`) for uncertain parameterized design problems under product
$\sigma$-algebra coincidence. -/
@[expose]
noncomputable def kernelUnion [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R) :
    UncertainParamDP (A × B) F R :=
  kernelProdBinary (fun p ↦ p.1 ⊔ p.2) (dp_union_measurable_prod hprod) κ η

/-- Lifted intersection (`⊓`) for uncertain parameterized design problems under product
$\sigma$-algebra coincidence. -/
@[expose]
noncomputable def kernelInter [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R) :
    UncertainParamDP (A × B) F R :=
  kernelProdBinary (fun p ↦ p.1 ⊓ p.2) (dp_inter_measurable_prod hprod) κ η

/-- Countable-DP specialization of `kernelSeries`. -/
@[expose]
noncomputable def kernelSeriesCountable [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
    (κ : UncertainParamDP A P Q) (η : UncertainParamDP B Q R) :
    UncertainParamDP (A × B) P R :=
  kernelSeries (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η

theorem kernelSeriesCountable_def [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
    (κ : UncertainParamDP A P Q) (η : UncertainParamDP B Q R) :
    kernelSeriesCountable κ η =
      kernelSeries (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η :=
  rfl

/-- Countable-DP specialization of `kernelParallel`. -/
@[expose]
noncomputable def kernelParallelCountable [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)]
    (κ : UncertainParamDP A P₁ Q₁) (η : UncertainParamDP B P₂ Q₂) :
    UncertainParamDP (A × B) (P₁ × P₂) (Q₁ × Q₂) :=
  kernelParallel (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η

theorem kernelParallelCountable_def [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)]
    (κ : UncertainParamDP A P₁ Q₁) (η : UncertainParamDP B P₂ Q₂) :
    kernelParallelCountable κ η =
      kernelParallel (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η :=
  rfl

/-- Countable-DP specialization of `kernelUnion`. -/
@[expose]
noncomputable def kernelUnionCountable [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem F R)]
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R) :
    UncertainParamDP (A × B) F R :=
  kernelUnion (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η

theorem kernelUnionCountable_def [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem F R)]
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R) :
    kernelUnionCountable κ η =
      kernelUnion (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η :=
  rfl

/-- Countable-DP specialization of `kernelInter`. -/
@[expose]
noncomputable def kernelInterCountable [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem F R)]
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R) :
    UncertainParamDP (A × B) F R :=
  kernelInter (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η

theorem kernelInterCountable_def [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem F R)]
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R) :
    kernelInterCountable κ η =
      kernelInter (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η :=
  rfl

@[simp]
theorem kernelProdBinary_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (κ : @Kernel A DP₁ mA (upperSet DP₁))
    (η : @Kernel B DP₂ mB (upperSet DP₂))
    [hκ : @IsSFiniteKernel A DP₁ mA (upperSet DP₁) κ]
    [hη : @IsSFiniteKernel B DP₂ mB (upperSet DP₂) η]
    (a : A) (b : B) {Y : Set DP₃} (hY : MeasurableSet[upperSet DP₃] Y) :
    kernelProdBinary op hop κ η (a, b) Y =
      (@Measure.prod DP₁ DP₂ (upperSet DP₁) (upperSet DP₂) (κ a) (η b)) (op ⁻¹' Y) := by
  let _ : MeasurableSpace DP₁ := upperSet DP₁
  let _ : MeasurableSpace DP₂ := upperSet DP₂
  let _ : MeasurableSpace DP₃ := upperSet DP₃
  dsimp only [kernelProdBinary]
  rw [Kernel.comp_apply' _ _ (a, b) hY, Kernel.parallelComp_apply]
  simp_rw [Kernel.deterministic_apply' hop _ hY]
  have hind : (fun p : DP₁ × DP₂ ↦ Y.indicator (fun _ ↦ (1 : ENNReal)) (op p)) =
      (op ⁻¹' Y).indicator (fun _ ↦ 1) := by
    ext p
    rfl
  rw [hind, lintegral_indicator (hop hY)]
  simp

@[simp]
theorem kernelSeries_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
    (κ : UncertainParamDP A P Q) (η : UncertainParamDP B Q R)
    [hκ : @IsSFiniteKernel A (DesignProblem P Q) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem Q R) mB (upperSet _) η]
    (a : A) (b : B) {Y : Set (DesignProblem P R)} (hY : MeasurableSet[upperSet _] Y) :
    kernelSeries hprod κ η (a, b) Y =
      (@Measure.prod (DesignProblem P Q) (DesignProblem Q R) (upperSet _) (upperSet _)
        (κ a) (η b)) { p : DesignProblem P Q × DesignProblem Q R | p.1.series p.2 ∈ Y } := by
  dsimp only [kernelSeries]
  exact kernelProdBinary_apply (hκ := hκ) (hη := hη)
    (fun p : DesignProblem P Q × DesignProblem Q R ↦ p.1.series p.2)
    (dp_series_measurable_prod hprod) κ η a b hY

@[simp]
theorem kernelParallel_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P₁ Q₁)) (upperSet (DesignProblem P₂ Q₂)))
    (κ : UncertainParamDP A P₁ Q₁) (η : UncertainParamDP B P₂ Q₂)
    [hκ : @IsSFiniteKernel A (DesignProblem P₁ Q₁) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem P₂ Q₂) mB (upperSet _) η]
    (a : A) (b : B)
    {Y : Set (DesignProblem (P₁ × P₂) (Q₁ × Q₂))} (hY : MeasurableSet[upperSet _] Y) :
    kernelParallel hprod κ η (a, b) Y =
      (@Measure.prod (DesignProblem P₁ Q₁) (DesignProblem P₂ Q₂) (upperSet _) (upperSet _)
        (κ a) (η b))
        { p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ | p.1.parallel p.2 ∈ Y } := by
  dsimp only [kernelParallel]
  exact kernelProdBinary_apply (hκ := hκ) (hη := hη)
    (fun p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ ↦ p.1.parallel p.2)
    (dp_parallel_measurable_prod hprod) κ η a b hY

@[simp]
theorem kernelUnion_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R)
    [hκ : @IsSFiniteKernel A (DesignProblem F R) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem F R) mB (upperSet _) η]
    (a : A) (b : B) {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    kernelUnion hprod κ η (a, b) Y =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R) (upperSet _) (upperSet _)
        (κ a) (η b)) { p : DesignProblem F R × DesignProblem F R | p.1 ⊔ p.2 ∈ Y } := by
  dsimp only [kernelUnion]
  exact kernelProdBinary_apply (hκ := hκ) (hη := hη)
    (fun p : DesignProblem F R × DesignProblem F R ↦ p.1 ⊔ p.2)
    (dp_union_measurable_prod hprod) κ η a b hY

@[simp]
theorem kernelInter_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R)
    [hκ : @IsSFiniteKernel A (DesignProblem F R) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem F R) mB (upperSet _) η]
    (a : A) (b : B) {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    kernelInter hprod κ η (a, b) Y =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R) (upperSet _) (upperSet _)
        (κ a) (η b)) { p : DesignProblem F R × DesignProblem F R | p.1 ⊓ p.2 ∈ Y } := by
  dsimp only [kernelInter]
  exact kernelProdBinary_apply (hκ := hκ) (hη := hη)
    (fun p : DesignProblem F R × DesignProblem F R ↦ p.1 ⊓ p.2)
    (dp_inter_measurable_prod hprod) κ η a b hY

@[simp]
theorem kernelSeriesCountable_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem P Q)] [Countable (DesignProblem Q R)]
    (κ : UncertainParamDP A P Q) (η : UncertainParamDP B Q R)
    [hκ : @IsSFiniteKernel A (DesignProblem P Q) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem Q R) mB (upperSet _) η]
    (a : A) (b : B) {Y : Set (DesignProblem P R)} (hY : MeasurableSet[upperSet _] Y) :
    kernelSeriesCountable κ η (a, b) Y =
      (@Measure.prod (DesignProblem P Q) (DesignProblem Q R) (upperSet _) (upperSet _)
        (κ a) (η b)) { p : DesignProblem P Q × DesignProblem Q R | p.1.series p.2 ∈ Y } :=
  kernelSeries_apply (hκ := hκ) (hη := hη)
    (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η a b hY

@[simp]
theorem kernelParallelCountable_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem P₁ Q₁)] [Countable (DesignProblem P₂ Q₂)]
    (κ : UncertainParamDP A P₁ Q₁) (η : UncertainParamDP B P₂ Q₂)
    [hκ : @IsSFiniteKernel A (DesignProblem P₁ Q₁) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem P₂ Q₂) mB (upperSet _) η]
    (a : A) (b : B)
    {Y : Set (DesignProblem (P₁ × P₂) (Q₁ × Q₂))} (hY : MeasurableSet[upperSet _] Y) :
    kernelParallelCountable κ η (a, b) Y =
      (@Measure.prod (DesignProblem P₁ Q₁) (DesignProblem P₂ Q₂) (upperSet _) (upperSet _)
        (κ a) (η b))
        { p : DesignProblem P₁ Q₁ × DesignProblem P₂ Q₂ | p.1.parallel p.2 ∈ Y } :=
  kernelParallel_apply (hκ := hκ) (hη := hη)
    (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η a b hY

@[simp]
theorem kernelUnionCountable_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem F R)]
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R)
    [hκ : @IsSFiniteKernel A (DesignProblem F R) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem F R) mB (upperSet _) η]
    (a : A) (b : B) {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    kernelUnionCountable κ η (a, b) Y =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R) (upperSet _) (upperSet _)
        (κ a) (η b)) { p : DesignProblem F R × DesignProblem F R | p.1 ⊔ p.2 ∈ Y } :=
  kernelUnion_apply (hκ := hκ) (hη := hη)
    (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η a b hY

@[simp]
theorem kernelInterCountable_apply [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [Countable (DesignProblem F R)]
    (κ : UncertainParamDP A F R) (η : UncertainParamDP B F R)
    [hκ : @IsSFiniteKernel A (DesignProblem F R) mA (upperSet _) κ]
    [hη : @IsSFiniteKernel B (DesignProblem F R) mB (upperSet _) η]
    (a : A) (b : B) {Y : Set (DesignProblem F R)} (hY : MeasurableSet[upperSet _] Y) :
    kernelInterCountable κ η (a, b) Y =
      (@Measure.prod (DesignProblem F R) (DesignProblem F R) (upperSet _) (upperSet _)
        (κ a) (η b)) { p : DesignProblem F R × DesignProblem F R | p.1 ⊓ p.2 ∈ Y } :=
  kernelInter_apply (hκ := hκ) (hη := hη)
    (upperSet_prod_eq_prod_upperSet_of_countable _ _) κ η a b hY

/-- Compatibility of `kernelProdBinary` with deterministic parameterized operations. -/
theorem kernelProdBinary_det [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    {DP₁ DP₂ DP₃ : Type*} [PartialOrder DP₁] [PartialOrder DP₂] [PartialOrder DP₃]
    (op : DP₁ × DP₂ → DP₃)
    (hop : @Measurable (DP₁ × DP₂) DP₃
      (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃) op)
    (f : A → DP₁) (hf : @Measurable A DP₁ mA (upperSet DP₁) f)
    (g : B → DP₂) (hg : @Measurable B DP₂ mB (upperSet DP₂) g) :
    kernelProdBinary op hop
        (@Kernel.deterministic A DP₁ mA (upperSet DP₁) f hf)
        (@Kernel.deterministic B DP₂ mB (upperSet DP₂) g hg) =
      @Kernel.deterministic (A × B) DP₃ (mA.prod mB) (upperSet DP₃)
        (fun ab ↦ op (f ab.1, g ab.2))
        (@Measurable.comp (A × B) (DP₁ × DP₂) DP₃ (mA.prod mB)
          (@Prod.instMeasurableSpace _ _ (upperSet DP₁) (upperSet DP₂)) (upperSet DP₃)
          op (Prod.map f g) hop
          (@Measurable.prodMap A DP₁ B DP₂ mA (upperSet DP₁) mB (upperSet DP₂) f g hf hg)) := by
  let _ : MeasurableSpace DP₁ := upperSet DP₁
  let _ : MeasurableSpace DP₂ := upperSet DP₂
  let _ : MeasurableSpace DP₃ := upperSet DP₃
  dsimp only [kernelProdBinary]
  rw [Kernel.deterministic_parallelComp_deterministic hf hg,
    Kernel.deterministic_comp_deterministic (hf.prodMap hg) hop]
  rfl

/-- Compatibility of `kernelSeries` with `paramSeries` on deterministic parameterized DPs. -/
theorem kernelSeries_det [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
    (a : ParamDP A P Q) (ha : @Measurable A (DesignProblem P Q) mA (upperSet _) a)
    (b : ParamDP B Q R) (hb : @Measurable B (DesignProblem Q R) mB (upperSet _) b) :
    kernelSeries hprod (detUncertainDP a ha) (detUncertainDP b hb) =
      detUncertainDP (paramSeries a b)
        (@Measurable.comp (A × B) (DesignProblem P Q × DesignProblem Q R) (DesignProblem P R)
          (mA.prod mB)
          (@Prod.instMeasurableSpace _ _ (upperSet _) (upperSet _)) (upperSet _)
          (fun p ↦ p.1.series p.2) (Prod.map a b) (dp_series_measurable_prod hprod)
          (@Measurable.prodMap A (DesignProblem P Q) B (DesignProblem Q R)
            mA (upperSet _) mB (upperSet _) a b ha hb)) := by
  let _ : MeasurableSpace (DesignProblem P Q) := upperSet _
  let _ : MeasurableSpace (DesignProblem Q R) := upperSet _
  let _ : MeasurableSpace (DesignProblem P R) := upperSet _
  dsimp only [kernelSeries, detUncertainDP, kernelProdBinary, paramSeries]
  rw [Kernel.deterministic_parallelComp_deterministic ha hb,
    Kernel.deterministic_comp_deterministic (ha.prodMap hb) (dp_series_measurable_prod hprod)]
  rfl

/-- Re-parameterized uncertain series composition (`uncertain_dp.tex:258-259`) preserves
Markovity. -/
theorem isMarkovKernel_reparam_kernelSeries
    [mA : MeasurableSpace A] [mB : MeasurableSpace B] [mD : MeasurableSpace D]
    (hprod : upperSet (DesignProblem P Q × DesignProblem Q R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem P Q)) (upperSet (DesignProblem Q R)))
    (κ : UncertainParamDP A P Q) [hκ : @IsMarkovKernel A (DesignProblem P Q) mA (upperSet _) κ]
    (η : UncertainParamDP B Q R) [hη : @IsMarkovKernel B (DesignProblem Q R) mB (upperSet _) η]
    (r : @Kernel D (A × B) mD (mA.prod mB))
    [hr : @IsMarkovKernel D (A × B) mD (mA.prod mB) r] :
    @IsMarkovKernel D (DesignProblem P R) mD (upperSet _)
      (reparamUncertainDP (kernelSeries hprod κ η) r) :=
  @Kernel.IsMarkovKernel.comp D (A × B) (DesignProblem P R) mD (mA.prod mB) (upperSet _)
    (kernelSeries hprod κ η) (instIsMarkovKernelProdBinary _ _ κ η) r hr

end UncertainParameterizedDP

section QueriesUnderUncertainty

variable {A F R : Type*} [PartialOrder F] [PartialOrder R]

/-- Feasibility event `{ dp : DesignProblem F R | (f, r) ∈ dp }` (`uncertain_dp.tex:330`). -/
@[expose]
def feasibleEvent (f : F) (r : R) : Set (DesignProblem F R) :=
  { dp : DesignProblem F R | (f, r) ∈ dp }

@[simp]
theorem mem_feasibleEvent {f : F} {r : R} {dp : DesignProblem F R} :
    dp ∈ feasibleEvent f r ↔ (f, r) ∈ dp :=
  Iff.rfl

theorem isUpperSet_feasibleEvent (f : F) (r : R) :
    IsUpperSet (feasibleEvent f r) :=
  fun _ _ hle hmem ↦ hle hmem

/-- Every feasibility event `feasibleEvent f r` is measurable in `upperSet (DesignProblem F R)`. -/
@[simp]
theorem measurableSet_feasibleEvent (f : F) (r : R) :
    MeasurableSet[upperSet (DesignProblem F R)] (feasibleEvent f r) :=
  measurableSet_upperSet_of_isUpperSet (isUpperSet_feasibleEvent f r)

/-- Pre-observation success probability `a_Sys({dp | dp(x_F, x_R)} | d)` for design choice `d : A`
(`uncertain_dp.tex:330`). -/
@[expose]
noncomputable def successProb [mA : MeasurableSpace A]
    (κ : UncertainParamDP A F R) (d : A) (f : F) (r : R) : ENNReal :=
  κ d (feasibleEvent f r)

theorem successProb_def [mA : MeasurableSpace A] (κ : UncertainParamDP A F R)
    (d : A) (f : F) (r : R) :
    successProb κ d f r = κ d (feasibleEvent f r) :=
  rfl

theorem measurable_successProb [mA : MeasurableSpace A]
    (κ : UncertainParamDP A F R) (f : F) (r : R) :
    @Measurable A ENNReal mA inferInstance (fun d ↦ successProb κ d f r) :=
  @Kernel.measurable_coe A (DesignProblem F R) mA (upperSet _) κ
    (feasibleEvent f r) (measurableSet_feasibleEvent f r)

/-- Success probability is antitone in desired functionality `f` and monotone in available resource
`r` (`uncertain_dp.tex:330`). -/
theorem successProb_antitone_functionality [mA : MeasurableSpace A]
    (κ : UncertainParamDP A F R) (d : A) {f₁ f₂ : F} (hf : f₁ ≤ f₂) (r : R) :
    successProb κ d f₂ r ≤ successProb κ d f₁ r :=
  measure_mono (μ := κ d) fun dp hdp ↦ dp.monotone_mem hf le_rfl hdp

theorem successProb_monotone_resource [mA : MeasurableSpace A]
    (κ : UncertainParamDP A F R) (d : A) (f : F) {r₁ r₂ : R} (hr : r₁ ≤ r₂) :
    successProb κ d f r₁ ≤ successProb κ d f r₂ :=
  measure_mono (μ := κ d) fun dp hdp ↦ dp.monotone_mem le_rfl hr hdp

theorem successProb_le_one [mA : MeasurableSpace A]
    (κ : UncertainParamDP A F R)
    [hκ : @IsMarkovKernel A (DesignProblem F R) mA (upperSet _) κ]
    (d : A) (f : F) (r : R) :
    successProb κ d f r ≤ 1 := by
  let _ : MeasurableSpace (DesignProblem F R) := upperSet (DesignProblem F R)
  exact prob_le_one

/-- Post-observation union formula (`uncertain_dp.tex:304-312`): a pair `(f, r)` is feasible under
the post-observation free choice `distDPUnion hprod μ ν` with probability at least the maximum of
the two individual pre-observation feasibility probabilities. -/
theorem distDPUnion_feasibleEvent_ge_max
    (hprod : upperSet (DesignProblem F R × DesignProblem F R) =
      @Prod.instMeasurableSpace _ _
        (upperSet (DesignProblem F R)) (upperSet (DesignProblem F R)))
    (μ ν : PosetDist (DesignProblem F R)) (f : F) (r : R) :
    max ((μ : @Measure (DesignProblem F R) (upperSet _)) (feasibleEvent f r))
        ((ν : @Measure (DesignProblem F R) (upperSet _)) (feasibleEvent f r)) ≤
      ((distDPUnion hprod μ ν : @Measure (DesignProblem F R) (upperSet _))
        (feasibleEvent f r)) := by
  rw [distDPUnion_apply hprod μ ν (measurableSet_feasibleEvent f r)]
  let _ : MeasurableSpace (DesignProblem F R) := upperSet (DesignProblem F R)
  have hμ : IsProbabilityMeasure (μ : Measure (DesignProblem F R)) := μ.prop
  have hν : IsProbabilityMeasure (ν : Measure (DesignProblem F R)) := ν.prop
  refine max_le ?_ ?_
  · have hsub : feasibleEvent f r ×ˢ (univ : Set (DesignProblem F R)) ⊆
        { p : DesignProblem F R × DesignProblem F R | p.1 ⊔ p.2 ∈ feasibleEvent f r } := by
      rintro ⟨dp₁, dp₂⟩ ⟨h₁, -⟩
      exact Or.inl h₁
    calc
      (μ : Measure (DesignProblem F R)) (feasibleEvent f r)
          = (μ : Measure (DesignProblem F R)) (feasibleEvent f r) *
              (ν : Measure (DesignProblem F R)) univ := by
            rw [measure_univ, mul_one]
      _ = ((μ : Measure (DesignProblem F R)).prod (ν : Measure (DesignProblem F R)))
            (feasibleEvent f r ×ˢ univ) := (Measure.prod_prod _ _).symm
      _ ≤ _ := measure_mono hsub
  · have hsub : (univ : Set (DesignProblem F R)) ×ˢ feasibleEvent f r ⊆
        { p : DesignProblem F R × DesignProblem F R | p.1 ⊔ p.2 ∈ feasibleEvent f r } := by
      rintro ⟨dp₁, dp₂⟩ ⟨-, h₂⟩
      exact Or.inr h₂
    calc
      (ν : Measure (DesignProblem F R)) (feasibleEvent f r)
          = (μ : Measure (DesignProblem F R)) univ *
              (ν : Measure (DesignProblem F R)) (feasibleEvent f r) := by
            rw [measure_univ, one_mul]
      _ = ((μ : Measure (DesignProblem F R)).prod (ν : Measure (DesignProblem F R)))
            (univ ×ˢ feasibleEvent f r) := (Measure.prod_prod _ _).symm
      _ ≤ _ := measure_mono hsub

end QueriesUnderUncertainty

end Papers.arxiv_2504_02766

end
