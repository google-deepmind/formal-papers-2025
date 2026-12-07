module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Core Disintegration Kernels, Structural Sets, and Representation Properties

Core probabilistic objects for a probability measure `π` on `ℝ × 𝒴` (with `𝒴` a nonempty
`StandardBorelSpace`, covering every separable real Banach space): regular conditional kernels
`π_{X=x}` and `π_{Y=y}`, disintegration identities, Borel measurability of the structural sets
`D`, `C`, and `D_ε`, discrete measures, and conditions `(D)`, `(R_+)`, and `(R)`.

## Main declarations

* `Papers.arxiv_2508_02416.condX`, `condY`: regular conditional probability kernels `π_{X=x}`
  and `π_{Y=y}` for a probability measure `π` on `ℝ × 𝒴`.
* `Papers.arxiv_2508_02416.diracSet`, `diracCenter`: the Borel set
  `D = {y | π_{Y=y} is a Dirac mass}` and the measurable map `φ : 𝒴 → ℝ` with `π_{Y=y} = δ_{φ(y)}`
  on `D`.
* `Papers.arxiv_2508_02416.nonAtomicZeroDiracSet`: the Borel set
  `C = {x | μ({x}) + π_{X=x}(D) = 0}`.
* `Papers.arxiv_2508_02416.smallSupportSet`: the Borel set
  `D_ε = {y | ∃ x₀, π_{Y=y}((x₀, x₀ + ε]) = 1}`.
* `Papers.arxiv_2508_02416.IsDiscreteMeasure`: countable-support predicate for discrete measures.
* `Papers.arxiv_2508_02416.HasDiracCond`, `HasRepPlus`, `HasRep`: conditions `(D)`, `(R_+)`,
  and `(R)`.

## Source correspondence

Corresponds to Section 1 (setup, eqs. `\label{egtoutf}`), Section 2.1, and Section 3 of
`arXiv:2508.02416v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section CondYSetup

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Every complete separable real normed group (in particular every separable real Banach space)
satisfies the standing `StandardBorelSpace` and `Nonempty` hypotheses used throughout the
formalization. -/
theorem standardBorelSpace_and_nonempty_of_separableComplete {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    StandardBorelSpace E ∧ Nonempty E :=
  ⟨inferInstance, ⟨0⟩⟩

/-- Regular conditional probability kernel `y ↦ π_{Y=y}` of `X` given `Y = y`. -/
noncomputable def condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Kernel 𝒴 ℝ :=
  (π.map Prod.swap).condKernel

/-- `condY π` is a Markov kernel. -/
instance instIsMarkovKernelCondY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    IsMarkovKernel (condY π) := by
  have : IsProbabilityMeasure (π.map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩
  unfold condY; infer_instance

lemma condY_def (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    condY π = (π.map Prod.swap).condKernel := by
  rw [condY]

private lemma fst_map_swap (π : Measure (ℝ × 𝒴)) : (π.map Prod.swap).fst = π.snd := by
  rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]
  rfl

private lemma map_swap_swap (π : Measure (ℝ × 𝒴)) : (π.map Prod.swap).map Prod.swap = π := by
  rw [Measure.map_map measurable_swap measurable_swap]
  simp

/-- Disintegration `ν ⊗ₘ π_Y = π.map Prod.swap`. -/
theorem condY_compProd (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    π.snd ⊗ₘ condY π = π.map Prod.swap := by
  have : IsProbabilityMeasure (π.map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩
  rw [← fst_map_swap π, condY]
  exact Measure.disintegrate (π.map Prod.swap) (π.map Prod.swap).condKernel

/-- Uniqueness of `condY π` up to `π.snd`-a.e. equality. -/
theorem condY_ae_eq_of_compProd (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {κ : Kernel 𝒴 ℝ} [IsMarkovKernel κ] (h : π.snd ⊗ₘ κ = π.map Prod.swap) :
    ∀ᵐ y ∂π.snd, condY π y = κ y :=
  Kernel.ae_eq_of_compProd_eq ((condY_compProd π).trans h.symm)

/-- Disintegration of Lebesgue integrals via `condY`. -/
theorem lintegral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ × 𝒴 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂π = ∫⁻ y, ∫⁻ x, f (x, y) ∂condY π y ∂π.snd := by
  have hswap : ∫⁻ p, f p ∂π = ∫⁻ p, f p.swap ∂(π.map Prod.swap) := by
    rw [lintegral_map (f := fun p : 𝒴 × ℝ ↦ f p.swap) (hf.comp measurable_swap) measurable_swap]
    simp
  rw [hswap, ← condY_compProd π]
  exact Measure.lintegral_compProd (f := fun p : 𝒴 × ℝ ↦ f p.swap) (hf.comp measurable_swap)

/-- Rectangle measure via `condY`. -/
theorem measure_prod_eq_lintegral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {s : Set ℝ} {t : Set 𝒴} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    π (s ×ˢ t) = ∫⁻ y in t, condY π y s ∂π.snd := by
  have h := lintegral_condY π (f := (s ×ˢ t).indicator 1)
    (measurable_const.indicator (hs.prod ht))
  rw [lintegral_indicator_one (hs.prod ht)] at h
  rw [h, ← lintegral_indicator ht]
  congr 1; ext y
  by_cases hy : y ∈ t
  · simp only [indicator_of_mem hy]
    have heq : (fun x ↦ (s ×ˢ t).indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) = s.indicator 1 := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, hy]
    rw [heq, lintegral_indicator_one hs]
  · simp [hy]

/-- First marginal `μ(s)` as the `ν`-integral of `π_{Y=y}(s)`. -/
theorem fst_eq_lintegral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {s : Set ℝ} (hs : MeasurableSet s) :
    π.fst s = ∫⁻ y, condY π y s ∂π.snd := by
  rw [Measure.fst_apply hs, ← prod_univ, measure_prod_eq_lintegral_condY π hs MeasurableSet.univ,
    Measure.restrict_univ]

/-- Disintegration of Bochner integrals via `condY`. -/
theorem integral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ × 𝒴 → ℝ} (hf : Integrable f π) :
    ∫ p, f p ∂π = ∫ y, ∫ x, f (x, y) ∂condY π y ∂π.snd := by
  have haesm : AEStronglyMeasurable (fun p : 𝒴 × ℝ ↦ f p.swap) (π.map Prod.swap) := by
    have h1 : AEStronglyMeasurable f ((π.map Prod.swap).map Prod.swap) := by
      rw [map_swap_swap]; exact hf.aestronglyMeasurable
    exact h1.comp_measurable measurable_swap
  have hswap_int : Integrable (fun p : 𝒴 × ℝ ↦ f p.swap) (π.map Prod.swap) :=
    (integrable_map_measure haesm measurable_swap.aemeasurable).mpr
      (by convert hf using 1; ext ⟨a, b⟩; rfl)
  have hswap : ∫ p, f p ∂π = ∫ p, f p.swap ∂(π.map Prod.swap) := by
    rw [integral_map (f := fun p : 𝒴 × ℝ ↦ f p.swap) measurable_swap.aemeasurable haesm]
    simp
  rw [hswap, ← condY_compProd π]
  have hf' : Integrable (fun p : 𝒴 × ℝ ↦ f p.swap) (π.snd ⊗ₘ condY π) := by
    rwa [condY_compProd π]
  exact Measure.integral_compProd hf'

/-- A `π.fst`-a.e. property holds `condY π y`-a.e. for `π.snd`-a.e. `y`. -/
theorem ae_condY_ae_of_ae_fst (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂π.fst, p x) :
    ∀ᵐ y ∂π.snd, ∀ᵐ x ∂condY π y, p x := by
  have hπ : ∀ᵐ q : ℝ × 𝒴 ∂((π.map Prod.swap).map Prod.swap), p q.1 := by
    rw [map_swap_swap]
    exact ae_of_ae_map measurable_fst.aemeasurable hp
  have hswap : ∀ᵐ q : 𝒴 × ℝ ∂(π.map Prod.swap), p q.2 :=
    ae_of_ae_map measurable_swap.aemeasurable hπ
  rw [← condY_compProd π] at hswap
  exact Measure.ae_ae_of_ae_compProd hswap

/-- Any `π.fst`-integrable function is `condY π y`-integrable for `π.snd`-a.e. `y`. -/
theorem ae_integrable_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ → ℝ} (hf : Integrable f π.fst) :
    ∀ᵐ y ∂π.snd, Integrable f (condY π y) := by
  have hsnd_map : (π.map Prod.swap).snd = π.fst := by
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_swap]
    rfl
  have hfπ : Integrable (fun p : 𝒴 × ℝ ↦ f p.2) (π.snd ⊗ₘ condY π) := by
    rw [condY_compProd π]
    have haesm : AEStronglyMeasurable (fun p : 𝒴 × ℝ ↦ f p.2) (π.map Prod.swap) := by
      have h1 : AEStronglyMeasurable f ((π.map Prod.swap).map Prod.snd) := by
        rw [← Measure.snd, hsnd_map]; exact hf.aestronglyMeasurable
      exact h1.comp_measurable measurable_snd
    exact (integrable_map_measure haesm measurable_swap.aemeasurable).mpr
      (by convert hf.comp_measurable measurable_fst using 1; ext ⟨a, b⟩; rfl)
  exact (Measure.integrable_compProd_iff hfπ.aestronglyMeasurable).mp hfπ |>.1

/-- Atom formula for `condY`: if `ν({y}) ≠ 0`, `π_{Y=y}(s) = ν({y})⁻¹ * π(s × {y})`. -/
theorem condY_apply_of_atom [MeasurableSingletonClass 𝒴] (π : Measure (ℝ × 𝒴))
    [IsProbabilityMeasure π] {y : 𝒴} (hy : π.snd {y} ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    condY π y s = (π.snd {y})⁻¹ * π (s ×ˢ {y}) := by
  have : IsProbabilityMeasure (π.map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩
  have hy' : (π.map Prod.swap).fst {y} ≠ 0 := by rwa [fst_map_swap]
  have h := Measure.condKernel_apply_of_ne_zero (ρ := π.map Prod.swap) hy' s
  rw [fst_map_swap] at h
  have hprod : (π.map Prod.swap) ({y} ×ˢ s) = π (s ×ˢ {y}) := by
    rw [Measure.map_apply measurable_swap ((measurableSet_singleton y).prod hs)]
    congr 1; ext ⟨a, b⟩; simp
  simpa [condY, hprod] using h

end CondYSetup

section CondXSetup

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- Regular conditional probability kernel `x ↦ π_{X=x}` of `Y` given `X = x`. -/
noncomputable def condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Kernel ℝ 𝒴 :=
  π.condKernel

/-- `condX π` is a Markov kernel. -/
instance instIsMarkovKernelCondX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    IsMarkovKernel (condX π) := by
  unfold condX; infer_instance

lemma condX_def (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    condX π = π.condKernel := by
  rw [condX]

/-- Disintegration `μ ⊗ₘ π_X = π`. -/
theorem condX_compProd (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    π.fst ⊗ₘ condX π = π :=
  Measure.disintegrate π π.condKernel

/-- Uniqueness of `condX π` up to `π.fst`-a.e. equality. -/
theorem condX_ae_eq_of_compProd (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {κ : Kernel ℝ 𝒴} [IsMarkovKernel κ] (h : π.fst ⊗ₘ κ = π) :
    ∀ᵐ x ∂π.fst, condX π x = κ x :=
  Kernel.ae_eq_of_compProd_eq ((condX_compProd π).trans h.symm)

/-- Disintegration of Lebesgue integrals via `condX`. -/
theorem lintegral_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ × 𝒴 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂π = ∫⁻ x, ∫⁻ y, f (x, y) ∂condX π x ∂π.fst := by
  conv_lhs => rw [← condX_compProd π]
  exact Measure.lintegral_compProd hf

/-- Symmetry of iterated Lebesgue integrals under `condX` and `condY`. -/
theorem lintegral_condX_eq_lintegral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ × 𝒴 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (x, y) ∂condX π x ∂π.fst = ∫⁻ y, ∫⁻ x, f (x, y) ∂condY π y ∂π.snd := by
  rw [← lintegral_condX π hf, lintegral_condY π hf]

/-- Rectangle measure via `condX`. -/
theorem measure_prod_eq_lintegral_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {s : Set ℝ} {t : Set 𝒴} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    π (s ×ˢ t) = ∫⁻ x in s, condX π x t ∂π.fst := by
  have h := lintegral_condX π (f := (s ×ˢ t).indicator 1)
    (measurable_const.indicator (hs.prod ht))
  rw [lintegral_indicator_one (hs.prod ht)] at h
  rw [h, ← lintegral_indicator hs]
  congr 1; ext x
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx]
    have heq : (fun y ↦ (s ×ˢ t).indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) = t.indicator 1 := by
      ext y; by_cases hy : y ∈ t <;> simp [hx, hy]
    rw [heq, lintegral_indicator_one ht]
  · simp [hx]

/-- Second marginal `ν(t)` as the `μ`-integral of `π_{X=x}(t)`. -/
theorem snd_eq_lintegral_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {t : Set 𝒴} (ht : MeasurableSet t) :
    π.snd t = ∫⁻ x, condX π x t ∂π.fst := by
  rw [Measure.snd_apply ht, ← univ_prod, measure_prod_eq_lintegral_condX π MeasurableSet.univ ht,
    Measure.restrict_univ]

/-- Disintegration of Bochner integrals via `condX`. -/
theorem integral_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ × 𝒴 → ℝ} (hf : Integrable f π) :
    ∫ p, f p ∂π = ∫ x, ∫ y, f (x, y) ∂condX π x ∂π.fst := by
  have hf' : Integrable f (π.fst ⊗ₘ condX π) := by rwa [condX_compProd π]
  conv_lhs => rw [← condX_compProd π]
  exact Measure.integral_compProd hf'

/-- Symmetry of iterated Bochner integrals under `condX` and `condY`. -/
theorem integral_condX_eq_integral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ × 𝒴 → ℝ} (hf : Integrable f π) :
    ∫ x, ∫ y, f (x, y) ∂condX π x ∂π.fst = ∫ y, ∫ x, f (x, y) ∂condY π y ∂π.snd := by
  rw [← integral_condX π hf, integral_condY π hf]

/-- A `π.snd`-a.e. property holds `condX π x`-a.e. for `π.fst`-a.e. `x`. -/
theorem ae_condX_ae_of_ae_snd (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {p : 𝒴 → Prop} (hp : ∀ᵐ y ∂π.snd, p y) :
    ∀ᵐ x ∂π.fst, ∀ᵐ y ∂condX π x, p y := by
  have hπ : ∀ᵐ q : ℝ × 𝒴 ∂π, p q.2 := ae_of_ae_map measurable_snd.aemeasurable hp
  rw [← condX_compProd π] at hπ
  exact Measure.ae_ae_of_ae_compProd hπ

/-- Any `π.snd`-integrable function is `condX π x`-integrable for `π.fst`-a.e. `x`. -/
theorem ae_integrable_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {g : 𝒴 → ℝ} (hg : Integrable g π.snd) :
    ∀ᵐ x ∂π.fst, Integrable g (condX π x) := by
  have hgπ : Integrable (fun p : ℝ × 𝒴 ↦ g p.2) (π.fst ⊗ₘ condX π) := by
    rw [condX_compProd π]
    exact hg.comp_measurable measurable_snd
  exact (Measure.integrable_compProd_iff hgπ.aestronglyMeasurable).mp hgπ |>.1

/-- For `g ∈ L¹(ν)`, `x ↦ ∫ g dπ_{X=x}` is `π.fst`-integrable. -/
theorem integrable_integral_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {g : 𝒴 → ℝ} (hg : Integrable g π.snd) :
    Integrable (fun x ↦ ∫ y, g y ∂condX π x) π.fst := by
  have hgπ : Integrable (fun p : ℝ × 𝒴 ↦ g p.2) (π.fst ⊗ₘ condX π) := by
    rw [condX_compProd π]
    exact hg.comp_measurable measurable_snd
  exact hgπ.integral_compProd

/-- Tower property for `condX`: `∫ (∫ g dπ_{X=x}) dμ = ∫ g dν`. -/
theorem integral_integral_condX (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {g : 𝒴 → ℝ} (hg : Integrable g π.snd) :
    ∫ x, ∫ y, g y ∂condX π x ∂π.fst = ∫ y, g y ∂π.snd := by
  have hgπ : Integrable (fun p : ℝ × 𝒴 ↦ g p.2) π := hg.comp_measurable measurable_snd
  rw [← integral_condX π hgπ]
  exact (integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable).symm

/-- Atom formula for `condX`: if `μ({x}) ≠ 0`, `π_{X=x}(s) = μ({x})⁻¹ * π({x} × s)`. -/
theorem condX_apply_of_atom (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {x : ℝ} (hx : π.fst {x} ≠ 0) (s : Set 𝒴) :
    condX π x s = (π.fst {x})⁻¹ * π ({x} ×ˢ s) :=
  Measure.condKernel_apply_of_ne_zero (ρ := π) hx s

end CondXSetup

section StructuralSets

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma eq_dirac_of_measure_singleton {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a : ℝ}
    (ha : ρ {a} = 1) : ρ = Measure.dirac a := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  have hcompl : ρ {a}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton a), ha, tsub_self]
  by_cases has : a ∈ s
  · simp only [indicator_of_mem has, Pi.one_apply]
    exact le_antisymm prob_le_one (ha ▸ measure_mono (singleton_subset_iff.mpr has))
  · simp only [indicator_of_notMem has]
    exact measure_mono_null (subset_compl_singleton_iff.mpr has) hcompl

private lemma bddBelow_Iic_eq_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    BddBelow {r : ℝ | ρ (Iic r) = 1} := by
  have ht := ProbabilityTheory.tendsto_cdf_atBot (μ := ρ)
  obtain ⟨r₀, hr₀⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨r₀, fun s hs ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h1 : ProbabilityTheory.cdf ρ s = 1 := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, hs]; simp
  have hmono : ProbabilityTheory.cdf ρ s ≤ ProbabilityTheory.cdf ρ r₀ :=
    ProbabilityTheory.monotone_cdf ρ hlt.le
  linarith

private lemma bddAbove_Iic_eq_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    BddAbove {r : ℝ | ρ (Iic r) = 0} := by
  have ht := ProbabilityTheory.tendsto_cdf_atTop (μ := ρ)
  obtain ⟨r₀, hr₀⟩ := (ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  refine ⟨r₀, fun s hs ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h0 : ProbabilityTheory.cdf ρ s = 0 := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, hs]; simp
  have hmono : ProbabilityTheory.cdf ρ r₀ ≤ ProbabilityTheory.cdf ρ s :=
    ProbabilityTheory.monotone_cdf ρ hlt.le
  linarith

private lemma sInf_mem_Iic_eq_one {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hne : {r : ℝ | ρ (Iic r) = 1}.Nonempty) :
    ρ (Iic (sInf {r : ℝ | ρ (Iic r) = 1})) = 1 := by
  set a := sInf {r : ℝ | ρ (Iic r) = 1}
  have hIic_eq : Iic a = ⋂ n : ℕ, Iic (a + 1 / ((n : ℝ) + 1)) := by
    ext z; simp only [mem_Iic, mem_iInter]
    constructor
    · intro hz n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hz
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      linarith [hz n]
  rw [hIic_eq]
  have hanti : Antitone (fun n : ℕ ↦ Iic (a + 1 / ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    simp only [mem_Iic] at hx ⊢
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    linarith
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop
    (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
  have hconst : (fun n : ℕ ↦ ρ (Iic (a + 1 / ((n : ℝ) + 1)))) = fun _ ↦ 1 := by
    ext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right a hpos)
    exact le_antisymm prob_le_one (hs ▸ measure_mono (Iic_subset_Iic.mpr hsa.le))
  change Tendsto (fun n : ℕ ↦ ρ (Iic (a + 1 / ((n : ℝ) + 1)))) atTop (𝓝 _) at hlim
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma isDirac_iff_forall_rat_zero_or_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (∃ x : ℝ, ρ = Measure.dirac x) ↔ ∀ q : ℚ, ρ (Iic (q : ℝ)) = 0 ∨ ρ (Iic (q : ℝ)) = 1 := by
  constructor
  · rintro ⟨x, rfl⟩ q
    by_cases h : x ≤ (q : ℝ)
    · right; rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem h]; rfl
    · left; rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem h]
  · intro hq
    set S : Set ℝ := {r : ℝ | ρ (Iic r) = 1}
    have hS_ne : S.Nonempty := by
      have ht := ProbabilityTheory.tendsto_cdf_atTop (μ := ρ)
      obtain ⟨r, hr⟩ := (ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
      obtain ⟨q, hqr⟩ := exists_rat_gt r
      refine ⟨(q : ℝ), ?_⟩
      rcases hq q with h0 | h1
      · exfalso
        have hc : ProbabilityTheory.cdf ρ (q : ℝ) = 0 := by
          rw [ProbabilityTheory.cdf_eq_real, Measure.real, h0]; simp
        have hmono : ProbabilityTheory.cdf ρ r ≤ ProbabilityTheory.cdf ρ (q : ℝ) :=
          ProbabilityTheory.monotone_cdf ρ hqr.le
        linarith
      · exact h1
    have hS_bdd : BddBelow S := bddBelow_Iic_eq_one ρ
    refine ⟨sInf S, ?_⟩
    set a := sInf S
    have h_Iio : ρ (Iio a) = 0 := by
      have hIio_eq : Iio a = ⋃ (q : ℚ) (_ : (q : ℝ) < a), Iic (q : ℝ) := by
        ext z; simp only [mem_Iio, mem_iUnion, mem_Iic, exists_prop]
        constructor
        · intro hz; obtain ⟨q, hzq, hqa⟩ := exists_rat_btwn hz; exact ⟨q, hqa, hzq.le⟩
        · rintro ⟨q, hqa, hzq⟩; exact hzq.trans_lt hqa
      rw [hIio_eq]
      refine measure_iUnion_null fun q ↦ measure_iUnion_null fun hqa ↦ ?_
      rcases hq q with h0 | h1
      · exact h0
      · exfalso; linarith [csInf_le hS_bdd h1]
    have h_Iic : ρ (Iic a) = 1 := sInf_mem_Iic_eq_one hS_ne
    have h_atom : ρ {a} = 1 := by
      have hdiff : Iic a \ Iio a = {a} := by ext z; simp [le_antisymm_iff]
      rw [← hdiff, measure_sdiff Iio_subset_Iic_self measurableSet_Iio.nullMeasurableSet
        (measure_ne_top ρ _), h_Iic, h_Iio, tsub_zero]
    exact eq_dirac_of_measure_singleton h_atom

/-- The set `D = {y ∈ 𝒴 | π_{Y=y} is a Dirac mass}`. -/
def diracSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Set 𝒴 :=
  {y | ∃ x : ℝ, condY π y = Measure.dirac x}

@[simp]
lemma mem_diracSet_iff (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] {y : 𝒴} :
    y ∈ diracSet π ↔ ∃ x : ℝ, condY π y = Measure.dirac x := Iff.rfl

/-- The Dirac set `D` is Borel measurable. -/
theorem measurableSet_diracSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    MeasurableSet (diracSet π) := by
  have heq : diracSet π =
      ⋂ q : ℚ, ({y | condY π y (Iic (q : ℝ)) = 0} ∪ {y | condY π y (Iic (q : ℝ)) = 1}) := by
    ext y
    simp only [mem_diracSet_iff, mem_iInter, mem_union, mem_ofPred_eq]
    exact isDirac_iff_forall_rat_zero_or_one (condY π y)
  rw [heq]
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.union ?_ ?_
  · exact (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 0)
  · exact (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 1)

/-- Canonical measurable map `φ : 𝒴 → ℝ` sending each `y ∈ D` to the atom of `π_{Y=y}`. -/
noncomputable def diracCenter (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (y : 𝒴) : ℝ :=
  sInf {r : ℝ | condY π y (Iic r) = 1}

/-- On `D`, `π_{Y=y} = δ_{diracCenter π y}`. -/
theorem condY_eq_dirac_diracCenter (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {y : 𝒴} (hy : y ∈ diracSet π) :
    condY π y = Measure.dirac (diracCenter π y) := by
  obtain ⟨x, hx⟩ := hy
  have hset : {r : ℝ | condY π y (Iic r) = 1} = Ici x := by
    ext r
    simp only [mem_ofPred_eq, hx, Measure.dirac_apply' _ measurableSet_Iic, indicator_apply,
      Pi.one_apply, mem_Iic, mem_Ici]
    by_cases hxr : x ≤ r <;> simp [hxr]
  have hc : diracCenter π y = x := by rw [diracCenter, hset, csInf_Ici]
  rw [hc, hx]

/-- Uniqueness of `diracCenter`: if `π_{Y=y} = δ_x`, then `diracCenter π y = x`. -/
theorem diracCenter_eq_of_condY_eq_dirac (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {y : 𝒴} {x : ℝ} (h : condY π y = Measure.dirac x) :
    diracCenter π y = x := by
  have h1 := condY_eq_dirac_diracCenter π ⟨x, h⟩
  rw [h] at h1
  have hsing := congrArg (fun μ : Measure ℝ ↦ μ {x}) h1
  rw [Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x)] at hsing
  by_contra hne
  simp [hne] at hsing

/-- `diracCenter π` is Borel measurable on `𝒴`. -/
theorem measurable_diracCenter (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    Measurable (diracCenter π) := by
  set E : Set 𝒴 := ⋃ n : ℕ, {y | condY π y (Iic (n : ℝ)) = 1}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun n ↦
      (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 1)
  have hE_iff : ∀ y, y ∈ E ↔ {r : ℝ | condY π y (Iic r) = 1}.Nonempty := by
    intro y
    simp only [E, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, hn⟩
    · rintro ⟨r, hr⟩
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, le_antisymm prob_le_one (hr ▸ measure_mono (Iic_subset_Iic.mpr hn))⟩
  refine measurable_of_Iic fun r ↦ ?_
  have hpre : diracCenter π ⁻¹' Iic r =
      (E ∩ {y | condY π y (Iic r) = 1}) ∪ (if 0 ≤ r then Eᶜ else ∅) := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq]
    by_cases hyE : y ∈ E
    · have hne : {s : ℝ | condY π y (Iic s) = 1}.Nonempty := (hE_iff y).mp hyE
      have hnot : y ∉ (if 0 ≤ r then Eᶜ else ∅) := by
        split_ifs <;> simp [hyE]
      simp only [hyE, true_and, hnot, or_false]
      constructor
      · intro hle
        exact le_antisymm prob_le_one
          ((sInf_mem_Iic_eq_one hne) ▸ measure_mono (Iic_subset_Iic.mpr hle))
      · intro hr1
        exact csInf_le (bddBelow_Iic_eq_one (condY π y)) hr1
    · have hemp : {s : ℝ | condY π y (Iic s) = 1} = ∅ :=
        not_nonempty_iff_eq_empty.mp (mt (hE_iff y).mpr hyE)
      have h0 : diracCenter π y = 0 := by rw [diracCenter, hemp, Real.sInf_empty]
      rw [h0]
      by_cases hr0 : 0 ≤ r <;> simp [hyE, hr0]
  rw [hpre]
  refine (hE_meas.inter ((Kernel.measurable_coe (condY π) measurableSet_Iic)
    (measurableSet_singleton 1))).union ?_
  split_ifs
  · exact hE_meas.compl
  · exact MeasurableSet.empty

private noncomputable def condYEssInf (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (y : 𝒴) :
    ℝ :=
  sSup {r : ℝ | condY π y (Iic r) = 0}

private lemma measurable_condYEssInf (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    Measurable (condYEssInf π) := by
  set E : Set 𝒴 := ⋃ n : ℕ, {y | condY π y (Iic (-(n : ℝ))) = 0}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun n ↦
      (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 0)
  have hE_iff : ∀ y, y ∈ E ↔ {r : ℝ | condY π y (Iic r) = 0}.Nonempty := by
    intro y
    simp only [E, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨-(n : ℝ), hn⟩
    · rintro ⟨r, hr⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-r)
      refine ⟨n, le_antisymm ?_ zero_le⟩
      calc condY π y (Iic (-(n : ℝ))) ≤ condY π y (Iic r) :=
            measure_mono (Iic_subset_Iic.mpr (by linarith))
        _ = 0 := hr
  refine measurable_of_Ioi fun r ↦ ?_
  have hpre : condYEssInf π ⁻¹' Ioi r =
      (E ∩ ⋃ k : ℕ, {y | condY π y (Iic (r + 1 / ((k : ℝ) + 1))) = 0}) ∪
      (if r < 0 then Eᶜ else ∅) := by
    ext y
    simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    by_cases hyE : y ∈ E
    · have hne : {s : ℝ | condY π y (Iic s) = 0}.Nonempty := (hE_iff y).mp hyE
      have hnot : y ∉ (if r < 0 then Eᶜ else ∅) := by
        split_ifs <;> simp [hyE]
      simp only [hyE, true_and, hnot, or_false]
      constructor
      · intro hlt
        obtain ⟨s, hs0, hrs⟩ := exists_lt_of_lt_csSup hne hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hrs)
        refine ⟨k, le_antisymm ?_ zero_le⟩
        calc condY π y (Iic (r + 1 / ((k : ℝ) + 1))) ≤ condY π y (Iic s) :=
              measure_mono (Iic_subset_Iic.mpr (by linarith))
          _ = 0 := hs0
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact lt_of_lt_of_le (lt_add_of_pos_right r hpos)
          (le_csSup (bddAbove_Iic_eq_zero (condY π y)) hk)
    · have hemp : {s : ℝ | condY π y (Iic s) = 0} = ∅ :=
        not_nonempty_iff_eq_empty.mp (mt (hE_iff y).mpr hyE)
      have h0 : condYEssInf π y = 0 := by rw [condYEssInf, hemp, Real.sSup_empty]
      rw [h0]
      by_cases hr0 : r < 0 <;> simp [hyE, hr0]
  rw [hpre]
  refine (hE_meas.inter (MeasurableSet.iUnion fun k ↦
    (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 0))).union ?_
  split_ifs
  · exact hE_meas.compl
  · exact MeasurableSet.empty

/-- The set `D_ε = {y ∈ 𝒴 | ∃ x₀ ∈ ℝ, π_{Y=y}((x₀, x₀ + ε]) = 1}`. -/
def smallSupportSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (ε : ℝ) : Set 𝒴 :=
  {y | ∃ x₀ : ℝ, condY π y (Ioc x₀ (x₀ + ε)) = 1}

@[simp]
lemma mem_smallSupportSet_iff (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] {ε : ℝ} {y : 𝒴} :
    y ∈ smallSupportSet π ε ↔ ∃ x₀ : ℝ, condY π y (Ioc x₀ (x₀ + ε)) = 1 := Iff.rfl

/-- Every Dirac conditional law lies in `D_ε` for all `ε > 0`. -/
theorem diracSet_subset_smallSupportSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε) : diracSet π ⊆ smallSupportSet π ε := by
  rintro y ⟨x, hx⟩
  refine ⟨x - ε / 2, ?_⟩
  rw [hx, Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_mem]
  · rfl
  · exact ⟨by linarith, by linarith⟩

/-- For every `ε > 0`, the set `D_ε` is Borel measurable. -/
theorem measurableSet_smallSupportSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε) : MeasurableSet (smallSupportSet π ε) := by
  set E₀ : Set 𝒴 := ⋃ n : ℕ, {y | condY π y (Iic (-(n : ℝ))) = 0}
  set E₁ : Set 𝒴 := ⋃ n : ℕ, {y | condY π y (Iic (n : ℝ)) = 1}
  have hE₀ : MeasurableSet E₀ := MeasurableSet.iUnion fun n ↦
    (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 0)
  have hE₁ : MeasurableSet E₁ := MeasurableSet.iUnion fun n ↦
    (Kernel.measurable_coe (condY π) measurableSet_Iic) (measurableSet_singleton 1)
  set a : 𝒴 → ℝ := condYEssInf π
  set b : 𝒴 → ℝ := diracCenter π
  have ha_meas : Measurable a := measurable_condYEssInf π
  have hb_meas : Measurable b := measurable_diracCenter π
  have h_eval_meas : Measurable (fun y ↦ condY π y (Iic (a y))) := by
    have hset : MeasurableSet {p : 𝒴 × ℝ | p.2 ≤ a p.1} :=
      measurableSet_le measurable_snd (ha_meas.comp measurable_fst)
    have hfun : Measurable (Function.uncurry fun y x ↦
        ({p : 𝒴 × ℝ | p.2 ≤ a p.1}).indicator (1 : 𝒴 × ℝ → ℝ≥0∞) (y, x)) :=
      measurable_const.indicator hset
    have hlint := Measurable.lintegral_kernel_prod_right (κ := condY π) hfun
    convert hlint using 1
    ext y
    have hslice : (fun x : ℝ ↦
        ({p : 𝒴 × ℝ | p.2 ≤ a p.1}).indicator (1 : 𝒴 × ℝ → ℝ≥0∞) (y, x)) =
        (Iic (a y)).indicator 1 := by
      ext x; by_cases hx : x ≤ a y <;> simp [hx]
    rw [hslice, lintegral_indicator_one measurableSet_Iic]
  have heq : smallSupportSet π ε =
      E₀ ∩ E₁ ∩
        ({y | b y - ε < a y} ∪
          ({y | b y - ε = a y} ∩ {y | condY π y (Iic (a y)) = 0})) := by
    ext y
    simp only [mem_smallSupportSet_iff, mem_inter_iff, mem_union, mem_ofPred_eq]
    have hIoc_iff : ∀ x₀ : ℝ, condY π y (Ioc x₀ (x₀ + ε)) = 1 ↔
        condY π y (Iic x₀) = 0 ∧ condY π y (Iic (x₀ + ε)) = 1 := by
      intro x₀
      have hsub : Iic x₀ ⊆ Iic (x₀ + ε) := Iic_subset_Iic.mpr (by linarith)
      have hdiff : Iic (x₀ + ε) \ Iic x₀ = Ioc x₀ (x₀ + ε) := by ext z; simp
      constructor
      · intro h1
        have hle : condY π y (Iic (x₀ + ε)) = 1 :=
          le_antisymm prob_le_one (h1 ▸ measure_mono Ioc_subset_Iic_self)
        have h0 : condY π y (Iic x₀) = 0 := by
          have hd : condY π y (Iic (x₀ + ε)) - condY π y (Iic x₀) = 1 := by
            rw [← measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
              hdiff, h1]
          rw [hle] at hd
          by_contra hne
          exact (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne).ne hd
        exact ⟨h0, hle⟩
      · rintro ⟨h0, h1⟩
        rw [← hdiff, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
          h1, h0, tsub_zero]
    have hE₀_iff : y ∈ E₀ ↔ {r : ℝ | condY π y (Iic r) = 0}.Nonempty := by
      simp only [E₀, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨-(n : ℝ), hn⟩
      · rintro ⟨r, hr⟩
        obtain ⟨n, hn⟩ := exists_nat_ge (-r)
        exact ⟨n, le_antisymm ((measure_mono (Iic_subset_Iic.mpr (by linarith))).trans hr.le)
          zero_le⟩
    have hE₁_iff : y ∈ E₁ ↔ {r : ℝ | condY π y (Iic r) = 1}.Nonempty := by
      simp only [E₁, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, hn⟩
      · rintro ⟨r, hr⟩
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact ⟨n, le_antisymm prob_le_one (hr ▸ measure_mono (Iic_subset_Iic.mpr hn))⟩
    constructor
    · rintro ⟨x₀, hx₀⟩
      obtain ⟨h0, h1⟩ := (hIoc_iff x₀).mp hx₀
      have hy0 : y ∈ E₀ := hE₀_iff.mpr ⟨x₀, h0⟩
      have hy1 : y ∈ E₁ := hE₁_iff.mpr ⟨x₀ + ε, h1⟩
      have hxa : x₀ ≤ a y := le_csSup (bddAbove_Iic_eq_zero (condY π y)) h0
      have hbx : b y ≤ x₀ + ε := csInf_le (bddBelow_Iic_eq_one (condY π y)) h1
      refine ⟨⟨hy0, hy1⟩, ?_⟩
      rcases lt_or_eq_of_le (show b y - ε ≤ a y by linarith) with hlt | heq'
      · exact Or.inl hlt
      · right
        have hx₀a : x₀ = a y := by linarith
        exact ⟨heq', hx₀a ▸ h0⟩
    · rintro ⟨⟨hy0, hy1⟩, hlt | ⟨heq', ha0⟩⟩
      · have hne0 : {r : ℝ | condY π y (Iic r) = 0}.Nonempty := hE₀_iff.mp hy0
        have hne1 : {r : ℝ | condY π y (Iic r) = 1}.Nonempty := hE₁_iff.mp hy1
        obtain ⟨x₀, hx₀0, hbx₀⟩ := exists_lt_of_lt_csSup hne0 hlt
        refine ⟨x₀, (hIoc_iff x₀).mpr ⟨hx₀0, ?_⟩⟩
        have hb1 : condY π y (Iic (b y)) = 1 := sInf_mem_Iic_eq_one hne1
        exact le_antisymm prob_le_one
          (hb1 ▸ measure_mono (Iic_subset_Iic.mpr (by linarith)))
      · have hne1 : {r : ℝ | condY π y (Iic r) = 1}.Nonempty := hE₁_iff.mp hy1
        refine ⟨a y, (hIoc_iff (a y)).mpr ⟨ha0, ?_⟩⟩
        have hba : a y + ε = b y := by linarith
        rw [hba]
        exact sInf_mem_Iic_eq_one hne1
  rw [heq]
  refine (hE₀.inter hE₁).inter ?_
  refine (measurableSet_lt (hb_meas.sub measurable_const) ha_meas).union ?_
  exact (measurableSet_eq_fun (hb_meas.sub measurable_const) ha_meas).inter
    (h_eval_meas (measurableSet_singleton 0))

/-- A measure is discrete if it is supported on a countable set. -/
def IsDiscreteMeasure {α : Type*} [MeasurableSpace α] (ρ : Measure α) : Prop :=
  ∃ S : Set α, S.Countable ∧ ρ Sᶜ = 0

lemma isDiscreteMeasure_def {α : Type*} [MeasurableSpace α] (ρ : Measure α) :
    IsDiscreteMeasure ρ ↔ ∃ S : Set α, S.Countable ∧ ρ Sᶜ = 0 := Iff.rfl

end StructuralSets

section NonAtomicSetAndProperties

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- The Borel set `C = {x ∈ ℝ | μ({x}) + π_{X=x}(D) = 0}`. -/
def nonAtomicZeroDiracSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Set ℝ :=
  {x | π.fst {x} + condX π x (diracSet π) = 0}

@[simp]
lemma mem_nonAtomicZeroDiracSet_iff (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] {x : ℝ} :
    x ∈ nonAtomicZeroDiracSet π ↔ π.fst {x} = 0 ∧ condX π x (diracSet π) = 0 := by
  simp [nonAtomicZeroDiracSet]

/-- The set `C` is Borel measurable. -/
theorem measurableSet_nonAtomicZeroDiracSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    MeasurableSet (nonAtomicZeroDiracSet π) := by
  have heq : nonAtomicZeroDiracSet π =
      {x | π.fst {x} = 0} ∩ {x | condX π x (diracSet π) = 0} := by
    ext x; simp
  rw [heq]
  have hcnt : {x : ℝ | 0 < π.fst {x}}.Countable := by
    have h := Measure.countable_meas_level_set_pos (μ := π.fst) (g := id) measurable_id
    convert h using 1
    ext x
    have hs : ({x} : Set ℝ) = {a : ℝ | id a = x} := by ext a; simp
    simp only [mem_ofPred_eq, hs]
  have hatoms : MeasurableSet {x : ℝ | 0 < π.fst {x}} := hcnt.measurableSet
  have h1 : MeasurableSet {x : ℝ | π.fst {x} = 0} := by
    have : {x : ℝ | π.fst {x} = 0} = {x : ℝ | 0 < π.fst {x}}ᶜ := by
      ext x; simp [pos_iff_ne_zero]
    rw [this]; exact hatoms.compl
  have h2 : MeasurableSet {x : ℝ | condX π x (diracSet π) = 0} :=
    (Kernel.measurable_coe (condX π) (measurableSet_diracSet π)) (measurableSet_singleton 0)
  exact h1.inter h2

/-- Condition `(D)`: `μ`-a.e., `π_{X=x}(D) > 0`. -/
def HasDiracCond (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Prop :=
  ∀ᵐ x ∂π.fst, 0 < condX π x (diracSet π)

lemma hasDiracCond_def (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasDiracCond π ↔ ∀ᵐ x ∂π.fst, 0 < condX π x (diracSet π) := Iff.rfl

/-- Representation property `(R_+)`: every non-negative `f ∈ L¹(μ)` is
represented as `f(x) = ∫ g(y) π_{X=x}(dy)` `μ`-a.e. for some measurable non-negative `g ∈ L¹(ν)`. -/
def HasRepPlus (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Prop :=
  ∀ f : ℝ → ℝ, Integrable f π.fst → (∀ᵐ x ∂π.fst, 0 ≤ f x) →
    ∃ g : 𝒴 → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
      ∀ᵐ x ∂π.fst, f x = ∫ y, g y ∂condX π x

lemma hasRepPlus_def (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasRepPlus π ↔
      ∀ f : ℝ → ℝ, Integrable f π.fst → (∀ᵐ x ∂π.fst, 0 ≤ f x) →
        ∃ g : 𝒴 → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
          ∀ᵐ x ∂π.fst, f x = ∫ y, g y ∂condX π x := Iff.rfl

/-- Representation property `(R)`: surjectivity without sign constraint. -/
def HasRep (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : Prop :=
  ∀ f : ℝ → ℝ, Integrable f π.fst →
    ∃ g : 𝒴 → ℝ, Measurable g ∧ Integrable g π.snd ∧
      ∀ᵐ x ∂π.fst, f x = ∫ y, g y ∂condX π x

lemma hasRep_def (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasRep π ↔
      ∀ f : ℝ → ℝ, Integrable f π.fst →
        ∃ g : 𝒴 → ℝ, Measurable g ∧ Integrable g π.snd ∧
          ∀ᵐ x ∂π.fst, f x = ∫ y, g y ∂condX π x := Iff.rfl

end NonAtomicSetAndProperties

end Papers.arxiv_2508_02416
