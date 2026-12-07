module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhun Park, Insung Kong, Yongchan Choi,
   Chanmoo Park, Yongdai Kim, "Tensor Product Neural Networks for Functional ANOVA Model",
   arXiv:2502.15215 (v5), https://arxiv.org/abs/2502.15215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Finset.Update
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functional ANOVA Models, Sum-to-Zero Condition, and Tensor Product Neural Networks

Foundational definitions and basic structural properties for Park–Kong–Choi–Park–Kim,
"Tensor Product Neural Networks for Functional ANOVA Model" (`arXiv:2502.15215v5`).

## Main declarations

* `Papers.«arxiv-2502.15215».gaModel`: generalized additive model of order `d`
  ($\mathrm{GA}^d\mathrm{M}$).
* `Papers.«arxiv-2502.15215».SumToZero`: the sum-to-zero identifiability constraint
  (`\label{identfiable cond}`).
* `Papers.«arxiv-2502.15215».marginalIntegral`, `Papers.«arxiv-2502.15215».AllMarginalIntegrable`:
  finite-dimensional marginal Bochner integration over subsets of product coordinates.
* `Papers.«arxiv-2502.15215».tpnnEta`, `Papers.«arxiv-2502.15215».tpnnC`,
  `Papers.«arxiv-2502.15215».tpnnBasis1D`, `Papers.«arxiv-2502.15215».tpnnBasis`,
  `Papers.«arxiv-2502.15215».tpnnComponent`, `Papers.«arxiv-2502.15215».anovaTPNN`:
  Tensor Product Neural Networks (`\label{sec:ANOVA NODE}`).
* `Papers.«arxiv-2502.15215».nbmTPNN`, `Papers.«arxiv-2502.15215».gamTPNN`:
  Neural Basis Model TPNN (`\label{app:NBM_exp}`) and unconstrained GAM-TPNN
  (`\label{app:GAM-NODE}`).
* Structural properties: sum-to-zero satisfaction (`sumToZero_tpnnBasis`, `sumToZero_tpnnComponent`,
  `sumToZero_nbmTPNN`), global boundedness (`abs_tpnnBasis1D_le`, `abs_tpnnBasis_le`),
  continuity, and monotonicity under sign-constrained weights (`\label{sec:monotone}`).

## Source correspondence

* Section 2.2 (`Functional ANOVA model`): `gaModel`.
* Section 3.1 (`\label{identfiable cond}`): `SumToZero`.
* Section 3.2 (`\label{sec:ANOVA NODE}`): `tpnnEta`, `tpnnC`, `tpnnBasis1D`, `tpnnBasis`,
  `tpnnComponent`, `anovaTPNN`, `sumToZero_tpnnBasis`, `sumToZero_tpnnComponent`.
* Section 3.4 (`\label{app:NBM_exp}`): `nbmTPNN`, `sumToZero_nbmTPNN`.
* Section 4.7 (`\label{sec:monotone}`): `strictAnti_tpnnBasis1D`,
  `monotone_tpnnComponent1D_of_nonpos`, `antitone_tpnnComponent1D_of_nonneg`.
* Appendix E (`\label{app:GAM-NODE}`): `gamTPNN`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_15215

section FunctionalAnova

/-- A generalized additive model of interaction order at most `d` ($\mathrm{GA}^d\mathrm{M}$):
$f(\mathbf{x}) = \beta_0 + \sum_{S \subseteq [p],\, |S| \le d} f_S(\mathbf{x}_S)$. -/
def gaModel {p : ℕ} (d : ℕ) (β₀ : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (x : Fin p → ℝ) : ℝ :=
  β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d),
    f S (S.restrict x)

/-- Definitional unfolding of `gaModel`. -/
lemma gaModel_def {p : ℕ} (d : ℕ) (β₀ : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    gaModel d β₀ f = fun x ↦ β₀ +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d),
        f S (S.restrict x) := rfl

/-- Pointwise evaluation of `gaModel`. -/
@[simp]
lemma gaModel_apply {p : ℕ} (d : ℕ) (β₀ : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (x : Fin p → ℝ) :
    gaModel d β₀ f x = β₀ +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d),
        f S (S.restrict x) := rfl

/-- The sum-to-zero identifiability condition (`\label{identfiable cond}`) for a component
function `fS : (S → ℝ) → ℝ` with respect to feature domains `X` and marginal probability
measures `μ`: for every `j ∈ S` and every fixing of the other coordinates `z` in `X_{S \ {j}}`,
$\int_{\mathcal{X}_j} f_S(\mathbf{x}_{S \setminus \{j\}} = \mathbf{z}, x_j)\, \mu_j(dx_j) = 0$. -/
def SumToZero {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    (S : Finset (Fin p)) (fS : (S → ℝ) → ℝ) : Prop :=
  ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
    ∫ t in X j.1, fS (Function.update z j t) ∂(μ j.1) = 0

/-- Definitional unfolding of `SumToZero`. -/
lemma sumToZero_def {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    (S : Finset (Fin p)) (fS : (S → ℝ) → ℝ) :
    SumToZero X μ S fS ↔
      ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
        ∫ t in X j.1, fS (Function.update z j t) ∂(μ j.1) = 0 :=
  Iff.rfl

/-- Characterization of `SumToZero` for rewriting. -/
@[simp]
lemma sumToZero_iff {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    (S : Finset (Fin p)) (fS : (S → ℝ) → ℝ) :
    SumToZero X μ S fS ↔
      ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
        ∫ t in X j.1, fS (Function.update z j t) ∂(μ j.1) = 0 :=
  Iff.rfl

/-- When `μ j` is supported on `X j` (`μ j (X j)ᶜ = 0`), the set integral over `X j` equals
the full integral over `ℝ`. -/
lemma setIntegral_eq_integral_of_measure_compl_eq_zero {μ₀ : Measure ℝ} {s : Set ℝ}
    (hs : μ₀ sᶜ = 0) (g : ℝ → ℝ) :
    ∫ t in s, g t ∂μ₀ = ∫ t, g t ∂μ₀ := by
  have hae : ∀ᵐ t ∂μ₀, t ∈ s := mem_ae_iff.mpr hs
  rw [Measure.restrict_eq_self_of_ae_mem hae]

/-- Under `SumToZero` and support `μ j (X j)ᶜ = 0`, the full integral along coordinate `j` is
zero. -/
lemma integral_update_eq_zero_of_sumToZero {p : ℕ} {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ}
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) {S : Finset (Fin p)} {fS : (S → ℝ) → ℝ}
    (hf : SumToZero X μ S fS) (j : S) {z : S → ℝ} (hz : ∀ i : S, i ≠ j → z i ∈ X i.1) :
    ∫ t, fS (Function.update z j t) ∂(μ j.1) = 0 := by
  rw [← setIntegral_eq_integral_of_measure_compl_eq_zero (hsupp j.1)]
  exact hf j z hz

/-- Every function on the empty index set vacuously satisfies `SumToZero`. -/
lemma sumToZero_empty {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    (f0 : ((∅ : Finset (Fin p)) → ℝ) → ℝ) : SumToZero X μ ∅ f0 :=
  fun j ↦ (Finset.notMem_empty j.1 j.2).elim

/-- The zero component satisfies `SumToZero`. -/
lemma sumToZero_zero {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    (S : Finset (Fin p)) : SumToZero X μ S (0 : (S → ℝ) → ℝ) := by
  intro j z _
  simp

/-- Scalar multiples preserve `SumToZero`. -/
lemma sumToZero_smul {p : ℕ} {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ}
    {S : Finset (Fin p)} {fS : (S → ℝ) → ℝ} (c : ℝ) (hf : SumToZero X μ S fS) :
    SumToZero X μ S (fun z ↦ c * fS z) := by
  intro j z hz
  simp_rw [integral_const_mul, hf j z hz, mul_zero]

/-- Negation preserves `SumToZero`. -/
lemma sumToZero_neg {p : ℕ} {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ}
    {S : Finset (Fin p)} {fS : (S → ℝ) → ℝ} (hf : SumToZero X μ S fS) :
    SumToZero X μ S (-fS) := by
  intro j z hz
  simp only [Pi.neg_apply, integral_neg, hf j z hz, neg_zero]

/-- Sums of slice-integrable `SumToZero` components satisfy `SumToZero`. -/
lemma sumToZero_add {p : ℕ} {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ}
    {S : Finset (Fin p)} {f₁ f₂ : (S → ℝ) → ℝ}
    (hf₁ : SumToZero X μ S f₁) (hf₂ : SumToZero X μ S f₂)
    (hi₁ : ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
      IntegrableOn (fun t ↦ f₁ (Function.update z j t)) (X j.1) (μ j.1))
    (hi₂ : ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
      IntegrableOn (fun t ↦ f₂ (Function.update z j t)) (X j.1) (μ j.1)) :
    SumToZero X μ S (f₁ + f₂) := by
  intro j z hz
  simp only [Pi.add_apply]
  rw [integral_add (hi₁ j z hz) (hi₂ j z hz), hf₁ j z hz, hf₂ j z hz, add_zero]

/-- Differences of slice-integrable `SumToZero` components satisfy `SumToZero`. -/
lemma sumToZero_sub {p : ℕ} {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ}
    {S : Finset (Fin p)} {f₁ f₂ : (S → ℝ) → ℝ}
    (hf₁ : SumToZero X μ S f₁) (hf₂ : SumToZero X μ S f₂)
    (hi₁ : ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
      IntegrableOn (fun t ↦ f₁ (Function.update z j t)) (X j.1) (μ j.1))
    (hi₂ : ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
      IntegrableOn (fun t ↦ f₂ (Function.update z j t)) (X j.1) (μ j.1)) :
    SumToZero X μ S (f₁ - f₂) := by
  intro j z hz
  simp only [Pi.sub_apply]
  rw [integral_sub (hi₁ j z hz) (hi₂ j z hz), hf₁ j z hz, hf₂ j z hz, sub_zero]

/-- Finite linear combinations of slice-integrable `SumToZero` components satisfy `SumToZero`. -/
lemma sumToZero_finset_sum {p : ℕ} {κ : Type*} (s : Finset κ)
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} {S : Finset (Fin p)}
    {f : κ → (S → ℝ) → ℝ}
    (hf : ∀ k ∈ s, SumToZero X μ S (f k))
    (hi : ∀ k ∈ s, ∀ j : S, ∀ z : S → ℝ, (∀ i : S, i ≠ j → z i ∈ X i.1) →
      IntegrableOn (fun t ↦ f k (Function.update z j t)) (X j.1) (μ j.1)) :
    SumToZero X μ S (fun z ↦ ∑ k ∈ s, f k z) := by
  intro j z hz
  rw [integral_finsetSum s (fun k hk ↦ hi k hk j z hz)]
  exact Finset.sum_eq_zero fun k hk ↦ hf k hk j z hz

end FunctionalAnova

section MarginalIntegral

variable {ι : Type*} [DecidableEq ι]

/-- Bochner integral of `h : (ι → ℝ) → ℝ` over the coordinate subset `V : Finset ι`, holding
coordinates outside `V` fixed at `x`. -/
def marginalIntegral (μ : ι → Measure ℝ) (V : Finset ι)
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ y : V → ℝ, h (Function.updateFinset x V y) ∂Measure.pi (fun v : V ↦ μ v.1)

/-- Definitional unfolding of `marginalIntegral`. -/
lemma marginalIntegral_def (μ : ι → Measure ℝ) (V : Finset ι) (h : (ι → ℝ) → ℝ) :
    marginalIntegral μ V h =
      fun x ↦ ∫ y : V → ℝ, h (Function.updateFinset x V y) ∂Measure.pi (fun v : V ↦ μ v.1) :=
  rfl

/-- Pointwise evaluation of `marginalIntegral`. -/
lemma marginalIntegral_apply (μ : ι → Measure ℝ) (V : Finset ι)
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    marginalIntegral μ V h x =
      ∫ y : V → ℝ, h (Function.updateFinset x V y) ∂Measure.pi (fun v : V ↦ μ v.1) :=
  rfl

/-- Integrating over the empty coordinate set returns `h x`. -/
@[simp]
lemma marginalIntegral_empty (μ : ι → Measure ℝ) (h : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    marginalIntegral μ ∅ h x = h x := by
  have : IsEmpty (↥(∅ : Finset ι)) := ⟨fun ⟨_, h⟩ ↦ Finset.notMem_empty _ h⟩
  simp [marginalIntegral_apply, measureReal_def]

/-- Marginal integral over a singleton `{i}` reduces to the single-variable integral along `i`. -/
lemma marginalIntegral_singleton (μ : ι → Measure ℝ) (i : ι)
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    marginalIntegral μ {i} h x = ∫ t, h (Function.update x i t) ∂(μ i) := by
  let e : (↥({i} : Finset ι) → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique fun _ ↦ ℝ
  have hmp : MeasurePreserving e (Measure.pi fun v : ({i} : Finset ι) ↦ μ v.1) (μ i) :=
    measurePreserving_piUnique fun v : ({i} : Finset ι) ↦ μ v.1
  rw [marginalIntegral_apply, ← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  apply congrArg h
  ext k
  by_cases hk : k = i
  · subst hk
    simp only [Function.updateFinset, e, MeasurableEquiv.piUnique, MeasurableEquiv.coe_mk,
      Equiv.piUnique_apply, Function.update_self]
    split_ifs with hmem
    · exact congrArg t (Subsingleton.elim _ _)
    · exact absurd (Finset.mem_singleton_self k) hmem
  · simp [Function.updateFinset, hk]

/-- Marginal integral depends only on coordinates outside `V`. -/
lemma marginalIntegral_congr (μ : ι → Measure ℝ) (V : Finset ι) (h : (ι → ℝ) → ℝ)
    {x y : ι → ℝ} (hxy : ∀ i ∉ V, x i = y i) :
    marginalIntegral μ V h x = marginalIntegral μ V h y := by
  simp only [marginalIntegral_apply]
  congr 1 with z
  congr 1
  ext i
  by_cases hi : i ∈ V
  · simp [Function.updateFinset, hi]
  · simp [Function.updateFinset, hi, hxy i hi]

/-- Integrating a constant over probability marginals returns the constant. -/
lemma marginalIntegral_const (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (V : Finset ι) (c : ℝ) (x : ι → ℝ) :
    marginalIntegral μ V (fun _ ↦ c) x = c := by
  simp [marginalIntegral_apply]

/-- Marginal integral of a sum equals the sum of marginal integrals under slice integrability. -/
lemma marginalIntegral_add (μ : ι → Measure ℝ) (V : Finset ι) {h₁ h₂ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hi₁ : Integrable (fun y : V → ℝ ↦ h₁ (Function.updateFinset x V y))
      (Measure.pi fun v : V ↦ μ v.1))
    (hi₂ : Integrable (fun y : V → ℝ ↦ h₂ (Function.updateFinset x V y))
      (Measure.pi fun v : V ↦ μ v.1)) :
    marginalIntegral μ V (fun z ↦ h₁ z + h₂ z) x =
      marginalIntegral μ V h₁ x + marginalIntegral μ V h₂ x :=
  integral_add hi₁ hi₂

/-- Marginal integral commutes with scalar multiplication. -/
lemma marginalIntegral_smul (μ : ι → Measure ℝ) (V : Finset ι) (c : ℝ)
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    marginalIntegral μ V (fun z ↦ c * h z) x = c * marginalIntegral μ V h x :=
  integral_const_mul c _

/-- Marginal integral commutes with finite sums under slice integrability. -/
lemma marginalIntegral_finset_sum {κ : Type*} (s : Finset κ) (μ : ι → Measure ℝ) (V : Finset ι)
    {h : κ → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hi : ∀ k ∈ s, Integrable (fun y : V → ℝ ↦ h k (Function.updateFinset x V y))
      (Measure.pi fun v : V ↦ μ v.1)) :
    marginalIntegral μ V (fun z ↦ ∑ k ∈ s, h k z) x =
      ∑ k ∈ s, marginalIntegral μ V (h k) x := by
  simp only [marginalIntegral_apply]
  exact integral_finsetSum s hi

/-- Pointwise slice integrability across all coordinate subsets `V : Finset ι`. -/
def AllMarginalIntegrable (μ : ι → Measure ℝ) (h : (ι → ℝ) → ℝ) : Prop :=
  ∀ (V : Finset ι) (x : ι → ℝ),
    Integrable (fun y : V → ℝ ↦ h (Function.updateFinset x V y)) (Measure.pi fun v : V ↦ μ v.1)

/-- Measurable and globally bounded functions are integrable on every coordinate slice under
finite marginal measures. -/
lemma allMarginalIntegrable_of_measurable_bounded (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] {h : (ι → ℝ) → ℝ} (hm : Measurable h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    AllMarginalIntegrable μ h := by
  intro V x
  have hup : Measurable (fun y : V → ℝ ↦ Function.updateFinset x V y) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i ∈ V
    · simp only [Function.updateFinset, hi, ↓reduceDIte]
      exact measurable_pi_apply (⟨i, hi⟩ : V)
    · simp only [Function.updateFinset, hi, ↓reduceDIte]
      exact measurable_const
  exact Integrable.of_bound (hm.comp hup).aestronglyMeasurable M
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM _)

/-- Fubini's theorem for `marginalIntegral` over disjoint coordinate sets `V₁` and `V₂`. -/
lemma marginalIntegral_union (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {V₁ V₂ : Finset ι} (hdisj : Disjoint V₁ V₂) {h : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hint : Integrable (fun y : ↥(V₁ ∪ V₂) → ℝ ↦ h (Function.updateFinset x (V₁ ∪ V₂) y))
      (Measure.pi fun v : ↥(V₁ ∪ V₂) ↦ μ v.1)) :
    marginalIntegral μ (V₁ ∪ V₂) h x =
      marginalIntegral μ V₁ (marginalIntegral μ V₂ h) x := by
  let e : (↥V₁ → ℝ) × (↥V₂ → ℝ) ≃ᵐ (↥(V₁ ∪ V₂) → ℝ) :=
    MeasurableEquiv.piFinsetUnion (fun _ ↦ ℝ) hdisj
  have hmp : MeasurePreserving e
      ((Measure.pi fun v : V₁ ↦ μ v.1).prod (Measure.pi fun v : V₂ ↦ μ v.1))
      (Measure.pi fun v : ↥(V₁ ∪ V₂) ↦ μ v.1) :=
    measurePreserving_piFinsetUnion hdisj μ
  rw [marginalIntegral_apply, ← hmp.integral_comp']
  have hint' : Integrable
      (fun p : (↥V₁ → ℝ) × (↥V₂ → ℝ) ↦ h (Function.updateFinset x (V₁ ∪ V₂) (e p)))
      ((Measure.pi fun v : V₁ ↦ μ v.1).prod (Measure.pi fun v : V₂ ↦ μ v.1)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [integral_prod _ hint']
  refine integral_congr_ae (ae_of_all _ fun y₁ ↦ ?_)
  simp only [marginalIntegral_apply]
  refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_)
  have heq : Function.updateFinset x (V₁ ∪ V₂) (e (y₁, y₂)) =
      Function.updateFinset (Function.updateFinset x V₁ y₁) V₂ y₂ := by
    rw [Function.updateFinset_updateFinset hdisj]
    rfl
  dsimp only
  rw [heq]

/-- If `h` does not depend on coordinates in `V`, its `marginalIntegral` over `V` equals `h`. -/
lemma marginalIntegral_eq_self_of_dependsOn (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {V : Finset ι} {h : (ι → ℝ) → ℝ} {S : Set ι} (hdep : DependsOn h S)
    (hdisj : Disjoint (V : Set ι) S) (x : ι → ℝ) :
    marginalIntegral μ V h x = h x := by
  rw [marginalIntegral_apply]
  have heq : ∀ y : V → ℝ, h (Function.updateFinset x V y) = h x := fun y ↦ by
    refine hdep fun i hi ↦ ?_
    have hiV : i ∉ V := Set.disjoint_right.mp hdisj hi
    simp [Function.updateFinset, hiV]
  simp_rw [heq, integral_const, probReal_univ, one_smul]

end MarginalIntegral

section TPNNDefinitions

/-- Normalization expectation
$\eta_j(b, \gamma) = \int \sigma\left(\frac{x - b}{\gamma}\right)\, \mu_j(dx)$. -/
def tpnnEta (μj : Measure ℝ) (b γ : ℝ) : ℝ :=
  ∫ x, Real.sigmoid ((x - b) / γ) ∂μj

/-- Unfolding lemma for `tpnnEta`. -/
lemma tpnnEta_def (μj : Measure ℝ) (b γ : ℝ) :
    tpnnEta μj b γ = ∫ x, Real.sigmoid ((x - b) / γ) ∂μj := rfl

/-- Normalization weight $c_j(b, \gamma) = -\frac{1 - \eta_j(b, \gamma)}{\eta_j(b, \gamma)}$. -/
def tpnnC (μj : Measure ℝ) (b γ : ℝ) : ℝ :=
  -(1 - tpnnEta μj b γ) / tpnnEta μj b γ

/-- Unfolding lemma for `tpnnC`. -/
lemma tpnnC_def (μj : Measure ℝ) (b γ : ℝ) :
    tpnnC μj b γ = -(1 - tpnnEta μj b γ) / tpnnEta μj b γ := rfl

/-- One-dimensional TPNN basis neuron (`\label{sec:ANOVA NODE}`):
$\phi_j(x \mid (b, \gamma)) = (1 - \sigma((x - b)/\gamma)) +
c_j(b, \gamma)\,\sigma((x - b)/\gamma)$. -/
def tpnnBasis1D (μj : Measure ℝ) (b γ x : ℝ) : ℝ :=
  (1 - Real.sigmoid ((x - b) / γ)) + tpnnC μj b γ * Real.sigmoid ((x - b) / γ)

/-- Unfolding lemma for `tpnnBasis1D`. -/
lemma tpnnBasis1D_def (μj : Measure ℝ) (b γ : ℝ) :
    tpnnBasis1D μj b γ = fun x ↦
      (1 - Real.sigmoid ((x - b) / γ)) + tpnnC μj b γ * Real.sigmoid ((x - b) / γ) := rfl

/-- Pointwise evaluation of `tpnnBasis1D`. -/
@[simp]
lemma tpnnBasis1D_apply (μj : Measure ℝ) (b γ x : ℝ) :
    tpnnBasis1D μj b γ x =
      (1 - Real.sigmoid ((x - b) / γ)) + tpnnC μj b γ * Real.sigmoid ((x - b) / γ) := rfl

/-- Tensor product basis neuron for subset `S` (`\label{eq:high_order_tpnm}`):
$\phi_S(\mathbf{x}_S \mid \theta) = \prod_{j \in S} \phi_j(x_j \mid b_j, \gamma_j)$. -/
def tpnnBasis {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (b γ : S → ℝ) (x : S → ℝ) : ℝ :=
  ∏ j : S, tpnnBasis1D (μ j.1) (b j) (γ j) (x j)

/-- Unfolding lemma for `tpnnBasis`. -/
lemma tpnnBasis_def {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p)) (b γ : S → ℝ) :
    tpnnBasis μ S b γ = fun x ↦ ∏ j : S, tpnnBasis1D (μ j.1) (b j) (γ j) (x j) := rfl

/-- Pointwise evaluation of `tpnnBasis`. -/
@[simp]
lemma tpnnBasis_apply {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (b γ x : S → ℝ) :
    tpnnBasis μ S b γ x = ∏ j : S, tpnnBasis1D (μ j.1) (b j) (γ j) (x j) := rfl

/-- Linear combination of `K` TPNN basis functions for component `S` (`\label{eq:high_order_tpnm}`):
$\sum_{k=1}^K \beta_{S,k} \phi_S(\mathbf{x}_S \mid \theta_{S,k})$. -/
def tpnnComponent {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p)) (K : ℕ)
    (β : Fin K → ℝ) (b γ : Fin K → S → ℝ) (x : S → ℝ) : ℝ :=
  ∑ k : Fin K, β k * tpnnBasis μ S (b k) (γ k) x

/-- Unfolding lemma for `tpnnComponent`. -/
lemma tpnnComponent_def {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p)) (K : ℕ)
    (β : Fin K → ℝ) (b γ : Fin K → S → ℝ) :
    tpnnComponent μ S K β b γ = fun x ↦ ∑ k : Fin K, β k * tpnnBasis μ S (b k) (γ k) x := rfl

/-- Pointwise evaluation of `tpnnComponent`. -/
@[simp]
lemma tpnnComponent_apply {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p)) (K : ℕ)
    (β : Fin K → ℝ) (b γ : Fin K → S → ℝ) (x : S → ℝ) :
    tpnnComponent μ S K β b γ x = ∑ k : Fin K, β k * tpnnBasis μ S (b k) (γ k) x := rfl

/-- Full ANOVA-$\mathrm{T}^d\mathrm{PNN}$ model (`\label{sec:ANOVA NODE}`):
$\beta_0 + \sum_{1 \le |S| \le d} \sum_{k=1}^{K_S} \beta_{S,k}
\phi_S(\mathbf{x}_S \mid \theta_{S,k})$. -/
def anovaTPNN {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ) (β₀ : ℝ)
    (K : Finset (Fin p) → ℕ) (β : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
    (b γ : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ) (x : Fin p → ℝ) : ℝ :=
  β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
      (fun S ↦ 1 ≤ S.card ∧ S.card ≤ d),
    tpnnComponent μ S (K S) (β S) (b S) (γ S) (S.restrict x)

/-- Pointwise evaluation of `anovaTPNN`. -/
@[simp]
lemma anovaTPNN_apply {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ) (β₀ : ℝ)
    (K : Finset (Fin p) → ℕ) (β : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
    (b γ : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ) (x : Fin p → ℝ) :
    anovaTPNN μ d β₀ K β b γ x =
      β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
          (fun S ↦ 1 ≤ S.card ∧ S.card ≤ d),
        tpnnComponent μ S (K S) (β S) (b S) (γ S) (S.restrict x) :=
  rfl

/-- Neural Basis Model extension NBM-TPNN (`\label{app:NBM_exp}`) sharing basis functions across
components of equal cardinality with common marginal measure `μ₀`. -/
def nbmTPNN {p : ℕ} (μ₀ : Measure ℝ) (d K : ℕ) (β₀ : ℝ)
    (β : Finset (Fin p) → Fin K → ℝ) (b γ : ℕ → Fin K → ℝ) (x : Fin p → ℝ) : ℝ :=
  β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
      (fun S ↦ 1 ≤ S.card ∧ S.card ≤ d),
    ∑ k : Fin K, β S k * ∏ j : S, tpnnBasis1D μ₀ (b S.card k) (γ S.card k) (x j.1)

/-- Pointwise evaluation of `nbmTPNN`. -/
@[simp]
lemma nbmTPNN_apply {p : ℕ} (μ₀ : Measure ℝ) (d K : ℕ) (β₀ : ℝ)
    (β : Finset (Fin p) → Fin K → ℝ) (b γ : ℕ → Fin K → ℝ) (x : Fin p → ℝ) :
    nbmTPNN μ₀ d K β₀ β b γ x =
      β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
          (fun S ↦ 1 ≤ S.card ∧ S.card ≤ d),
        ∑ k : Fin K, β S k * ∏ j : S, tpnnBasis1D μ₀ (b S.card k) (γ S.card k) (x j.1) :=
  rfl

/-- Unconstrained GAM-TPNN model without the sum-to-zero normalization (`\label{app:GAM-NODE}`). -/
def gamTPNN {p : ℕ} (d : ℕ) (β₀ : ℝ)
    (K : Finset (Fin p) → ℕ)
    (βout : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
    (β₁ β₂ b γ : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ) (x : Fin p → ℝ) : ℝ :=
  β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
      (fun S ↦ 1 ≤ S.card ∧ S.card ≤ d),
    ∑ k : Fin (K S), βout S k *
      ∏ j : S, (β₁ S k j * (1 - Real.sigmoid ((x j.1 - b S k j) / γ S k j)) +
        β₂ S k j * Real.sigmoid ((x j.1 - b S k j) / γ S k j))

/-- Pointwise evaluation of `gamTPNN`. -/
@[simp]
lemma gamTPNN_apply {p : ℕ} (d : ℕ) (β₀ : ℝ)
    (K : Finset (Fin p) → ℕ)
    (βout : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
    (β₁ β₂ b γ : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ) (x : Fin p → ℝ) :
    gamTPNN d β₀ K βout β₁ β₂ b γ x =
      β₀ + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
          (fun S ↦ 1 ≤ S.card ∧ S.card ≤ d),
        ∑ k : Fin (K S), βout S k *
          ∏ j : S, (β₁ S k j * (1 - Real.sigmoid ((x j.1 - b S k j) / γ S k j)) +
            β₂ S k j * Real.sigmoid ((x j.1 - b S k j) / γ S k j)) :=
  rfl

end TPNNDefinitions

section TPNNProperties

private lemma integrable_sigmoid_affine (μj : Measure ℝ) [IsFiniteMeasure μj] (b γ : ℝ) :
    Integrable (fun x ↦ Real.sigmoid ((x - b) / γ)) μj := by
  have hm : Measurable (fun x : ℝ ↦ Real.sigmoid ((x - b) / γ)) :=
    continuous_sigmoid.measurable.comp ((measurable_id.sub_const b).div_const γ)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact Real.sigmoid_le_one _)

/-- For any probability measure `μj` on `ℝ`, `0 < tpnnEta μj b γ`. -/
lemma tpnnEta_pos (μj : Measure ℝ) [IsProbabilityMeasure μj] (b γ : ℝ) :
    0 < tpnnEta μj b γ := by
  rw [tpnnEta_def, integral_pos_iff_support_of_nonneg (fun x ↦ Real.sigmoid_nonneg _)
    (integrable_sigmoid_affine μj b γ)]
  have hsupp : Function.support (fun x ↦ Real.sigmoid ((x - b) / γ)) = Set.univ := by
    ext x
    simp [ne_of_gt (Real.sigmoid_pos _)]
  rw [hsupp, measure_univ]
  exact one_pos

/-- For any probability measure `μj` on `ℝ`, `tpnnEta μj b γ < 1`. -/
lemma tpnnEta_lt_one (μj : Measure ℝ) [IsProbabilityMeasure μj] (b γ : ℝ) :
    tpnnEta μj b γ < 1 := by
  have hint : Integrable (fun x ↦ 1 - Real.sigmoid ((x - b) / γ)) μj :=
    (integrable_const (1 : ℝ)).sub (integrable_sigmoid_affine μj b γ)
  have hpos : 0 < ∫ x, (1 - Real.sigmoid ((x - b) / γ)) ∂μj := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.mpr (Real.sigmoid_le_one _)) hint]
    have hsupp : Function.support (fun x ↦ 1 - Real.sigmoid ((x - b) / γ)) = Set.univ := by
      ext x
      simp [ne_of_gt (sub_pos.mpr (Real.sigmoid_lt_one _))]
    rw [hsupp, measure_univ]
    exact one_pos
  rw [integral_sub (integrable_const 1) (integrable_sigmoid_affine μj b γ),
    integral_const, probReal_univ, one_smul] at hpos
  linarith [tpnnEta_def μj b γ]

/-- For any probability measure `μj`, `tpnnC μj b γ < 0`. -/
lemma tpnnC_neg (μj : Measure ℝ) [IsProbabilityMeasure μj] (b γ : ℝ) :
    tpnnC μj b γ < 0 := by
  rw [tpnnC_def]
  have h0 : 0 < tpnnEta μj b γ := tpnnEta_pos μj b γ
  have h1 : 0 < 1 - tpnnEta μj b γ := sub_pos.mpr (tpnnEta_lt_one μj b γ)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h1) h0

/-- The 1D TPNN basis function `tpnnBasis1D μj b γ` is integrable against any finite measure. -/
lemma integrable_tpnnBasis1D (μj : Measure ℝ) [IsFiniteMeasure μj] (b γ : ℝ) :
    Integrable (tpnnBasis1D μj b γ) μj :=
  ((integrable_const 1).sub (integrable_sigmoid_affine μj b γ)).add
    ((integrable_sigmoid_affine μj b γ).const_mul _)

/-- Every 1D TPNN basis neuron integrates to `0` under `μj`. -/
lemma integral_tpnnBasis1D_eq_zero (μj : Measure ℝ) [IsProbabilityMeasure μj] (b γ : ℝ) :
    ∫ x, tpnnBasis1D μj b γ x ∂μj = 0 := by
  simp only [tpnnBasis1D_apply]
  have hi1 : Integrable (fun x ↦ 1 - Real.sigmoid ((x - b) / γ)) μj :=
    (integrable_const 1).sub (integrable_sigmoid_affine μj b γ)
  have hi2 : Integrable (fun x ↦ tpnnC μj b γ * Real.sigmoid ((x - b) / γ)) μj :=
    (integrable_sigmoid_affine μj b γ).const_mul _
  rw [integral_add hi1 hi2,
    integral_sub (integrable_const 1) (integrable_sigmoid_affine μj b γ),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  change (1 - tpnnEta μj b γ) + tpnnC μj b γ * tpnnEta μj b γ = 0
  have hne : tpnnEta μj b γ ≠ 0 := ne_of_gt (tpnnEta_pos μj b γ)
  rw [tpnnC_def]
  field_simp
  ring

/-- Any mean-zero affine combination of `1 - σ((x - b)/γ)` and `σ((x - b)/γ)` is a scalar
multiple of `tpnnBasis1D μj b γ x`. -/
lemma eq_mul_tpnnBasis1D_of_integral_eq_zero (μj : Measure ℝ) [IsProbabilityMeasure μj]
    {a d b γ : ℝ}
    (hint : ∫ x, (a * (1 - Real.sigmoid ((x - b) / γ)) +
      d * Real.sigmoid ((x - b) / γ)) ∂μj = 0) (x : ℝ) :
    a * (1 - Real.sigmoid ((x - b) / γ)) + d * Real.sigmoid ((x - b) / γ) =
      a * tpnnBasis1D μj b γ x := by
  have hi1 : Integrable (fun x ↦ a * (1 - Real.sigmoid ((x - b) / γ))) μj :=
    ((integrable_const 1).sub (integrable_sigmoid_affine μj b γ)).const_mul a
  have hi2 : Integrable (fun x ↦ d * Real.sigmoid ((x - b) / γ)) μj :=
    (integrable_sigmoid_affine μj b γ).const_mul d
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const 1) (integrable_sigmoid_affine μj b γ),
    integral_const, probReal_univ, one_smul] at hint
  change a * (1 - tpnnEta μj b γ) + d * tpnnEta μj b γ = 0 at hint
  have hη : tpnnEta μj b γ ≠ 0 := ne_of_gt (tpnnEta_pos μj b γ)
  have hd : d = a * tpnnC μj b γ := by
    rw [tpnnC_def]
    field_simp
    linarith
  rw [hd, tpnnBasis1D_apply]
  ring

/-- Every tensor product TPNN basis neuron satisfies `SumToZero`. -/
lemma sumToZero_tpnnBasis {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (X j)ᶜ = 0)
    (S : Finset (Fin p)) (b γ : S → ℝ) :
    SumToZero X μ S (tpnnBasis μ S b γ) := by
  intro j z _
  rw [setIntegral_eq_integral_of_measure_compl_eq_zero (hsupp j.1)]
  have hprod : ∀ t : ℝ, tpnnBasis μ S b γ (Function.update z j t) =
      (∏ i ∈ Finset.univ.erase j, tpnnBasis1D (μ i.1) (b i) (γ i) (z i)) *
        tpnnBasis1D (μ j.1) (b j) (γ j) t := fun t ↦ by
    rw [tpnnBasis_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [hprod, integral_const_mul, integral_tpnnBasis1D_eq_zero, mul_zero]

/-- `tpnnBasis1D` is continuous in `x`. -/
lemma continuous_tpnnBasis1D (μj : Measure ℝ) (b γ : ℝ) : Continuous (tpnnBasis1D μj b γ) := by
  unfold tpnnBasis1D
  have hs : Continuous fun x : ℝ ↦ Real.sigmoid ((x - b) / γ) :=
    continuous_sigmoid.comp ((continuous_id.sub continuous_const).div_const γ)
  exact (continuous_const.sub hs).add (continuous_const.mul hs)

/-- `tpnnBasis` is continuous in `x : S → ℝ`. -/
lemma continuous_tpnnBasis {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (b γ : S → ℝ) : Continuous (tpnnBasis μ S b γ) :=
  continuous_finsetProd Finset.univ fun j _ ↦
    (continuous_tpnnBasis1D (μ j.1) (b j) (γ j)).comp (continuous_apply j)

/-- `tpnnComponent` is continuous in `x : S → ℝ`. -/
lemma continuous_tpnnComponent {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p)) (K : ℕ)
    (β : Fin K → ℝ) (b γ : Fin K → S → ℝ) : Continuous (tpnnComponent μ S K β b γ) :=
  continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (continuous_tpnnBasis μ S (b k) (γ k))

/-- `anovaTPNN` is continuous on `ℝ^p`. -/
lemma continuous_anovaTPNN {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ) (β₀ : ℝ)
    (K : Finset (Fin p) → ℕ) (β : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
    (b γ : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ) :
    Continuous (anovaTPNN μ d β₀ K β b γ) := by
  unfold anovaTPNN
  refine continuous_const.add (continuous_finsetSum _ fun S _ ↦ ?_)
  refine (continuous_tpnnComponent μ S (K S) (β S) (b S) (γ S)).comp ?_
  exact continuous_pi fun j ↦ continuous_apply j.1

/-- `tpnnBasis1D` is globally bounded on `ℝ` (robustness to input outliers). -/
lemma abs_tpnnBasis1D_le (μj : Measure ℝ) [IsProbabilityMeasure μj] (b γ x : ℝ) :
    |tpnnBasis1D μj b γ x| ≤ max 1 (-tpnnC μj b γ) := by
  rw [tpnnBasis1D_apply]
  have hs0 : 0 ≤ Real.sigmoid ((x - b) / γ) := Real.sigmoid_nonneg _
  have hs1 : Real.sigmoid ((x - b) / γ) ≤ 1 := Real.sigmoid_le_one _
  have hc : tpnnC μj b γ < 0 := tpnnC_neg μj b γ
  have hup : (1 - Real.sigmoid ((x - b) / γ)) + tpnnC μj b γ * Real.sigmoid ((x - b) / γ) ≤
      max 1 (-tpnnC μj b γ) := by
    have h1 : 1 - Real.sigmoid ((x - b) / γ) ≤ 1 := by linarith
    have h2 : tpnnC μj b γ * Real.sigmoid ((x - b) / γ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc.le hs0
    exact (add_le_add h1 h2).trans (by simp)
  have hlo : -max 1 (-tpnnC μj b γ) ≤
      (1 - Real.sigmoid ((x - b) / γ)) + tpnnC μj b γ * Real.sigmoid ((x - b) / γ) := by
    have h1 : 0 ≤ 1 - Real.sigmoid ((x - b) / γ) := sub_nonneg.mpr hs1
    have h2 : tpnnC μj b γ ≤ tpnnC μj b γ * Real.sigmoid ((x - b) / γ) :=
      le_mul_of_le_one_right hc.le hs1
    have h3 : -max 1 (-tpnnC μj b γ) ≤ tpnnC μj b γ := by
      linarith [le_max_right (1 : ℝ) (-tpnnC μj b γ)]
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- `tpnnBasis` is globally bounded on `ℝ^S`. -/
lemma abs_tpnnBasis_le {p : ℕ} (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (S : Finset (Fin p)) (b γ x : S → ℝ) :
    |tpnnBasis μ S b γ x| ≤ ∏ j : S, max 1 (-tpnnC (μ j.1) (b j) (γ j)) := by
  rw [tpnnBasis_apply, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun j _ ↦ abs_tpnnBasis1D_le (μ j.1) (b j) (γ j) (x j)

/-- Every TPNN component satisfies `SumToZero`. -/
lemma sumToZero_tpnnComponent {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (X j)ᶜ = 0)
    (S : Finset (Fin p)) (K : ℕ) (β : Fin K → ℝ) (b γ : Fin K → S → ℝ) :
    SumToZero X μ S (tpnnComponent μ S K β b γ) := by
  refine sumToZero_finset_sum Finset.univ
    (fun k _ ↦ sumToZero_smul (β k) (sumToZero_tpnnBasis X μ hsupp S (b k) (γ k)))
    fun k _ j z _ ↦ ?_
  let M : ℝ := ∏ i : S, max 1 (-tpnnC (μ i.1) (b k i) (γ k i))
  have hint : Integrable (fun t ↦ β k * tpnnBasis μ S (b k) (γ k) (Function.update z j t))
      (μ j.1) := by
    have hup : Continuous fun t : ℝ ↦ Function.update z j t := by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = j
      · subst hi; simpa using continuous_id'
      · simpa [hi] using continuous_const
    have hcont : Continuous fun t : ℝ ↦
        β k * tpnnBasis μ S (b k) (γ k) (Function.update z j t) :=
      continuous_const.mul ((continuous_tpnnBasis μ S (b k) (γ k)).comp hup)
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable (|β k| * M)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_tpnnBasis_le μ S (b k) (γ k) _) (abs_nonneg _)
  exact hint.integrableOn

/-- Every NBM-TPNN component satisfies `SumToZero` under the shared feature distribution `μ₀`. -/
lemma sumToZero_nbmTPNN {p : ℕ} (X : Fin p → Set ℝ) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] (hsupp : ∀ j, μ₀ (X j)ᶜ = 0)
    (S : Finset (Fin p)) (K : ℕ) (β : Finset (Fin p) → Fin K → ℝ) (b γ : ℕ → Fin K → ℝ) :
    SumToZero X (fun _ ↦ μ₀) S
      (fun y ↦ ∑ k : Fin K, β S k * ∏ j : S, tpnnBasis1D μ₀ (b S.card k) (γ S.card k) (y j)) :=
  sumToZero_tpnnComponent X (fun _ ↦ μ₀) hsupp S K (β S) (fun k _ ↦ b S.card k)
    (fun k _ ↦ γ S.card k)

/-- For `0 < γ`, `tpnnBasis1D μj b γ` is strictly decreasing on `ℝ`. -/
lemma strictAnti_tpnnBasis1D (μj : Measure ℝ) [IsProbabilityMeasure μj]
    {b γ : ℝ} (hγ : 0 < γ) : StrictAnti (tpnnBasis1D μj b γ) := by
  intro x₁ x₂ hx
  simp only [tpnnBasis1D_apply]
  have hs : Real.sigmoid ((x₁ - b) / γ) < Real.sigmoid ((x₂ - b) / γ) :=
    Real.sigmoid_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right hx b) hγ)
  have hcs : tpnnC μj b γ - 1 < 0 := by linarith [tpnnC_neg μj b γ]
  linarith [mul_lt_mul_of_neg_left hs hcs]

/-- Monotone constraint (`\label{sec:monotone}`): when all weights `β k ≤ 0` and `0 < γ k`,
a 1D TPNN main-effect sum is monotonically increasing on `ℝ`. -/
lemma monotone_tpnnComponent1D_of_nonpos (μj : Measure ℝ) [IsProbabilityMeasure μj]
    {K : ℕ} {β b γ : Fin K → ℝ} (hβ : ∀ k, β k ≤ 0) (hγ : ∀ k, 0 < γ k) :
    Monotone (fun x : ℝ ↦ ∑ k : Fin K, β k * tpnnBasis1D μj (b k) (γ k) x) := by
  intro x₁ x₂ hx
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonpos_left ((strictAnti_tpnnBasis1D μj (hγ k)).antitone hx) (hβ k)

/-- When all weights `0 ≤ β k` and `0 < γ k`, a 1D TPNN main-effect sum is monotonically
decreasing on `ℝ`. -/
lemma antitone_tpnnComponent1D_of_nonneg (μj : Measure ℝ) [IsProbabilityMeasure μj]
    {K : ℕ} {β b γ : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k) (hγ : ∀ k, 0 < γ k) :
    Antitone (fun x : ℝ ↦ ∑ k : Fin K, β k * tpnnBasis1D μj (b k) (γ k) x) := by
  intro x₁ x₂ hx
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left ((strictAnti_tpnnBasis1D μj (hγ k)).antitone hx) (hβ k)

end TPNNProperties

end Papers.arxiv_2502_15215
