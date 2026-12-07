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

public import Papers.arxiv_2502_15215.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix F Post-Processing for the Sum-to-Zero Condition

Formalization of the top-down functional ANOVA purification procedure in Appendix F
(`\label{app:post}`) of Park–Kong–Choi–Park–Kim, "Tensor Product Neural Networks for Functional
ANOVA Model" (`arXiv:2502.15215v5`).

## Main declarations

* `Papers.«arxiv-2502.15215».liftComponent`, `Papers.«arxiv-2502.15215».extendZero`: lifting
  component functions from `S → ℝ` to `Fin p → ℝ` and extending by zero outside `S`.
* `Papers.«arxiv-2502.15215».purifyStep`, `Papers.«arxiv-2502.15215».absorbTerm`: repaired exact
  inclusion-exclusion purification and subset absorption operators.
* `Papers.«arxiv-2502.15215».printedPurifyStep`, `Papers.«arxiv-2502.15215».printedAbsorbTerm`:
  the formulas printed in Eq. (6)–(7) (`\label{eq:transform}`, `\label{eq:transform2}`),
  shown to coincide with the repaired operators when `S.card` is even (`d = 2`).
* `Papers.«arxiv-2502.15215».sumToZero_purifyStep`,
  `Papers.«arxiv-2502.15215».purifyStep_add_absorb_sum`: sum-to-zero satisfaction and pointwise
  cancellation at each step under standard Lean axioms.
* `Papers.«arxiv-2502.15215».postProcessLevel`, `Papers.«arxiv-2502.15215».postProcessSeq`,
  `Papers.«arxiv-2502.15215».postProcessIntercept`,
  `Papers.«arxiv-2502.15215».postProcessComponents`: top-down sequential post-processing from
  cardinality `d` down to `1`, with `postProcess_sumToZero` and `postProcess_preserves_total`.
* `Papers.«arxiv-2502.15215».not_sumToZero_printedPurifyStep_d1`,
  `Papers.«arxiv-2502.15215».not_sumToZero_printedPurifyStep_d3`: counterexamples on `[0, 1]^p`
  for `d = 1` and `d = 3` showing that the printed odd-order signs fail `SumToZero`.

## Source correspondence & errata

* Appendix F (`\label{app:post}`), Eq. (6)–(7) (`\label{eq:transform}`, `\label{eq:transform2}`):
  the printed sign `(-1)^{d - k}` in Eq. (6) (and `-(-1)^{|S'|}` in Eq. (7)) agrees with
  `(-1)^{|V|}` (and `-(-1)^{|S \ S'|}`) when `|S|` is even (e.g. `d = 2`), but flips the sign of
  every nonempty marginal correction when `|S|` is odd (`d = 1`, `d = 3`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_15215

section LiftAndExtend

/-- Lift a component function `fS : (S → ℝ) → ℝ` to a function on `Fin p → ℝ` via
coordinate restriction `S.restrict`. -/
def liftComponent {p : ℕ} (S : Finset (Fin p)) (fS : (S → ℝ) → ℝ) : (Fin p → ℝ) → ℝ :=
  fun x ↦ fS (S.restrict x)

/-- Definitional unfolding of `liftComponent`. -/
lemma liftComponent_def {p : ℕ} (S : Finset (Fin p)) (fS : (S → ℝ) → ℝ) :
    liftComponent S fS = fun x ↦ fS (S.restrict x) := rfl

/-- Pointwise evaluation of `liftComponent`. -/
@[simp]
lemma liftComponent_apply {p : ℕ} (S : Finset (Fin p)) (fS : (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    liftComponent S fS x = fS (S.restrict x) := rfl

/-- Extend `y : S → ℝ` to `Fin p → ℝ` by setting coordinates outside `S` to `0`. -/
def extendZero {p : ℕ} {S : Finset (Fin p)} (y : S → ℝ) : Fin p → ℝ :=
  fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else 0

/-- Definitional unfolding of `extendZero`. -/
lemma extendZero_def {p : ℕ} {S : Finset (Fin p)} (y : S → ℝ) :
    extendZero y = fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else 0 := rfl

/-- Evaluation of `extendZero` at a coordinate in `S`. -/
@[simp]
lemma extendZero_apply_mem {p : ℕ} {S : Finset (Fin p)} (y : S → ℝ) {i : Fin p} (hi : i ∈ S) :
    extendZero y i = y ⟨i, hi⟩ := by
  simp only [extendZero_def, hi, ↓reduceDIte]

/-- Evaluation of `extendZero` at a coordinate outside `S`. -/
@[simp]
lemma extendZero_apply_notMem {p : ℕ} {S : Finset (Fin p)} (y : S → ℝ) {i : Fin p}
    (hi : i ∉ S) :
    extendZero y i = 0 := by
  simp only [extendZero_def, hi, ↓reduceDIte]

/-- Restricting `extendZero y` back to `S` recovers `y`. -/
@[simp]
lemma restrict_extendZero {p : ℕ} {S : Finset (Fin p)} (y : S → ℝ) :
    S.restrict (extendZero y) = y := by
  ext ⟨i, hi⟩
  exact extendZero_apply_mem y hi

/-- Evaluating `liftComponent S fS` on `extendZero y` recovers `fS y`. -/
lemma liftComponent_extendZero {p : ℕ} {S : Finset (Fin p)} (fS : (S → ℝ) → ℝ) (y : S → ℝ) :
    liftComponent S fS (extendZero y) = fS y := by
  rw [liftComponent_apply, restrict_extendZero]

/-- `extendZero` commutes with single-coordinate `Function.update`. -/
lemma extendZero_update {p : ℕ} {S : Finset (Fin p)} (z : S → ℝ) (j : S) (t : ℝ) :
    extendZero (Function.update z j t) = Function.update (extendZero z) j.1 t := by
  ext i
  by_cases hij : i = j.1
  · subst hij
    rw [extendZero_apply_mem _ j.2, Function.update_self]
    simp
  · rw [Function.update_of_ne hij]
    by_cases hi : i ∈ S
    · have hne : (⟨i, hi⟩ : S) ≠ j := fun h ↦ hij (congrArg Subtype.val h)
      rw [extendZero_apply_mem _ hi, extendZero_apply_mem _ hi, Function.update_of_ne hne]
    · rw [extendZero_apply_notMem _ hi, extendZero_apply_notMem _ hi]

/-- Updating coordinates in `V` after extending `S'.restrict x` by zero agrees on `S` with
updating `x` directly, whenever `S \ V ⊆ S'`. -/
lemma restrict_updateFinset_extendZero_restrict {p : ℕ} {S S' V : Finset (Fin p)}
    (hsub : S \ V ⊆ S') (x : Fin p → ℝ) (z : V → ℝ) :
    S.restrict (Function.updateFinset (extendZero (S'.restrict x)) V z) =
      S.restrict (Function.updateFinset x V z) := by
  ext ⟨i, hi⟩
  by_cases hiV : i ∈ V
  · simp [Function.updateFinset, hiV]
  · have hiS' : i ∈ S' := hsub (Finset.mem_sdiff.mpr ⟨hi, hiV⟩)
    simp [Function.updateFinset, hiV, hiS']

/-- For any `V`, `marginalIntegral μ V (liftComponent S fS) (extendZero (S.restrict x))` equals
`marginalIntegral μ V (liftComponent S fS) x`. -/
lemma marginalIntegral_liftComponent_extendZero_restrict {p : ℕ} (μ : Fin p → Measure ℝ)
    (S V : Finset (Fin p)) (fS : (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    marginalIntegral μ V (liftComponent S fS) (extendZero (S.restrict x)) =
      marginalIntegral μ V (liftComponent S fS) x := by
  simp only [marginalIntegral_apply, liftComponent_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ congrArg fS ?_)
  exact restrict_updateFinset_extendZero_restrict Finset.sdiff_subset x z

/-- For any `S'`, `marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero (S'.restrict x))`
equals `marginalIntegral μ (S \ S') (liftComponent S fS) x`. -/
lemma marginalIntegral_liftComponent_sdiff_extendZero_restrict {p : ℕ} (μ : Fin p → Measure ℝ)
    (S S' : Finset (Fin p)) (fS : (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero (S'.restrict x)) =
      marginalIntegral μ (S \ S') (liftComponent S fS) x := by
  simp only [marginalIntegral_apply, liftComponent_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ congrArg fS ?_)
  have hsub : S \ (S \ S') ⊆ S' := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hi
    by_contra hiS'
    exact hi.2 ⟨hi.1, hiS'⟩
  exact restrict_updateFinset_extendZero_restrict hsub x z

/-- Restricting from `S` to `S'` via `Finset.restrict₂` agrees with direct `S'.restrict`. -/
lemma marginalIntegral_liftComponent_sdiff_restrict₂ {p : ℕ} (μ : Fin p → Measure ℝ)
    {S S' : Finset (Fin p)} (hsub : S' ⊆ S) (fS : (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    marginalIntegral μ (S \ S') (liftComponent S fS)
        (extendZero (Finset.restrict₂ hsub (S.restrict x))) =
      marginalIntegral μ (S \ S') (liftComponent S fS) x :=
  marginalIntegral_liftComponent_sdiff_extendZero_restrict μ S S' fS x

end LiftAndExtend

section MarginalIntegrability

variable {ι : Type*} [DecidableEq ι]

/-- Scaling preserves `AllMarginalIntegrable`. -/
lemma allMarginalIntegrable_const_mul {μ : ι → Measure ℝ} {h : (ι → ℝ) → ℝ}
    (hh : AllMarginalIntegrable μ h) (c : ℝ) :
    AllMarginalIntegrable μ (fun x ↦ c * h x) :=
  fun V x ↦ (hh V x).const_mul c

/-- Addition preserves `AllMarginalIntegrable`. -/
lemma allMarginalIntegrable_add {μ : ι → Measure ℝ} {h₁ h₂ : (ι → ℝ) → ℝ}
    (hh₁ : AllMarginalIntegrable μ h₁) (hh₂ : AllMarginalIntegrable μ h₂) :
    AllMarginalIntegrable μ (fun x ↦ h₁ x + h₂ x) :=
  fun V x ↦ (hh₁ V x).add (hh₂ V x)

/-- Finite sums preserve `AllMarginalIntegrable`. -/
lemma allMarginalIntegrable_finset_sum {κ : Type*} (s : Finset κ) {μ : ι → Measure ℝ}
    {h : κ → (ι → ℝ) → ℝ} (hh : ∀ k ∈ s, AllMarginalIntegrable μ (h k)) :
    AllMarginalIntegrable μ (fun x ↦ ∑ k ∈ s, h k x) := by
  intro V x
  refine integrable_finsetSum s fun k hk ↦ hh k hk V x

/-- Under `AllMarginalIntegrable μ h`, every 1D coordinate slice is integrable. -/
lemma integrable_update_of_allMarginalIntegrable {μ : ι → Measure ℝ} {h : (ι → ℝ) → ℝ}
    (hh : AllMarginalIntegrable μ h) (i : ι) (x : ι → ℝ) :
    Integrable (fun t ↦ h (Function.update x i t)) (μ i) := by
  let e : (↥({i} : Finset ι) → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique fun _ ↦ ℝ
  have hmp : MeasurePreserving e (Measure.pi fun v : ({i} : Finset ι) ↦ μ v.1) (μ i) :=
    measurePreserving_piUnique fun v : ({i} : Finset ι) ↦ μ v.1
  have hint : Integrable
      (fun y : ({i} : Finset ι) → ℝ ↦ h (Function.updateFinset x {i} y))
      (Measure.pi fun v : ({i} : Finset ι) ↦ μ v.1) := hh {i} x
  have hint' : Integrable
      (fun t : ℝ ↦ h (Function.updateFinset x {i} (e.symm t))) (μ i) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  refine hint'.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  apply congrArg h
  ext k
  by_cases hk : k = i
  · subst hk
    simp only [Function.updateFinset, Finset.mem_singleton, ↓reduceDIte, Function.update_self]
    rfl
  · simp [Function.updateFinset, hk]

private lemma integrable_marginalIntegral_disjoint (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {V₁ W : Finset ι} (hdisj : Disjoint V₁ W)
    {h : (ι → ℝ) → ℝ} (hh : AllMarginalIntegrable μ h) (x : ι → ℝ) :
    Integrable (fun y₁ : V₁ → ℝ ↦ marginalIntegral μ W h (Function.updateFinset x V₁ y₁))
      (Measure.pi fun v : V₁ ↦ μ v.1) := by
  let e : (↥V₁ → ℝ) × (↥W → ℝ) ≃ᵐ (↥(V₁ ∪ W) → ℝ) :=
    MeasurableEquiv.piFinsetUnion (fun _ ↦ ℝ) hdisj
  have hmp : MeasurePreserving e
      ((Measure.pi fun v : V₁ ↦ μ v.1).prod (Measure.pi fun v : W ↦ μ v.1))
      (Measure.pi fun v : ↥(V₁ ∪ W) ↦ μ v.1) :=
    measurePreserving_piFinsetUnion hdisj μ
  have hint : Integrable
      (fun p : (↥V₁ → ℝ) × (↥W → ℝ) ↦
        h (Function.updateFinset (Function.updateFinset x V₁ p.1) W p.2))
      ((Measure.pi fun v : V₁ ↦ μ v.1).prod (Measure.pi fun v : W ↦ μ v.1)) := by
    have h0 : Integrable
        (fun p : (↥V₁ → ℝ) × (↥W → ℝ) ↦ h (Function.updateFinset x (V₁ ∪ W) (e p)))
        ((Measure.pi fun v : V₁ ↦ μ v.1).prod (Measure.pi fun v : W ↦ μ v.1)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hh (V₁ ∪ W) x)
    refine h0.congr (ae_of_all _ fun ⟨y₁, y₂⟩ ↦ ?_)
    dsimp only
    rw [Function.updateFinset_updateFinset hdisj]
    rfl
  simpa only [marginalIntegral_apply] using hint.integral_prod_left

/-- Under probability marginals, `marginalIntegral μ W` preserves `AllMarginalIntegrable`. -/
lemma allMarginalIntegrable_marginalIntegral (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (W : Finset ι) {h : (ι → ℝ) → ℝ}
    (hh : AllMarginalIntegrable μ h) :
    AllMarginalIntegrable μ (marginalIntegral μ W h) := by
  intro V x
  have hdisj : Disjoint (V \ W) (V ∩ W) :=
    Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left
  let e : (↥(V \ W) → ℝ) × (↥(V ∩ W) → ℝ) ≃ᵐ (↥((V \ W) ∪ (V ∩ W)) → ℝ) :=
    MeasurableEquiv.piFinsetUnion (fun _ ↦ ℝ) hdisj
  have hmp : MeasurePreserving e
      ((Measure.pi fun v : ↥(V \ W) ↦ μ v.1).prod
        (Measure.pi fun v : ↥(V ∩ W) ↦ μ v.1))
      (Measure.pi fun v : ↥((V \ W) ∪ (V ∩ W)) ↦ μ v.1) :=
    measurePreserving_piFinsetUnion hdisj μ
  have h1 : Integrable
      (fun y₁ : ↥(V \ W) → ℝ ↦ marginalIntegral μ W h (Function.updateFinset x (V \ W) y₁))
      (Measure.pi fun v : ↥(V \ W) ↦ μ v.1) :=
    integrable_marginalIntegral_disjoint μ disjoint_sdiff_self_left hh x
  have hprod : Integrable
      (fun p : (↥(V \ W) → ℝ) × (↥(V ∩ W) → ℝ) ↦
        marginalIntegral μ W h (Function.updateFinset x ((V \ W) ∪ (V ∩ W)) (e p)))
      ((Measure.pi fun v : ↥(V \ W) ↦ μ v.1).prod
        (Measure.pi fun v : ↥(V ∩ W) ↦ μ v.1)) := by
    have hfst : Integrable
        (fun p : (↥(V \ W) → ℝ) × (↥(V ∩ W) → ℝ) ↦
          marginalIntegral μ W h (Function.updateFinset x (V \ W) p.1))
        ((Measure.pi fun v : ↥(V \ W) ↦ μ v.1).prod
          (Measure.pi fun v : ↥(V ∩ W) ↦ μ v.1)) :=
      h1.comp_fst (Measure.pi fun v : ↥(V ∩ W) ↦ μ v.1)
    refine hfst.congr (ae_of_all _ fun ⟨y₁, y₂⟩ ↦ ?_)
    have heq : Function.updateFinset x ((V \ W) ∪ (V ∩ W)) (e (y₁, y₂)) =
        Function.updateFinset (Function.updateFinset x (V \ W) y₁) (V ∩ W) y₂ := by
      rw [Function.updateFinset_updateFinset hdisj]
      rfl
    dsimp only
    rw [heq]
    refine (marginalIntegral_congr μ W h fun i hi ↦ ?_).symm
    have hi2 : i ∉ V ∩ W := fun hmem ↦ hi (Finset.mem_inter.mp hmem).2
    simp [Function.updateFinset, hi2]
  have hunion : Integrable
      (fun y : ↥((V \ W) ∪ (V ∩ W)) → ℝ ↦
        marginalIntegral μ W h (Function.updateFinset x ((V \ W) ∪ (V ∩ W)) y))
      (Measure.pi fun v : ↥((V \ W) ∪ (V ∩ W)) ↦ μ v.1) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp hprod
  rwa [Finset.sdiff_union_inter V W] at hunion

end MarginalIntegrability

section PurificationOperators

/-- Repaired inclusion-exclusion purification operator for a component `fS : (S → ℝ) → ℝ`:
$\tilde{f}_S(\mathbf{y}) = \sum_{V \subseteq S} (-1)^{|V|}
\int_{\mathcal{X}_V} f_S\, d\mu_V$. -/
def purifyStep {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S → ℝ) : ℝ :=
  ∑ V ∈ S.powerset, (-1 : ℝ) ^ V.card *
    marginalIntegral μ V (liftComponent S fS) (extendZero y)

/-- Definitional unfolding of `purifyStep`. -/
lemma purifyStep_def {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) :
    purifyStep μ S fS = fun y ↦
      ∑ V ∈ S.powerset, (-1 : ℝ) ^ V.card *
        marginalIntegral μ V (liftComponent S fS) (extendZero y) :=
  rfl

/-- Pointwise evaluation of `purifyStep`. -/
@[simp]
lemma purifyStep_apply {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S → ℝ) :
    purifyStep μ S fS y =
      ∑ V ∈ S.powerset, (-1 : ℝ) ^ V.card *
        marginalIntegral μ V (liftComponent S fS) (extendZero y) :=
  rfl

/-- Splitting off the `V = ∅` term in `purifyStep`. -/
lemma purifyStep_eq_filter {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S → ℝ) :
    purifyStep μ S fS y =
      fS y + ∑ V ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ V.card * marginalIntegral μ V (liftComponent S fS) (extendZero y) := by
  have herase : S.powerset.erase ∅ = S.powerset.filter Finset.Nonempty := by
    ext V
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty]
    tauto
  have hmem : (∅ : Finset (Fin p)) ∈ S.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset S)
  rw [purifyStep_apply, ← Finset.add_sum_erase _ _ hmem, herase]
  simp

/-- The purification formula printed in Eq. (6) (`\label{eq:transform}` of `\label{app:post}`),
using the exponent `(-1)^{|S| - |V|}`. -/
def printedPurifyStep {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S → ℝ) : ℝ :=
  fS y + ∑ V ∈ S.powerset.filter Finset.Nonempty,
    (-1 : ℝ) ^ (S.card - V.card) *
      marginalIntegral μ V (liftComponent S fS) (extendZero y)

/-- Definitional unfolding of `printedPurifyStep`. -/
lemma printedPurifyStep_def {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) :
    printedPurifyStep μ S fS = fun y ↦
      fS y + ∑ V ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card - V.card) *
          marginalIntegral μ V (liftComponent S fS) (extendZero y) :=
  rfl

/-- Pointwise evaluation of `printedPurifyStep`. -/
@[simp]
lemma printedPurifyStep_apply {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S → ℝ) :
    printedPurifyStep μ S fS y =
      fS y + ∑ V ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card - V.card) *
          marginalIntegral μ V (liftComponent S fS) (extendZero y) :=
  rfl

/-- Writing `printedPurifyStep` grouped by subset cardinality `k ∈ {1, ..., |S|}` as in
Eq. (6) (`\label{eq:transform}`). -/
lemma printedPurifyStep_eq_sum_card {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S → ℝ) :
    printedPurifyStep μ S fS y =
      fS y + ∑ k ∈ Finset.Icc 1 S.card,
        ∑ V ∈ S.powerset.filter (fun V ↦ V.card = k),
          (-1 : ℝ) ^ (S.card - k) *
            marginalIntegral μ V (liftComponent S fS) (extendZero y) := by
  rw [printedPurifyStep_apply]
  congr 1
  have hmaps : ∀ V ∈ S.powerset.filter Finset.Nonempty, V.card ∈ Finset.Icc 1 S.card := by
    intro V hV
    rw [Finset.mem_filter, Finset.mem_powerset] at hV
    exact Finset.mem_Icc.mpr ⟨hV.2.card_pos, Finset.card_le_card hV.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt : (S.powerset.filter Finset.Nonempty).filter (fun V ↦ V.card = k) =
      S.powerset.filter (fun V ↦ V.card = k) := by
    ext V
    simp only [Finset.mem_filter, Finset.nonempty_iff_ne_empty]
    constructor
    · intro h; exact ⟨h.1.1, h.2⟩
    · intro h
      have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : V ≠ ∅ := by
        intro h0
        rw [h0, Finset.card_empty] at h
        omega
      exact ⟨⟨h.1, hne⟩, h.2⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  rw [(Finset.mem_filter.mp hV).2]

/-- Repaired absorption term transferred from `S` into a proper subset `S' ⊂ S`:
$-(-1)^{|S \setminus S'|} \int_{\mathcal{X}_{S \setminus S'}} f_S\, d\mu_{S \setminus S'}$. -/
def absorbTerm {p : ℕ} (μ : Fin p → Measure ℝ) (S S' : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S' → ℝ) : ℝ :=
  -(-1 : ℝ) ^ (S \ S').card *
    marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero y)

/-- Definitional unfolding of `absorbTerm`. -/
lemma absorbTerm_def {p : ℕ} (μ : Fin p → Measure ℝ) (S S' : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) :
    absorbTerm μ S S' fS = fun y ↦
      -(-1 : ℝ) ^ (S \ S').card *
        marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero y) :=
  rfl

/-- Pointwise evaluation of `absorbTerm`. -/
@[simp]
lemma absorbTerm_apply {p : ℕ} (μ : Fin p → Measure ℝ) (S S' : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S' → ℝ) :
    absorbTerm μ S S' fS y =
      -(-1 : ℝ) ^ (S \ S').card *
        marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero y) :=
  rfl

/-- The absorption term printed in Eq. (7) (`\label{eq:transform2}` of `\label{app:post}`),
using `-(-1)^{|S'|}` instead of `-(-1)^{|S \setminus S'|}`. -/
def printedAbsorbTerm {p : ℕ} (μ : Fin p → Measure ℝ) (S S' : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S' → ℝ) : ℝ :=
  -(-1 : ℝ) ^ S'.card *
    marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero y)

/-- Definitional unfolding of `printedAbsorbTerm`. -/
lemma printedAbsorbTerm_def {p : ℕ} (μ : Fin p → Measure ℝ) (S S' : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) :
    printedAbsorbTerm μ S S' fS = fun y ↦
      -(-1 : ℝ) ^ S'.card *
        marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero y) :=
  rfl

/-- Pointwise evaluation of `printedAbsorbTerm`. -/
@[simp]
lemma printedAbsorbTerm_apply {p : ℕ} (μ : Fin p → Measure ℝ) (S S' : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (y : S' → ℝ) :
    printedAbsorbTerm μ S S' fS y =
      -(-1 : ℝ) ^ S'.card *
        marginalIntegral μ (S \ S') (liftComponent S fS) (extendZero y) :=
  rfl

private lemma neg_one_pow_sub_eq_of_even {a b : ℕ} (ha : Even a) (hb : b ≤ a) :
    (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ b := by
  have hmul : (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hb, ha.neg_one_pow]
  calc
    (-1 : ℝ) ^ (a - b) = ((-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by
      rw [mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul b), mul_one]
    _ = (-1 : ℝ) ^ b := by rw [hmul, one_mul]

private lemma neg_one_pow_sub_eq_neg_of_odd {a b : ℕ} (ha : Odd a) (hb : b ≤ a) :
    (-1 : ℝ) ^ (a - b) = -((-1 : ℝ) ^ b) := by
  have hmul : (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hb, ha.neg_one_pow]
  calc
    (-1 : ℝ) ^ (a - b) = ((-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by
      rw [mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul b), mul_one]
    _ = -((-1 : ℝ) ^ b) := by rw [hmul, neg_one_mul]

/-- When `S.card` is even (for instance `d = 2`), `purifyStep` coincides with the printed
formula `printedPurifyStep`. -/
lemma purifyStep_eq_printed_of_even {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (hS : Even S.card) (fS : (S → ℝ) → ℝ) :
    purifyStep μ S fS = printedPurifyStep μ S fS := by
  ext y
  rw [purifyStep_eq_filter, printedPurifyStep_apply]
  congr 1
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hle : V.card ≤ S.card :=
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1)
  rw [neg_one_pow_sub_eq_of_even hS hle]

/-- When `S.card` is even and `S' ⊆ S`, `absorbTerm` coincides with `printedAbsorbTerm`. -/
lemma absorbTerm_eq_printed_of_even {p : ℕ} (μ : Fin p → Measure ℝ) {S S' : Finset (Fin p)}
    (hS : Even S.card) (hsub : S' ⊆ S) (fS : (S → ℝ) → ℝ) :
    absorbTerm μ S S' fS = printedAbsorbTerm μ S S' fS := by
  ext y
  rw [absorbTerm_apply, printedAbsorbTerm_apply, Finset.card_sdiff_of_subset hsub]
  rw [neg_one_pow_sub_eq_of_even hS (Finset.card_le_card hsub)]

/-- When `S.card` is odd, `purifyStep` and `printedPurifyStep` average to `fS`. -/
lemma purifyStep_add_printed_of_odd {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (hS : Odd S.card) (fS : (S → ℝ) → ℝ) (y : S → ℝ) :
    purifyStep μ S fS y + printedPurifyStep μ S fS y = 2 * fS y := by
  rw [purifyStep_eq_filter, printedPurifyStep_apply]
  have hcancel :
      ∑ V ∈ S.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ V.card * marginalIntegral μ V (liftComponent S fS) (extendZero y) +
        ∑ V ∈ S.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card - V.card) *
            marginalIntegral μ V (liftComponent S fS) (extendZero y) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun V hV ↦ ?_
    have hle : V.card ≤ S.card :=
      Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1)
    rw [neg_one_pow_sub_eq_neg_of_odd hS hle]
    ring
  linarith

/-- When `S.card` is odd and `S' ⊆ S`, `absorbTerm` is the negation of `printedAbsorbTerm`. -/
lemma absorbTerm_eq_neg_printed_of_odd {p : ℕ} (μ : Fin p → Measure ℝ) {S S' : Finset (Fin p)}
    (hS : Odd S.card) (hsub : S' ⊆ S) (fS : (S → ℝ) → ℝ) :
    absorbTerm μ S S' fS = -printedAbsorbTerm μ S S' fS := by
  ext y
  rw [Pi.neg_apply, absorbTerm_apply, printedAbsorbTerm_apply, Finset.card_sdiff_of_subset hsub]
  rw [neg_one_pow_sub_eq_neg_of_odd hS (Finset.card_le_card hsub)]
  ring

/-- `purifyStep` preserves `AllMarginalIntegrable` under probability marginals. -/
lemma allMarginalIntegrable_purifyStep {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {S : Finset (Fin p)} {fS : (S → ℝ) → ℝ}
    (hint : AllMarginalIntegrable μ (liftComponent S fS)) :
    AllMarginalIntegrable μ (liftComponent S (purifyStep μ S fS)) := by
  have heq : liftComponent S (purifyStep μ S fS) = fun x ↦
      ∑ V ∈ S.powerset, (-1 : ℝ) ^ V.card * marginalIntegral μ V (liftComponent S fS) x := by
    ext x
    simp only [liftComponent_apply, purifyStep_apply]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [marginalIntegral_liftComponent_extendZero_restrict]
  rw [heq]
  refine allMarginalIntegrable_finset_sum S.powerset fun V _ ↦ ?_
  exact allMarginalIntegrable_const_mul (allMarginalIntegrable_marginalIntegral μ V hint) _

/-- `absorbTerm` preserves `AllMarginalIntegrable` under probability marginals. -/
lemma allMarginalIntegrable_absorbTerm {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {S S' : Finset (Fin p)}
    {fS : (S → ℝ) → ℝ} (hint : AllMarginalIntegrable μ (liftComponent S fS)) :
    AllMarginalIntegrable μ (liftComponent S' (absorbTerm μ S S' fS)) := by
  have heq : liftComponent S' (absorbTerm μ S S' fS) =
      fun x ↦ -(-1 : ℝ) ^ (S \ S').card *
        marginalIntegral μ (S \ S') (liftComponent S fS) x := by
    ext x
    simp only [liftComponent_apply, absorbTerm_apply]
    rw [marginalIntegral_liftComponent_sdiff_extendZero_restrict]
  rw [heq]
  exact allMarginalIntegrable_const_mul
    (allMarginalIntegrable_marginalIntegral μ (S \ S') hint) _

/-- The repaired inclusion-exclusion operator `purifyStep μ S fS` satisfies `SumToZero` for
every coordinate subset `S`. -/
theorem sumToZero_purifyStep {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (X i)ᶜ = 0)
    (S : Finset (Fin p)) {fS : (S → ℝ) → ℝ}
    (hint : AllMarginalIntegrable μ (liftComponent S fS)) :
    SumToZero X μ S (purifyStep μ S fS) := by
  intro j z _
  rw [setIntegral_eq_integral_of_measure_compl_eq_zero (hsupp j.1)]
  have hterm : ∀ V : Finset (Fin p),
      Integrable (fun t ↦ (-1 : ℝ) ^ V.card *
        marginalIntegral μ V (liftComponent S fS) (extendZero (Function.update z j t)))
      (μ j.1) := fun V ↦ by
    simp_rw [extendZero_update]
    exact (integrable_update_of_allMarginalIntegrable
      (allMarginalIntegrable_marginalIntegral μ V hint) j.1 (extendZero z)).const_mul _
  have hsum_int :
      ∫ t, purifyStep μ S fS (Function.update z j t) ∂(μ j.1) =
        ∑ V ∈ S.powerset, (-1 : ℝ) ^ V.card *
          marginalIntegral μ {j.1} (marginalIntegral μ V (liftComponent S fS))
            (extendZero z) := by
    simp_rw [purifyStep_apply]
    rw [integral_finsetSum S.powerset fun V _ ↦ hterm V]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    simp_rw [extendZero_update, integral_const_mul, marginalIntegral_singleton]
  rw [hsum_int]
  have hpart : S.powerset =
      S.powerset.filter (fun V ↦ j.1 ∉ V) ∪ S.powerset.filter (fun V ↦ j.1 ∈ V) := by
    ext V
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
    tauto
  have hdisj_part : Disjoint (S.powerset.filter (fun V ↦ j.1 ∉ V))
      (S.powerset.filter (fun V ↦ j.1 ∈ V)) := by
    rw [Finset.disjoint_filter]
    intro V _ h1 h2
    exact h1 h2
  rw [hpart, Finset.sum_union hdisj_part]
  have hbi :
      ∑ V ∈ S.powerset.filter (fun V ↦ j.1 ∉ V), (-1 : ℝ) ^ V.card *
          marginalIntegral μ {j.1} (marginalIntegral μ V (liftComponent S fS)) (extendZero z) =
        ∑ V ∈ S.powerset.filter (fun V ↦ j.1 ∉ V),
          (-1 : ℝ) ^ V.card *
            marginalIntegral μ (insert j.1 V) (liftComponent S fS) (extendZero z) := by
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hjV : j.1 ∉ V := (Finset.mem_filter.mp hV).2
    have hdisjV : Disjoint ({j.1} : Finset (Fin p)) V := Finset.disjoint_singleton_left.mpr hjV
    have hi_union : Integrable
        (fun y : ↥(({j.1} : Finset (Fin p)) ∪ V) → ℝ ↦
          liftComponent S fS (Function.updateFinset (extendZero z) ({j.1} ∪ V) y))
        (Measure.pi fun v : ↥(({j.1} : Finset (Fin p)) ∪ V) ↦ μ v.1) :=
      hint ({j.1} ∪ V) (extendZero z)
    rw [← marginalIntegral_union μ hdisjV hi_union, Finset.singleton_union]
  have hmem :
      ∑ W ∈ S.powerset.filter (fun W ↦ j.1 ∈ W), (-1 : ℝ) ^ W.card *
          marginalIntegral μ {j.1} (marginalIntegral μ W (liftComponent S fS)) (extendZero z) =
        ∑ V ∈ S.powerset.filter (fun V ↦ j.1 ∉ V),
          (-1 : ℝ) ^ (V.card + 1) *
            marginalIntegral μ (insert j.1 V) (liftComponent S fS) (extendZero z) := by
    have hsimp :
        ∑ W ∈ S.powerset.filter (fun W ↦ j.1 ∈ W), (-1 : ℝ) ^ W.card *
            marginalIntegral μ {j.1} (marginalIntegral μ W (liftComponent S fS)) (extendZero z) =
          ∑ W ∈ S.powerset.filter (fun W ↦ j.1 ∈ W), (-1 : ℝ) ^ W.card *
            marginalIntegral μ W (liftComponent S fS) (extendZero z) := by
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      have hjW : j.1 ∈ W := (Finset.mem_filter.mp hW).2
      rw [marginalIntegral_singleton]
      have hconst : ∀ t : ℝ,
          marginalIntegral μ W (liftComponent S fS) (Function.update (extendZero z) j.1 t) =
            marginalIntegral μ W (liftComponent S fS) (extendZero z) := fun t ↦
        marginalIntegral_congr μ W (liftComponent S fS) fun i hi ↦ by
          have hij : i ≠ j.1 := fun h ↦ hi (h.symm ▸ hjW)
          exact Function.update_of_ne hij _ _
      simp_rw [hconst, integral_const, probReal_univ, one_smul]
    rw [hsimp]
    refine (Finset.sum_nbij' (fun V ↦ insert j.1 V) (fun W ↦ W.erase j.1) ?_ ?_ ?_ ?_ ?_).symm
    · intro V hV
      rw [Finset.mem_filter, Finset.mem_powerset] at hV ⊢
      exact ⟨Finset.insert_subset_iff.mpr ⟨j.2, hV.1⟩, Finset.mem_insert_self j.1 V⟩
    · intro W hW
      rw [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
      exact ⟨(Finset.erase_subset j.1 W).trans hW.1, Finset.notMem_erase j.1 W⟩
    · intro V hV
      exact Finset.erase_insert (Finset.mem_filter.mp hV).2
    · intro W hW
      exact Finset.insert_erase (Finset.mem_filter.mp hW).2
    · intro V hV
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hV).2]
  rw [hbi, hmem, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun V _ ↦ ?_
  rw [pow_succ]
  ring

/-- Pointwise cancellation: the purified component plus all lower-order absorption terms equals
the original component `fS (S.restrict x)`. -/
theorem purifyStep_add_absorb_sum {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    (fS : (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    purifyStep μ S fS (S.restrict x) +
        ∑ S' ∈ S.ssubsets, absorbTerm μ S S' fS (S'.restrict x) =
      fS (S.restrict x) := by
  have hpur : purifyStep μ S fS (S.restrict x) =
      fS (S.restrict x) + ∑ V ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ V.card * marginalIntegral μ V (liftComponent S fS) x := by
    rw [purifyStep_eq_filter]
    congr 1
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [marginalIntegral_liftComponent_extendZero_restrict]
  have habs :
      ∑ S' ∈ S.ssubsets, absorbTerm μ S S' fS (S'.restrict x) =
        ∑ V ∈ S.powerset.filter Finset.Nonempty,
          -((-1 : ℝ) ^ V.card * marginalIntegral μ V (liftComponent S fS) x) := by
    refine Finset.sum_nbij' (fun S' ↦ S \ S') (fun V ↦ S \ V) ?_ ?_ ?_ ?_ ?_
    · intro S' hS'
      rw [Finset.mem_ssubsets] at hS'
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset, Finset.sdiff_nonempty.mpr (fun hsub ↦ hS'.not_subset hsub)⟩
    · intro V hV
      rw [Finset.mem_filter, Finset.mem_powerset] at hV
      rw [Finset.mem_ssubsets]
      exact Finset.sdiff_ssubset hV.1 hV.2
    · intro S' hS'
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_ssubsets.mp hS').subset
    · intro V hV
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1)
    · intro S' _
      rw [absorbTerm_apply, marginalIntegral_liftComponent_sdiff_extendZero_restrict]
      ring
  rw [hpur, habs, add_assoc, ← Finset.sum_add_distrib]
  simp

end PurificationOperators

section TopDownPostProcessing

/-- One level `k` of the top-down post-processing algorithm: purifies every component `S'` of
cardinality `k` (when `k ≥ 1`) and absorbs its excess into all proper subsets `S' ⊂ S`. -/
def postProcessLevel {p : ℕ} (μ : Fin p → Measure ℝ) (k : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    ∀ S : Finset (Fin p), (S → ℝ) → ℝ :=
  fun S' y ↦
    if S'.card = k then
      if k = 0 then f S' y else purifyStep μ S' (f S') y
    else if S'.card < k then
      f S' y + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
        (fun S ↦ S.card = k ∧ S' ⊂ S), absorbTerm μ S S' (f S) y
    else f S' y

/-- Definitional unfolding of `postProcessLevel`. -/
lemma postProcessLevel_def {p : ℕ} (μ : Fin p → Measure ℝ) (k : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    postProcessLevel μ k f = fun S' y ↦
      if S'.card = k then
        if k = 0 then f S' y else purifyStep μ S' (f S') y
      else if S'.card < k then
        f S' y + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
          (fun S ↦ S.card = k ∧ S' ⊂ S), absorbTerm μ S S' (f S) y
      else f S' y :=
  rfl

/-- Pointwise evaluation of `postProcessLevel`. -/
@[simp]
lemma postProcessLevel_apply {p : ℕ} (μ : Fin p → Measure ℝ) (k : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) (S' : Finset (Fin p)) (y : S' → ℝ) :
    postProcessLevel μ k f S' y =
      if S'.card = k then
        if k = 0 then f S' y else purifyStep μ S' (f S') y
      else if S'.card < k then
        f S' y + ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
          (fun S ↦ S.card = k ∧ S' ⊂ S), absorbTerm μ S S' (f S) y
      else f S' y :=
  rfl

/-- Level `0` leaves components unchanged. -/
@[simp]
lemma postProcessLevel_zero {p : ℕ} (μ : Fin p → Measure ℝ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    postProcessLevel μ 0 f = f := by
  ext S' y
  simp [postProcessLevel_apply]

/-- Components with cardinality strictly above `k` are untouched by `postProcessLevel μ k`. -/
lemma postProcessLevel_of_gt {p : ℕ} (μ : Fin p → Measure ℝ) {k : ℕ}
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) {S' : Finset (Fin p)} (hS' : k < S'.card) :
    postProcessLevel μ k f S' = f S' := by
  ext y
  have h1 : S'.card ≠ k := by omega
  have h2 : ¬S'.card < k := by omega
  simp [postProcessLevel_apply, h1, h2]

/-- Components with cardinality `k ≥ 1` are purified by `postProcessLevel μ k`. -/
lemma postProcessLevel_of_eq {p : ℕ} (μ : Fin p → Measure ℝ) {k : ℕ} (hk : k ≠ 0)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) {S' : Finset (Fin p)} (hS' : S'.card = k) :
    postProcessLevel μ k f S' = purifyStep μ S' (f S') := by
  ext y
  simp [postProcessLevel_apply, hS', hk]

/-- Sequential top-down purification from cardinality `k` down to `1`. -/
def postProcessSeq {p : ℕ} (μ : Fin p → Measure ℝ) :
    ℕ → (∀ S : Finset (Fin p), (S → ℝ) → ℝ) → (∀ S : Finset (Fin p), (S → ℝ) → ℝ)
  | 0, f => f
  | k + 1, f => postProcessSeq μ k (postProcessLevel μ (k + 1) f)

/-- Base case of `postProcessSeq`. -/
@[simp]
lemma postProcessSeq_zero {p : ℕ} (μ : Fin p → Measure ℝ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    postProcessSeq μ 0 f = f := rfl

/-- Recursive step of `postProcessSeq`. -/
@[simp]
lemma postProcessSeq_succ {p : ℕ} (μ : Fin p → Measure ℝ) (k : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    postProcessSeq μ (k + 1) f = postProcessSeq μ k (postProcessLevel μ (k + 1) f) := rfl

/-- Updated intercept after top-down post-processing up to order `d` (absorbing all `S' = ∅`
contributions into `β₀`). -/
def postProcessIntercept {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ) (β₀ : ℝ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) : ℝ :=
  β₀ + postProcessSeq μ d f ∅ (Finset.restrict ∅ (0 : Fin p → ℝ))

/-- Definitional unfolding of `postProcessIntercept`. -/
lemma postProcessIntercept_def {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ) (β₀ : ℝ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    postProcessIntercept μ d β₀ f =
      β₀ + postProcessSeq μ d f ∅ (Finset.restrict ∅ (0 : Fin p → ℝ)) :=
  rfl

/-- Updated component family after top-down post-processing up to order `d`, with the empty
component normalized to `0`. -/
def postProcessComponents {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    ∀ S : Finset (Fin p), (S → ℝ) → ℝ :=
  fun S ↦ if S = ∅ then 0 else postProcessSeq μ d f S

/-- Definitional unfolding of `postProcessComponents`. -/
lemma postProcessComponents_def {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) :
    postProcessComponents μ d f = fun S ↦ if S = ∅ then 0 else postProcessSeq μ d f S :=
  rfl

/-- Pointwise evaluation of `postProcessComponents`. -/
@[simp]
lemma postProcessComponents_apply {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) (S : Finset (Fin p)) (y : S → ℝ) :
    postProcessComponents μ d f S y =
      if S = ∅ then 0 else postProcessSeq μ d f S y := by
  by_cases hS : S = ∅ <;> simp [postProcessComponents_def, hS]

/-- `postProcessLevel` preserves `AllMarginalIntegrable` for all subsets of cardinality `≤ d`. -/
lemma postProcessLevel_allMarginalIntegrable {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {d k : ℕ} (hk : k ≤ d)
    {f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ}
    (hf : ∀ S : Finset (Fin p), S.card ≤ d → AllMarginalIntegrable μ (liftComponent S (f S))) :
    ∀ S : Finset (Fin p), S.card ≤ d →
      AllMarginalIntegrable μ (liftComponent S (postProcessLevel μ k f S)) := by
  intro S' hS'
  by_cases heq : S'.card = k
  · by_cases hk0 : k = 0
    · subst hk0
      simpa using hf S' hS'
    · rw [postProcessLevel_of_eq μ hk0 f heq]
      exact allMarginalIntegrable_purifyStep μ (hf S' hS')
  · by_cases hlt : S'.card < k
    · have hlift : liftComponent S' (postProcessLevel μ k f S') =
          fun x ↦ liftComponent S' (f S') x +
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter
              (fun S ↦ S.card = k ∧ S' ⊂ S),
              liftComponent S' (absorbTerm μ S S' (f S)) x := by
        ext x
        simp [liftComponent_apply, postProcessLevel_apply, heq, hlt]
      rw [hlift]
      refine allMarginalIntegrable_add (hf S' hS')
        (allMarginalIntegrable_finset_sum _ fun S hS ↦ ?_)
      have hSm := (Finset.mem_filter.mp hS).2
      exact allMarginalIntegrable_absorbTerm μ (hf S (hSm.1 ▸ hk))
    · have hgt : k < S'.card := by omega
      rw [postProcessLevel_of_gt μ f hgt]
      exact hf S' hS'

/-- `postProcessSeq` preserves `AllMarginalIntegrable` for all subsets of cardinality `≤ d`. -/
lemma postProcessSeq_allMarginalIntegrable {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {d k : ℕ} (hk : k ≤ d)
    {f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ}
    (hf : ∀ S : Finset (Fin p), S.card ≤ d → AllMarginalIntegrable μ (liftComponent S (f S))) :
    ∀ S : Finset (Fin p), S.card ≤ d →
      AllMarginalIntegrable μ (liftComponent S (postProcessSeq μ k f S)) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
      exact ih (Nat.le_of_succ_le hk) (postProcessLevel_allMarginalIntegrable μ hk hf)

/-- `postProcessSeq μ k` ensures `SumToZero` on every component of cardinality `≤ d` once all
components strictly above level `k` already satisfy `SumToZero`. -/
lemma postProcessSeq_sumToZero {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (X i)ᶜ = 0)
    {d k : ℕ} (hk : k ≤ d) {f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ}
    (hint : ∀ S : Finset (Fin p), S.card ≤ d → AllMarginalIntegrable μ (liftComponent S (f S)))
    (habove : ∀ S : Finset (Fin p), k < S.card → S.card ≤ d → SumToZero X μ S (f S)) :
    ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (postProcessSeq μ k f S) := by
  induction k generalizing f with
  | zero =>
      intro S hS
      by_cases h0 : S.card = 0
      · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
        exact sumToZero_empty X μ _
      · exact habove S (Nat.pos_of_ne_zero h0) hS
  | succ k ih =>
      refine ih (Nat.le_of_succ_le hk) (postProcessLevel_allMarginalIntegrable μ hk hint) ?_
      intro S hSk hSd
      by_cases heq : S.card = k + 1
      · rw [postProcessLevel_of_eq μ (Nat.succ_ne_zero k) f heq]
        exact sumToZero_purifyStep X μ hsupp S (hint S hSd)
      · have hgt : k + 1 < S.card := by omega
        rw [postProcessLevel_of_gt μ f hgt]
        exact habove S hgt hSd

/-- Every level `k ≤ d` of `postProcessLevel` preserves the total `GA^dM` component sum. -/
lemma sum_postProcessLevel {p : ℕ} (μ : Fin p → Measure ℝ) {d k : ℕ} (hk : k ≤ d)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d),
        postProcessLevel μ k f S (S.restrict x) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d),
        f S (S.restrict x) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · let Fd := (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d)
    suffices hdiff :
        ∑ S' ∈ Fd, (postProcessLevel μ k f S' (S'.restrict x) - f S' (S'.restrict x)) = 0 by
      have hsub := Finset.sum_sub_distrib
        (s := Fd) (fun S' ↦ postProcessLevel μ k f S' (S'.restrict x))
        (fun S' ↦ f S' (S'.restrict x))
      linarith
    have hsplit : ∀ S' ∈ Fd,
        postProcessLevel μ k f S' (S'.restrict x) - f S' (S'.restrict x) =
          (if S'.card = k then
              -∑ S'' ∈ S'.ssubsets, absorbTerm μ S' S'' (f S') (S''.restrict x)
            else 0) +
          (if S'.card < k then
              ∑ S ∈ Fd.filter (fun S ↦ S.card = k ∧ S' ⊂ S),
                absorbTerm μ S S' (f S) (S'.restrict x)
            else 0) := by
      intro S' _
      by_cases heq : S'.card = k
      · simp only [postProcessLevel_apply, heq, ↓reduceIte, hk0, lt_self_iff_false, add_zero]
        linarith [purifyStep_add_absorb_sum μ S' (f S') x]
      · by_cases hlt : S'.card < k
        · have hfilt : (Finset.univ : Finset (Finset (Fin p))).filter
              (fun S ↦ S.card = k ∧ S' ⊂ S) =
              Fd.filter (fun S ↦ S.card = k ∧ S' ⊂ S) := by
            ext S
            simp only [Fd, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hk, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
          simp only [postProcessLevel_apply, heq, ↓reduceIte, hlt, zero_add, hfilt]
          ring
        · simp [postProcessLevel_apply, heq, hlt]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 :
        ∑ S' ∈ Fd, (if S'.card = k then
            -∑ S'' ∈ S'.ssubsets, absorbTerm μ S' S'' (f S') (S''.restrict x) else 0) =
          -∑ S ∈ Fd.filter (fun S ↦ S.card = k),
            ∑ S' ∈ S.ssubsets, absorbTerm μ S S' (f S) (S'.restrict x) := by
      rw [← Finset.sum_filter, Finset.sum_neg_distrib]
    have h2 :
        ∑ S' ∈ Fd, (if S'.card < k then
            ∑ S ∈ Fd.filter (fun S ↦ S.card = k ∧ S' ⊂ S),
              absorbTerm μ S S' (f S) (S'.restrict x) else 0) =
          ∑ S ∈ Fd.filter (fun S ↦ S.card = k),
            ∑ S' ∈ S.ssubsets, absorbTerm μ S S' (f S) (S'.restrict x) := by
      rw [← Finset.sum_filter]
      have hcomm :
          ∑ S' ∈ Fd.filter (fun S' ↦ S'.card < k),
              ∑ S ∈ Fd.filter (fun S ↦ S.card = k ∧ S' ⊂ S),
                absorbTerm μ S S' (f S) (S'.restrict x) =
            ∑ S' ∈ Fd.filter (fun S' ↦ S'.card < k),
              ∑ S ∈ Fd.filter (fun S ↦ S.card = k),
                if S' ⊂ S then absorbTerm μ S S' (f S) (S'.restrict x) else 0 := by
        refine Finset.sum_congr rfl fun S' _ ↦ ?_
        have hfeq : Fd.filter (fun S ↦ S.card = k ∧ S' ⊂ S) =
            (Fd.filter (fun S ↦ S.card = k)).filter (fun S ↦ S' ⊂ S) := by
          ext S
          simp only [Finset.mem_filter]
          tauto
        rw [hfeq, Finset.sum_filter]
      rw [hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext S'
      simp only [Finset.mem_filter, Finset.mem_ssubsets, Fd, Finset.mem_univ, true_and] at hS ⊢
      constructor
      · intro h
        exact h.2
      · intro hsub
        have hlt' : S'.card < k := hS.2 ▸ Finset.card_lt_card hsub
        exact ⟨⟨hlt'.le.trans hk, hlt'⟩, hsub⟩
    rw [h1, h2, neg_add_cancel]

/-- Top-down post-processing preserves `gaModel` pointwise at every intermediate level `k ≤ d`. -/
lemma postProcessSeq_preserves_total {p : ℕ} (μ : Fin p → Measure ℝ) {d k : ℕ} (hk : k ≤ d)
    (β₀ : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    gaModel d β₀ (postProcessSeq μ k f) x = gaModel d β₀ f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      rw [postProcessSeq_succ, ih (Nat.le_of_succ_le hk)]
      simp only [gaModel_apply]
      rw [sum_postProcessLevel μ hk]

/-- Main theorem (sum-to-zero property): after top-down purification from order `d` down to `1`,
every component of order `≤ d` satisfies `SumToZero`. -/
theorem postProcess_sumToZero {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (X i)ᶜ = 0)
    (d : ℕ) {f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ}
    (hint : ∀ S : Finset (Fin p), S.card ≤ d → AllMarginalIntegrable μ (liftComponent S (f S))) :
    ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (postProcessComponents μ d f S) := by
  intro S hS
  by_cases h0 : S = ∅
  · subst h0
    exact sumToZero_empty X μ _
  · have hseq : SumToZero X μ S (postProcessSeq μ d f S) :=
      postProcessSeq_sumToZero X μ hsupp (le_refl d) hint
        (fun S' hgt hle ↦ (Nat.not_lt.mpr hle hgt).elim) S hS
    have heq : postProcessComponents μ d f S = postProcessSeq μ d f S := by
      ext y
      simp [postProcessComponents_apply, h0]
    rwa [heq]

/-- Main theorem (model preservation): top-down purification with intercept absorption into `β₀`
preserves `gaModel d β₀ f x` identically for all `x : Fin p → ℝ`. -/
theorem postProcess_preserves_total {p : ℕ} (μ : Fin p → Measure ℝ) (d : ℕ) (β₀ : ℝ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) (x : Fin p → ℝ) :
    gaModel d (postProcessIntercept μ d β₀ f) (postProcessComponents μ d f) x =
      gaModel d β₀ f x := by
  set Fd := (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d)
  have hmem0 : (∅ : Finset (Fin p)) ∈ Fd := by
    simp [Fd]
  have hseq := postProcessSeq_preserves_total μ (le_refl d) β₀ f x
  simp only [gaModel_apply, postProcessIntercept_def] at hseq ⊢
  change β₀ + postProcessSeq μ d f ∅ (Finset.restrict ∅ (0 : Fin p → ℝ)) +
      ∑ S ∈ Fd, postProcessComponents μ d f S (S.restrict x) =
    β₀ + ∑ S ∈ Fd, f S (S.restrict x)
  rw [← Finset.add_sum_erase Fd (fun S ↦ postProcessComponents μ d f S (S.restrict x)) hmem0]
  have h0comp : postProcessComponents μ d f ∅ (Finset.restrict ∅ x) = 0 := by
    simp [postProcessComponents_apply]
  have hrest :
      ∑ S ∈ Fd.erase ∅, postProcessComponents μ d f S (S.restrict x) =
        ∑ S ∈ Fd.erase ∅, postProcessSeq μ d f S (S.restrict x) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
    simp [postProcessComponents_apply, hne]
  have hsub0 : Finset.restrict (∅ : Finset (Fin p)) x =
      Finset.restrict (∅ : Finset (Fin p)) (0 : Fin p → ℝ) := by
    ext ⟨i, hi⟩
    exact (Finset.notMem_empty i hi).elim
  rw [h0comp, zero_add, hrest, add_assoc, ← hsub0,
    Finset.add_sum_erase Fd (fun S ↦ postProcessSeq μ d f S (S.restrict x)) hmem0]
  exact hseq

end TopDownPostProcessing

section OddDegreeCounterexamples

/-- Unit hypercube feature domains `[0, 1]^p`. -/
def unitDomain (p : ℕ) : Fin p → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Pointwise evaluation of `unitDomain`. -/
@[simp]
lemma unitDomain_apply (p : ℕ) (i : Fin p) : unitDomain p i = Set.Icc (0 : ℝ) 1 := rfl

/-- Uniform probability measures on `[0, 1]^p`. -/
def unitMeasure (p : ℕ) : Fin p → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Pointwise evaluation of `unitMeasure`. -/
@[simp]
lemma unitMeasure_apply (p : ℕ) (i : Fin p) :
    unitMeasure p i = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- Each marginal `unitMeasure p i` is a probability measure. -/
lemma isProbabilityMeasure_unitMeasure (p : ℕ) (i : Fin p) :
    IsProbabilityMeasure (unitMeasure p i) := by
  refine ⟨?_⟩
  rw [unitMeasure_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Each marginal `unitMeasure p i` is supported on `[0, 1]`. -/
lemma unitMeasure_compl_eq_zero (p : ℕ) (i : Fin p) :
    unitMeasure p i (unitDomain p i)ᶜ = 0 := by
  rw [unitDomain_apply, unitMeasure_apply, Measure.restrict_apply measurableSet_Icc.compl]
  simp

private lemma integral_unitMeasure (g : ℝ → ℝ) :
    ∫ t, g t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = ∫ t in (0 : ℝ)..1, g t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma setIntegral_unitDomain (g : ℝ → ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, g t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hcompl : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    unitMeasure_compl_eq_zero 1 0
  rw [setIntegral_eq_integral_of_measure_compl_eq_zero hcompl, integral_unitMeasure]

private lemma integral_id_interval_unit : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hsym : (∫ t in (0 : ℝ)..1, (1 - t)) = ∫ t in (0 : ℝ)..1, t := by
    simpa using intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) 1 (a := 0) (b := 1)
  have hsub :
      (∫ t in (0 : ℝ)..1, (1 - t)) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (continuous_id.intervalIntegrable 0 1)
  have hconst : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  linarith

private lemma allMarginalIntegrable_unitMeasure_of_continuous {p : ℕ} {h : (Fin p → ℝ) → ℝ}
    (hc : Continuous h) : AllMarginalIntegrable (unitMeasure p) h := by
  intro V x
  let _inst : ∀ i, IsProbabilityMeasure (unitMeasure p i) := isProbabilityMeasure_unitMeasure p
  let K : Set (V → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hup_cont : Continuous (fun y : V → ℝ ↦ Function.updateFinset x V y) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ V
    · simp only [Function.updateFinset, hi, ↓reduceDIte]
      exact continuous_apply (⟨i, hi⟩ : V)
    · simp only [Function.updateFinset, hi, ↓reduceDIte]
      exact continuous_const
  have hg_cont : Continuous (fun y : V → ℝ ↦ h (Function.updateFinset x V y)) := hc.comp hup_cont
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hg_cont.continuousOn
  have hK_compl : (Measure.pi fun v : V ↦ unitMeasure p v.1) Kᶜ = 0 := by
    rw [measure_compl hK_meas (measure_ne_top _ _)]
    have hK_one : (Measure.pi fun v : V ↦ unitMeasure p v.1) K = 1 := by
      simp only [K, Measure.pi_pi]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      rw [unitMeasure_apply, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    rw [hK_one, measure_univ, tsub_self]
  have hae : ∀ᵐ y ∂(Measure.pi fun v : V ↦ unitMeasure p v.1),
      ‖h (Function.updateFinset x V y)‖ ≤ C := by
    filter_upwards [mem_ae_iff.mpr hK_compl] with y hy
    exact hC y hy
  exact Integrable.of_bound hg_cont.measurable.aestronglyMeasurable C hae

/-- When `S.card` is odd, integrating `printedPurifyStep μ S fS` along any coordinate `j ∈ S`
gives twice the coordinate integral of `fS` (so `printedPurifyStep` violates `SumToZero`
whenever `fS` does not already have zero coordinate integral). -/
lemma odd_printedPurifyStep_setIntegral_eq_two_mul {p : ℕ} (X : Fin p → Set ℝ)
    (μ : Fin p → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (X i)ᶜ = 0)
    {S : Finset (Fin p)} (hS : Odd S.card) {fS : (S → ℝ) → ℝ}
    (hint : AllMarginalIntegrable μ (liftComponent S fS))
    (j : S) {z : S → ℝ} (hz : ∀ i : S, i ≠ j → z i ∈ X i.1) :
    ∫ t in X j.1, printedPurifyStep μ S fS (Function.update z j t) ∂(μ j.1) =
      2 * ∫ t in X j.1, fS (Function.update z j t) ∂(μ j.1) := by
  have hprint_eq : ∀ y : S → ℝ,
      printedPurifyStep μ S fS y = 2 * fS y - purifyStep μ S fS y := fun y ↦ by
    linarith [purifyStep_add_printed_of_odd μ hS fS y]
  simp_rw [hprint_eq, setIntegral_eq_integral_of_measure_compl_eq_zero (hsupp j.1)]
  have hf_int : Integrable (fun t ↦ fS (Function.update z j t)) (μ j.1) := by
    have h1 := integrable_update_of_allMarginalIntegrable hint j.1 (extendZero z)
    refine h1.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← extendZero_update, liftComponent_extendZero]
  have hp_int : Integrable (fun t ↦ purifyStep μ S fS (Function.update z j t)) (μ j.1) := by
    have h1 := integrable_update_of_allMarginalIntegrable
      (allMarginalIntegrable_purifyStep μ hint) j.1 (extendZero z)
    refine h1.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← extendZero_update, liftComponent_extendZero]
  have hp_zero : ∫ t, purifyStep μ S fS (Function.update z j t) ∂(μ j.1) = 0 := by
    rw [← setIntegral_eq_integral_of_measure_compl_eq_zero (hsupp j.1)]
    exact sumToZero_purifyStep X μ hsupp S hint j z hz
  rw [integral_sub (hf_int.const_mul 2) hp_int, integral_const_mul, hp_zero, sub_zero]

/-- 1D counterexample function `f(x₀) = x₀` on `[0, 1]`. -/
def counterexampleFun1 : (↥(Finset.univ : Finset (Fin 1)) → ℝ) → ℝ :=
  fun y ↦ y ⟨0, Finset.mem_univ 0⟩

/-- Explicit evaluation of `printedPurifyStep` on `counterexampleFun1`: the printed formula
shifts `x₀` by `+1/2` instead of `-1/2`. -/
lemma printedPurifyStep_counterexampleFun1 (y : ↥(Finset.univ : Finset (Fin 1)) → ℝ) :
    printedPurifyStep (unitMeasure 1) (Finset.univ : Finset (Fin 1)) counterexampleFun1 y =
      y ⟨0, Finset.mem_univ 0⟩ + 1 / 2 := by
  have hfilt : (Finset.univ : Finset (Fin 1)).powerset.filter Finset.Nonempty =
      {(Finset.univ : Finset (Fin 1))} := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro ⟨_, hne⟩
      ext i
      fin_cases i
      obtain ⟨j, hj⟩ := hne
      fin_cases j
      simpa using hj
    · intro hV
      subst hV
      exact ⟨Finset.Subset.rfl, ⟨0, Finset.mem_univ 0⟩⟩
  rw [printedPurifyStep_apply, hfilt, Finset.sum_singleton]
  have hcard : (Finset.univ : Finset (Fin 1)).card = 1 := Finset.card_fin 1
  rw [hcard, Nat.sub_self, pow_zero, one_mul]
  have hm : marginalIntegral (unitMeasure 1) (Finset.univ : Finset (Fin 1))
      (liftComponent Finset.univ counterexampleFun1) (extendZero y) = 1 / 2 := by
    have huniv1 : (Finset.univ : Finset (Fin 1)) = ({0} : Finset (Fin 1)) := by
      ext i; fin_cases i; simp
    have hV : marginalIntegral (unitMeasure 1) (Finset.univ : Finset (Fin 1))
          (liftComponent Finset.univ counterexampleFun1) (extendZero y) =
        marginalIntegral (unitMeasure 1) ({0} : Finset (Fin 1))
          (liftComponent Finset.univ counterexampleFun1) (extendZero y) :=
      congrArg (fun V ↦ marginalIntegral (unitMeasure 1) V
        (liftComponent Finset.univ counterexampleFun1) (extendZero y)) huniv1
    rw [hV, marginalIntegral_singleton]
    have heq : (fun t ↦ liftComponent Finset.univ counterexampleFun1
        (Function.update (extendZero y) 0 t)) = fun t ↦ t := by
      ext t
      simp [counterexampleFun1, liftComponent_apply]
    rw [heq, unitMeasure_apply, integral_unitMeasure, integral_id_interval_unit]
  rw [hm]
  rfl

/-- Counterexample 1 (`d = 1`, `p = 1`): `printedPurifyStep` fails `SumToZero` for
`f(x₀) = x₀` on `[0, 1]`. -/
theorem not_sumToZero_printedPurifyStep_d1 :
    ¬ SumToZero (unitDomain 1) (unitMeasure 1) (Finset.univ : Finset (Fin 1))
        (printedPurifyStep (unitMeasure 1) Finset.univ counterexampleFun1) := by
  intro hsum
  have h0 := hsum ⟨0, Finset.mem_univ 0⟩ (fun _ ↦ 0) fun i hi ↦ (hi (Subsingleton.elim i _)).elim
  have hval :
      ∫ t in unitDomain 1 0,
          printedPurifyStep (unitMeasure 1) Finset.univ counterexampleFun1
            (Function.update (fun _ ↦ 0) ⟨0, Finset.mem_univ 0⟩ t)
          ∂(unitMeasure 1 0) = 1 := by
    have hfun : ∀ t : ℝ,
        printedPurifyStep (unitMeasure 1) Finset.univ counterexampleFun1
          (Function.update (fun _ ↦ 0) ⟨0, Finset.mem_univ 0⟩ t) = t + 1 / 2 := fun t ↦ by
      rw [printedPurifyStep_counterexampleFun1, Function.update_self]
    simp_rw [hfun, unitDomain_apply, unitMeasure_apply, setIntegral_unitDomain]
    have hadd : (∫ t in (0 : ℝ)..1, t + 1 / 2) =
        (∫ t in (0 : ℝ)..1, t) + ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_add (continuous_id.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
    rw [hadd, integral_id_interval_unit]
    norm_num
  linarith

/-- On `counterexampleFun1`, the repaired `purifyStep` satisfies `SumToZero` on `[0, 1]`. -/
theorem sumToZero_purifyStep_counterexampleFun1 :
    SumToZero (unitDomain 1) (unitMeasure 1) (Finset.univ : Finset (Fin 1))
      (purifyStep (unitMeasure 1) Finset.univ counterexampleFun1) := by
  let _inst : ∀ i, IsProbabilityMeasure (unitMeasure 1 i) := isProbabilityMeasure_unitMeasure 1
  have hcont : Continuous (liftComponent (Finset.univ : Finset (Fin 1)) counterexampleFun1) := by
    change Continuous (fun x : Fin 1 → ℝ ↦ x 0)
    exact continuous_apply 0
  exact sumToZero_purifyStep (unitDomain 1) (unitMeasure 1) (unitMeasure_compl_eq_zero 1)
    Finset.univ (allMarginalIntegrable_unitMeasure_of_continuous hcont)

/-- On `counterexampleFun1` with `S' = ∅`, `printedAbsorbTerm` outputs `-1/2` whereas the
repaired `absorbTerm` outputs `1/2`. -/
lemma printedAbsorbTerm_vs_absorbTerm_d1 :
    printedAbsorbTerm (unitMeasure 1) Finset.univ ∅ counterexampleFun1
          (Finset.restrict (∅ : Finset (Fin 1)) (0 : Fin 1 → ℝ)) = -(1 / 2 : ℝ) ∧
      absorbTerm (unitMeasure 1) Finset.univ ∅ counterexampleFun1
          (Finset.restrict (∅ : Finset (Fin 1)) (0 : Fin 1 → ℝ)) = (1 / 2 : ℝ) := by
  have hm :
      marginalIntegral (unitMeasure 1) (Finset.univ \ ∅)
          (liftComponent (Finset.univ : Finset (Fin 1)) counterexampleFun1)
          (extendZero (Finset.restrict (∅ : Finset (Fin 1)) (0 : Fin 1 → ℝ))) = 1 / 2 := by
    have hsdiff : (Finset.univ : Finset (Fin 1)) \ ∅ = ({0} : Finset (Fin 1)) := by
      ext i; fin_cases i; simp
    rw [hsdiff, marginalIntegral_singleton]
    have heq : (fun t ↦ liftComponent Finset.univ counterexampleFun1
        (Function.update (extendZero (Finset.restrict (∅ : Finset (Fin 1)) (0 : Fin 1 → ℝ)))
          0 t)) = fun t ↦ t := by
      ext t; simp [counterexampleFun1, liftComponent_apply]
    rw [heq, unitMeasure_apply, integral_unitMeasure, integral_id_interval_unit]
  rw [printedAbsorbTerm_apply, absorbTerm_apply, hm]
  norm_num

/-- 3D interaction counterexample function `f(x₀, x₁, x₂) = x₀ x₁ x₂` on `[0, 1]^3`. -/
def counterexampleFun3 : (↥(Finset.univ : Finset (Fin 3)) → ℝ) → ℝ :=
  fun y ↦ ∏ i : ↥(Finset.univ : Finset (Fin 3)), y i

/-- Counterexample 2 (`d = 3`, `p = 3`): `printedPurifyStep` fails `SumToZero` for the
3-way interaction `f(x₀, x₁, x₂) = x₀ x₁ x₂` on `[0, 1]^3`. -/
theorem not_sumToZero_printedPurifyStep_d3 :
    ¬ SumToZero (unitDomain 3) (unitMeasure 3) (Finset.univ : Finset (Fin 3))
        (printedPurifyStep (unitMeasure 3) Finset.univ counterexampleFun3) := by
  intro hsum
  let _inst : ∀ i, IsProbabilityMeasure (unitMeasure 3 i) := isProbabilityMeasure_unitMeasure 3
  let j0 : ↥(Finset.univ : Finset (Fin 3)) := ⟨0, Finset.mem_univ 0⟩
  let z1 : ↥(Finset.univ : Finset (Fin 3)) → ℝ := fun _ ↦ 1
  have hz1 : ∀ i : ↥(Finset.univ : Finset (Fin 3)), i ≠ j0 → z1 i ∈ unitDomain 3 i.1 := by
    intro i _
    dsimp only [z1]
    simp [unitDomain_apply]
  have h0 := hsum j0 z1 hz1
  have hcont : Continuous (liftComponent (Finset.univ : Finset (Fin 3)) counterexampleFun3) := by
    change Continuous (fun x : Fin 3 → ℝ ↦ ∏ i : ↥(Finset.univ : Finset (Fin 3)), x i.1)
    exact continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i.1
  have hodd : Odd (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_fin]
    exact ⟨1, rfl⟩
  have h2 := odd_printedPurifyStep_setIntegral_eq_two_mul (unitDomain 3) (unitMeasure 3)
    (unitMeasure_compl_eq_zero 3) hodd (allMarginalIntegrable_unitMeasure_of_continuous hcont)
    j0 hz1
  have hfun : ∀ t : ℝ, counterexampleFun3 (Function.update z1 j0 t) = t := fun t ↦ by
    simp only [counterexampleFun3]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j0), Function.update_self]
    have hprod1 : ∏ i ∈ Finset.univ.erase j0, Function.update z1 j0 t i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod1, one_mul]
  have hval :
      ∫ t in unitDomain 3 0, counterexampleFun3 (Function.update z1 j0 t) ∂(unitMeasure 3 0) =
        1 / 2 := by
    simp_rw [hfun, unitDomain_apply, unitMeasure_apply]
    rw [setIntegral_unitDomain, integral_id_interval_unit]
  rw [h0] at h2
  change 0 = 2 * ∫ t in unitDomain 3 0, counterexampleFun3 (Function.update z1 j0 t)
      ∂(unitMeasure 3 0) at h2
  rw [hval] at h2
  norm_num at h2

/-- On `counterexampleFun3`, the repaired `purifyStep` satisfies `SumToZero` on `[0, 1]^3`. -/
theorem sumToZero_purifyStep_counterexampleFun3 :
    SumToZero (unitDomain 3) (unitMeasure 3) (Finset.univ : Finset (Fin 3))
      (purifyStep (unitMeasure 3) Finset.univ counterexampleFun3) := by
  let _inst : ∀ i, IsProbabilityMeasure (unitMeasure 3 i) := isProbabilityMeasure_unitMeasure 3
  have hcont : Continuous (liftComponent (Finset.univ : Finset (Fin 3)) counterexampleFun3) := by
    change Continuous (fun x : Fin 3 → ℝ ↦ ∏ i : ↥(Finset.univ : Finset (Fin 3)), x i.1)
    exact continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i.1
  exact sumToZero_purifyStep (unitDomain 3) (unitMeasure 3) (unitMeasure_compl_eq_zero 3)
    Finset.univ (allMarginalIntegrable_unitMeasure_of_continuous hcont)

/-- On `counterexampleFun3` with `S' = ∅`, `printedAbsorbTerm` outputs `-1/8` whereas the
repaired `absorbTerm` outputs `1/8`. -/
lemma printedAbsorbTerm_vs_absorbTerm_d3 :
    printedAbsorbTerm (unitMeasure 3) Finset.univ ∅ counterexampleFun3
          (Finset.restrict (∅ : Finset (Fin 3)) (0 : Fin 3 → ℝ)) = -(1 / 8 : ℝ) ∧
      absorbTerm (unitMeasure 3) Finset.univ ∅ counterexampleFun3
          (Finset.restrict (∅ : Finset (Fin 3)) (0 : Fin 3 → ℝ)) = (1 / 8 : ℝ) := by
  let _inst : ∀ i, IsProbabilityMeasure (unitMeasure 3 i) := isProbabilityMeasure_unitMeasure 3
  have hm :
      marginalIntegral (unitMeasure 3) (Finset.univ \ ∅)
          (liftComponent (Finset.univ : Finset (Fin 3)) counterexampleFun3)
          (extendZero (Finset.restrict (∅ : Finset (Fin 3)) (0 : Fin 3 → ℝ))) = 1 / 8 := by
    rw [Finset.sdiff_empty, marginalIntegral_apply]
    have hinteg : ∀ y : ↥(Finset.univ : Finset (Fin 3)) → ℝ,
        liftComponent (Finset.univ : Finset (Fin 3)) counterexampleFun3
          (Function.updateFinset
            (extendZero (Finset.restrict (∅ : Finset (Fin 3)) (0 : Fin 3 → ℝ)))
            Finset.univ y) =
          ∏ i : ↥(Finset.univ : Finset (Fin 3)), y i := fun y ↦ by
      simp only [liftComponent_apply, counterexampleFun3]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Function.updateFinset]
    simp_rw [hinteg, unitMeasure_apply]
    rw [integral_fintype_prod_eq_pow (fun t : ℝ ↦ t), integral_unitMeasure,
      integral_id_interval_unit]
    simp
    norm_num
  rw [printedAbsorbTerm_apply, absorbTerm_apply, hm]
  norm_num

end OddDegreeCounterexamples

end Papers.arxiv_2502_15215
