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

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Functional ANOVA Identifiability and ANOVA-SHAP

Formalization of the identifiability theorem (`\label{thm:id_unique}`) and the ANOVA-SHAP
decomposition (`\label{eq:ANOVA-SHAP}`) from Park–Kong–Choi–Park–Kim, "Tensor Product Neural
Networks for Functional ANOVA Model" (`arXiv:2502.15215v5`, Section 3.1). All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.15215».measurePreserving_restrict`,
  `Papers.«arxiv-2502.15215».marginalIntegral_eq_self_of_subset`,
  `Papers.«arxiv-2502.15215».marginalIntegral_eq_zero_of_sumToZero_ae`,
  `Papers.«arxiv-2502.15215».marginalIntegral_ae_eq_of_ae_eq`:
  product-measure restriction, Fubini slice-integrability, and marginal-integral vanishing lemmas.
* `Papers.«arxiv-2502.15215».proposition_id_unique`,
  `Papers.«arxiv-2502.15215».proposition_id_unique_component`,
  `Papers.«arxiv-2502.15215».proposition_id_unique_gaModel`:
  uniqueness of functional ANOVA decompositions under the sum-to-zero condition.
* `Papers.«arxiv-2502.15215».shapleyValue`,
  `Papers.«arxiv-2502.15215».sum_shapley_weights`,
  `Papers.«arxiv-2502.15215».proposition_anova_shap`,
  `Papers.«arxiv-2502.15215».shapleyValue_anovaTPNN`:
  SHAP value definition, Shapley weight identity, exact ANOVA-SHAP decomposition, and its
  instantiation on `anovaTPNN`.

## Source correspondence

* Section 3.1 (`\label{thm:id_unique}`): `proposition_id_unique`,
  `proposition_id_unique_component`, `proposition_id_unique_gaModel`.
* Section 3.1 (`\label{eq:ANOVA-SHAP}`): `shapleyValue`, `sum_shapley_weights`,
  `proposition_anova_shap`, `shapleyValue_anovaTPNN`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_15215

open MeasureTheory Set Finset Function

section ProductMeasureHelpers

/-- Restricting coordinates from a finite product of probability measures to a subset `S`
is measure-preserving. -/
lemma measurePreserving_restrict {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι) :
    MeasurePreserving (S.restrict : (ι → ℝ) → (S → ℝ))
      (Measure.pi μ) (Measure.pi fun i : S ↦ μ i.1) := by
  classical
  have hm : Measurable (S.restrict : (ι → ℝ) → (S → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), Finset.restrict_preimage_univ,
    Measure.pi_pi_finset]
  rw [← Finset.prod_attach S (fun x ↦ μ x (if h : x ∈ S then t ⟨x, h⟩ else Set.univ))]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]

/-- Measurable equivalence splitting `ι → ℝ` into `(↥(Vᶜ) → ℝ) × (↥V → ℝ)`. -/
private def splitComplEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] (V : Finset ι) :
    ((↥(Vᶜ) → ℝ) × (↥V → ℝ)) ≃ᵐ (ι → ℝ) where
  toFun p i := if hi : i ∈ V then p.2 ⟨i, hi⟩ else p.1 ⟨i, Finset.mem_compl.mpr hi⟩
  invFun x := (Vᶜ.restrict x, V.restrict x)
  left_inv p := by
    ext i
    · dsimp only; simp [Finset.mem_compl.mp i.2]
    · dsimp only; simp [i.2]
  right_inv x := by
    ext i
    dsimp only
    by_cases hi : i ∈ V <;> simp [hi]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable (fun p : (↥(Vᶜ) → ℝ) × (↥V → ℝ) ↦
      if h : i ∈ V then p.2 ⟨i, h⟩ else p.1 ⟨i, Finset.mem_compl.mpr h⟩)
    by_cases hi : i ∈ V
    · have hfn : (fun p : (↥(Vᶜ) → ℝ) × (↥V → ℝ) ↦
          if h : i ∈ V then p.2 ⟨i, h⟩ else p.1 ⟨i, Finset.mem_compl.mpr h⟩) =
          fun p ↦ p.2 ⟨i, hi⟩ :=
        funext fun p ↦ by split_ifs; rfl
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_snd
    · have hfn : (fun p : (↥(Vᶜ) → ℝ) × (↥V → ℝ) ↦
          if h : i ∈ V then p.2 ⟨i, h⟩ else p.1 ⟨i, Finset.mem_compl.mpr h⟩) =
          fun p ↦ p.1 ⟨i, Finset.mem_compl.mpr hi⟩ :=
        funext fun p ↦ by split_ifs; rfl
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_fst
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma splitComplEquiv_restrict_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (x : ι → ℝ) (y : ↥V → ℝ) :
    splitComplEquiv ι V (Vᶜ.restrict x, y) = Function.updateFinset x V y := by
  ext i
  by_cases hi : i ∈ V <;> simp [splitComplEquiv, Function.updateFinset, hi]

private lemma measurePreserving_splitComplEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (V : Finset ι) :
    MeasurePreserving (splitComplEquiv ι V)
      ((Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1).prod (Measure.pi fun v : ↥V ↦ μ v.1))
      (Measure.pi μ) := by
  refine ⟨(splitComplEquiv ι V).measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (splitComplEquiv ι V).measurable (MeasurableSet.univ_pi hs)]
  have hpre : splitComplEquiv ι V ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun v : ↥(Vᶜ) ↦ s v.1) ×ˢ (Set.univ.pi fun v : ↥V ↦ s v.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hj := h j.1
        have hjV : j.1 ∉ V := Finset.mem_compl.mp j.2
        simpa [splitComplEquiv, hjV] using hj
      · have hj := h j.1
        simpa [splitComplEquiv, j.2] using hj
    · rintro ⟨hu, hv⟩ i
      by_cases hi : i ∈ V
      · simpa [splitComplEquiv, hi] using hv ⟨i, hi⟩
      · simpa [splitComplEquiv, hi] using hu ⟨i, Finset.mem_compl.mpr hi⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    Finset.prod_coe_sort Vᶜ (fun x ↦ μ x (s x)),
    Finset.prod_coe_sort V (fun x ↦ μ x (s x)),
    mul_comm, Finset.prod_mul_prod_compl]

private lemma ae_integrable_updateFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (V : Finset ι)
    {h : (ι → ℝ) → ℝ} (hint : Integrable h (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ,
      Integrable (fun y : ↥V → ℝ ↦ h (Function.updateFinset x V y))
        (Measure.pi fun v : ↥V ↦ μ v.1) := by
  have hmp := measurePreserving_splitComplEquiv μ V
  have hint_prod : Integrable (fun q ↦ h (splitComplEquiv ι V q))
      ((Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1).prod (Measure.pi fun v : ↥V ↦ μ v.1)) :=
    (hmp.integrable_comp_emb (splitComplEquiv ι V).measurableEmbedding).mpr hint
  have hae_u : ∀ᵐ u ∂(Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1),
      Integrable (fun y : ↥V → ℝ ↦ h (splitComplEquiv ι V (u, y)))
        (Measure.pi fun v : ↥V ↦ μ v.1) :=
    hint_prod.prod_right_ae
  have hae_x := (measurePreserving_restrict μ Vᶜ).quasiMeasurePreserving.ae hae_u
  filter_upwards [hae_x] with x hx
  simpa [splitComplEquiv_restrict_apply] using hx

private lemma ae_forall_mem_of_compl_null {ι : Type*} [Fintype ι]
    {X : ι → Set ℝ} (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) :
    ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ∈ X i := by
  rw [Filter.eventually_all]
  intro i
  have hae : ∀ᵐ t ∂(μ i), t ∈ X i := mem_ae_iff.mpr (hsupp i)
  exact Measure.tendsto_eval_ae_ae.eventually hae

private lemma integrable_updateFinset_congr {ι : Type*} [DecidableEq ι]
    (μ : ι → Measure ℝ) {A B : Finset ι} (hAB : A = B) {h : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hint : Integrable (fun y : ↥B → ℝ ↦ h (Function.updateFinset x B y))
      (Measure.pi fun v : ↥B ↦ μ v.1)) :
    Integrable (fun y : ↥A → ℝ ↦ h (Function.updateFinset x A y))
      (Measure.pi fun v : ↥A ↦ μ v.1) := by
  subst hAB
  exact hint

/-- If `T ⊆ Vᶜ` (i.e. `T` and `V` are disjoint), integrating a function depending only on
coordinates in `T` over `V` leaves it unchanged. -/
lemma marginalIntegral_eq_self_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {T V : Finset ι} (hTV : T ⊆ Vᶜ) (g : (T → ℝ) → ℝ) (x : ι → ℝ) :
    marginalIntegral μ V (fun y ↦ g (T.restrict y)) x = g (T.restrict x) := by
  refine marginalIntegral_eq_self_of_dependsOn μ
    (fun _ _ h ↦ congrArg g (Finset.dependsOn_restrict T h)) ?_ x
  rw [Finset.disjoint_coe]
  exact Finset.disjoint_left.mpr fun i hiV hiT ↦ (Finset.mem_compl.mp (hTV hiT)) hiV

/-- If `fT : (T → ℝ) → ℝ` satisfies `SumToZero` and is slice-integrable over `Vᶜ` at `x ∈ X`,
and `¬ T ⊆ V`, then its marginal integral over `Vᶜ` at `x` vanishes. -/
lemma marginalIntegral_component_eq_zero_of_not_subset {p : ℕ}
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (X i)ᶜ = 0) {T V : Finset (Fin p)} {fT : (T → ℝ) → ℝ}
    (hfT : SumToZero X μ T fT) {x : Fin p → ℝ} (hx : ∀ i, x i ∈ X i) (hTV : ¬ T ⊆ V)
    (hint : Integrable (fun y : ↥(Vᶜ) → ℝ ↦ fT (T.restrict (Function.updateFinset x Vᶜ y)))
      (Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1)) :
    marginalIntegral μ Vᶜ (fun y ↦ fT (T.restrict y)) x = 0 := by
  obtain ⟨j, hjT, hjV⟩ := Finset.not_subset.mp hTV
  have hjVc : j ∈ Vᶜ := Finset.mem_compl.mpr hjV
  let W : Finset (Fin p) := Vᶜ.erase j
  have hdisj : Disjoint W ({j} : Finset (Fin p)) :=
    Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j Vᶜ)
  have hunion : W ∪ {j} = Vᶜ := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hjVc]
  have hint_union : Integrable
      (fun y : ↥(W ∪ {j}) → ℝ ↦ fT (T.restrict (Function.updateFinset x (W ∪ {j}) y)))
      (Measure.pi fun v : ↥(W ∪ {j}) ↦ μ v.1) :=
    integrable_updateFinset_congr μ hunion (h := fun z ↦ fT (T.restrict z)) hint
  rw [← hunion, marginalIntegral_union μ hdisj hint_union, marginalIntegral_apply]
  simp_rw [marginalIntegral_singleton]
  have hae_W : ∀ᵐ w ∂(Measure.pi fun v : W ↦ μ v.1), ∀ v : W, w v ∈ X v.1 := by
    rw [Filter.eventually_all]
    intro v
    have hae : ∀ᵐ t ∂(μ v.1), t ∈ X v.1 := mem_ae_iff.mpr (hsupp v.1)
    exact Measure.tendsto_eval_ae_ae.eventually hae
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_W] with w hw
  have hup_eq : ∀ t : ℝ,
      T.restrict (Function.update (Function.updateFinset x W w) j t) =
        Function.update (T.restrict (Function.updateFinset x W w)) ⟨j, hjT⟩ t := fun t ↦ by
    ext ⟨i, hiT⟩
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨i, hiT⟩ : T) ≠ ⟨j, hjT⟩ := fun h ↦ hij (congrArg Subtype.val h)
      simp [Function.update_of_ne hij, Function.update_of_ne hne]
  simp_rw [hup_eq]
  refine integral_update_eq_zero_of_sumToZero hsupp hfT ⟨j, hjT⟩ fun i _ ↦ ?_
  change Function.updateFinset x W w i.1 ∈ X i.1
  by_cases hiW : i.1 ∈ W
  · simp only [Function.updateFinset, hiW, ↓reduceDIte]
    exact hw ⟨i.1, hiW⟩
  · simp only [Function.updateFinset, hiW, ↓reduceDIte]
    exact hx i.1

/-- Under `SumToZero` and integrability of `g : (S → ℝ) → ℝ`, integrating `g (S.restrict ·)` over
`Tᶜ` vanishes `Measure.pi μ`-almost everywhere whenever `¬ S ⊆ T`. -/
lemma marginalIntegral_eq_zero_of_sumToZero_ae {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) {S T : Finset (Fin p)} {g : (S → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi fun i : S ↦ μ i.1)) (hz : SumToZero X μ S g)
    (hST : ¬ S ⊆ T) :
    (fun x ↦ marginalIntegral μ Tᶜ (fun y ↦ g (S.restrict y)) x) =ᵐ[Measure.pi μ] 0 := by
  have hint_full : Integrable (fun y : Fin p → ℝ ↦ g (S.restrict y)) (Measure.pi μ) :=
    (measurePreserving_restrict μ S).integrable_comp_of_integrable hg
  have hae_int := ae_integrable_updateFinset μ Tᶜ hint_full
  have hae_mem := ae_forall_mem_of_compl_null μ hsupp
  filter_upwards [hae_int, hae_mem] with x hx_int hx_mem
  exact marginalIntegral_component_eq_zero_of_not_subset hsupp hz hx_mem hST hx_int

/-- If `F₁ =ᵐ[Measure.pi μ] F₂`, then their marginal integrals over any `V` agree
`Measure.pi μ`-almost everywhere. -/
lemma marginalIntegral_ae_eq_of_ae_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {F₁ F₂ : (ι → ℝ) → ℝ} (hF : F₁ =ᵐ[Measure.pi μ] F₂) (V : Finset ι) :
    (fun x ↦ marginalIntegral μ V F₁ x) =ᵐ[Measure.pi μ]
      (fun x ↦ marginalIntegral μ V F₂ x) := by
  have hmp := measurePreserving_splitComplEquiv μ V
  let νprod : Measure ((↥(Vᶜ) → ℝ) × (↥V → ℝ)) :=
    (Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1).prod (Measure.pi fun v : ↥V ↦ μ v.1)
  have hprod : (fun q ↦ F₁ (splitComplEquiv ι V q)) =ᵐ[νprod]
      (fun q ↦ F₂ (splitComplEquiv ι V q)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hF
  have hae_u : ∀ᵐ u ∂(Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1),
      (fun y : ↥V → ℝ ↦ F₁ (splitComplEquiv ι V (u, y))) =ᵐ[Measure.pi fun v : ↥V ↦ μ v.1]
        (fun y : ↥V → ℝ ↦ F₂ (splitComplEquiv ι V (u, y))) :=
    Measure.ae_ae_of_ae_prod hprod
  have hae_x := (measurePreserving_restrict μ Vᶜ).quasiMeasurePreserving.ae hae_u
  filter_upwards [hae_x] with x hx
  simp only [marginalIntegral_apply]
  refine integral_congr_ae ?_
  simpa [splitComplEquiv_restrict_apply] using hx

end ProductMeasureHelpers

section Identifiability

private lemma marginalIntegral_sum_sub_ae {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) (d : ℕ)
    (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (hi : ∀ S : Finset (Fin p), S.card ≤ d → Integrable (f S) (Measure.pi fun i : S ↦ μ i.1))
    (hz : ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (f S))
    {T : Finset (Fin p)} (hTd : T.card ≤ d) :
    (fun x ↦ marginalIntegral μ Tᶜ
      (fun y ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d),
        f S (S.restrict y)) x) =ᵐ[Measure.pi μ]
      (fun x ↦ f T (T.restrict x) + ∑ S ∈ T.ssubsets, f S (S.restrict x)) := by
  let F : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d)
  have hint : ∀ S ∈ F, ∀ᵐ x ∂Measure.pi μ,
      Integrable (fun y : ↥(Tᶜ) → ℝ ↦ f S (S.restrict (Function.updateFinset x Tᶜ y)))
        (Measure.pi fun v : ↥(Tᶜ) ↦ μ v.1) := fun S hS ↦ by
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
    exact ae_integrable_updateFinset μ Tᶜ
      ((measurePreserving_restrict μ S).integrable_comp_of_integrable (hi S hSd))
  have hae_int : ∀ᵐ x ∂Measure.pi μ, ∀ S ∈ F,
      Integrable (fun y : ↥(Tᶜ) → ℝ ↦ f S (S.restrict (Function.updateFinset x Tᶜ y)))
        (Measure.pi fun v : ↥(Tᶜ) ↦ μ v.1) :=
    (Filter.eventually_all_finset F).mpr hint
  have hae_zero : ∀ᵐ x ∂Measure.pi μ, ∀ S ∈ F, ¬ S ⊆ T →
      marginalIntegral μ Tᶜ (fun y ↦ f S (S.restrict y)) x = 0 := by
    refine (Filter.eventually_all_finset F).mpr fun S hS ↦ ?_
    by_cases hST : S ⊆ T
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hST h
    · have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
      have hz0 := marginalIntegral_eq_zero_of_sumToZero_ae X μ hsupp (hi S hSd) (hz S hSd) hST
      filter_upwards [hz0] with x hx _
      exact hx
  have hsub_eq : F.filter (fun S ↦ S ⊆ T) = insert T T.ssubsets := by
    ext S
    simp only [Finset.mem_filter, F, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨_, hST⟩
      by_cases heq : S = T
      · exact Or.inl heq
      · exact Or.inr ⟨hST, heq⟩
    · rintro (rfl | ⟨hST, _⟩)
      · exact ⟨hTd, Finset.Subset.rfl⟩
      · exact ⟨(Finset.card_le_card hST).trans hTd, hST⟩
  filter_upwards [hae_int, hae_zero] with x hx_int hx_zero
  rw [marginalIntegral_finset_sum F μ Tᶜ hx_int,
    ← Finset.sum_filter_add_sum_filter_not F (fun S ↦ S ⊆ T)]
  have hnot : ∑ S ∈ F.filter (fun S ↦ ¬ S ⊆ T),
      marginalIntegral μ Tᶜ (fun y ↦ f S (S.restrict y)) x = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hS' := Finset.mem_filter.mp hS
    exact hx_zero S hS'.1 hS'.2
  rw [hnot, add_zero, hsub_eq,
    Finset.sum_insert (fun h ↦ (Finset.mem_ssubsets.mp h).ne rfl)]
  congr 1
  · exact marginalIntegral_eq_self_of_subset μ (by rw [compl_compl]) (f T) x
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hST := (Finset.mem_ssubsets.mp hS).subset
    exact marginalIntegral_eq_self_of_subset μ (by rw [compl_compl]; exact hST) (f S) x

/-- Identifiability of functional ANOVA components under the sum-to-zero condition
(`\label{thm:id_unique}`). -/
theorem proposition_id_unique {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) (d : ℕ)
    (f₁ f₂ : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (hi₁ : ∀ S : Finset (Fin p), S.card ≤ d → Integrable (f₁ S) (Measure.pi fun i : S ↦ μ i.1))
    (hi₂ : ∀ S : Finset (Fin p), S.card ≤ d → Integrable (f₂ S) (Measure.pi fun i : S ↦ μ i.1))
    (hz₁ : ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (f₁ S))
    (hz₂ : ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (f₂ S)) :
    (fun x ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d),
        f₁ S (S.restrict x)) =ᵐ[Measure.pi μ]
      (fun x ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d),
        f₂ S (S.restrict x)) ↔
      ∀ S : Finset (Fin p), S.card ≤ d →
        (fun x ↦ f₁ S (S.restrict x)) =ᵐ[Measure.pi μ] (fun x ↦ f₂ S (S.restrict x)) := by
  let F : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d)
  constructor
  · intro hsum
    have hind : ∀ k : ℕ, ∀ T : Finset (Fin p), T.card = k → T.card ≤ d →
        (fun x ↦ f₁ T (T.restrict x)) =ᵐ[Measure.pi μ] (fun x ↦ f₂ T (T.restrict x)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro T hTcard hTd
        have hm := marginalIntegral_ae_eq_of_ae_eq μ hsum Tᶜ
        have hm₁ := marginalIntegral_sum_sub_ae X μ hsupp d f₁ hi₁ hz₁ hTd
        have hm₂ := marginalIntegral_sum_sub_ae X μ hsupp d f₂ hi₂ hz₂ hTd
        have hssub : ∀ S ∈ T.ssubsets,
            (fun x ↦ f₁ S (S.restrict x)) =ᵐ[Measure.pi μ]
              (fun x ↦ f₂ S (S.restrict x)) := fun S hS ↦ by
          have hST : S ⊂ T := Finset.mem_ssubsets.mp hS
          exact ih S.card (hTcard ▸ Finset.card_lt_card hST) S rfl
            ((Finset.card_le_card hST.subset).trans hTd)
        have hae_ssub : ∀ᵐ x ∂Measure.pi μ, ∀ S ∈ T.ssubsets,
            f₁ S (S.restrict x) = f₂ S (S.restrict x) :=
          (Filter.eventually_all_finset T.ssubsets).mpr hssub
        filter_upwards [hm, hm₁, hm₂, hae_ssub] with x hx_m hx_1 hx_2 hx_sub
        have hsum_sub : ∑ S ∈ T.ssubsets, f₁ S (S.restrict x) =
            ∑ S ∈ T.ssubsets, f₂ S (S.restrict x) :=
          Finset.sum_congr rfl fun S hS ↦ hx_sub S hS
        linarith
    intro S hS
    exact hind S.card S rfl hS
  · intro hcomp
    have hae : ∀ᵐ x ∂Measure.pi μ, ∀ S ∈ F, f₁ S (S.restrict x) = f₂ S (S.restrict x) :=
      (Filter.eventually_all_finset F).mpr fun S hS ↦ hcomp S (Finset.mem_filter.mp hS).2
    filter_upwards [hae] with x hx
    exact Finset.sum_congr rfl fun S hS ↦ hx S hS

/-- Component-space version of identifiability (`\label{thm:id_unique}`): equality of sums a.e.
under `Measure.pi μ` is equivalent to `f₁ S =ᵐ f₂ S` on `Measure.pi (fun i : S ↦ μ i.1)` for
every `S` with `S.card ≤ d`. -/
theorem proposition_id_unique_component {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) (d : ℕ)
    (f₁ f₂ : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (hi₁ : ∀ S : Finset (Fin p), S.card ≤ d → Integrable (f₁ S) (Measure.pi fun i : S ↦ μ i.1))
    (hi₂ : ∀ S : Finset (Fin p), S.card ≤ d → Integrable (f₂ S) (Measure.pi fun i : S ↦ μ i.1))
    (hz₁ : ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (f₁ S))
    (hz₂ : ∀ S : Finset (Fin p), S.card ≤ d → SumToZero X μ S (f₂ S)) :
    (fun x ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d),
        f₁ S (S.restrict x)) =ᵐ[Measure.pi μ]
      (fun x ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d),
        f₂ S (S.restrict x)) ↔
      ∀ S : Finset (Fin p), S.card ≤ d →
        f₁ S =ᵐ[Measure.pi fun i : S ↦ μ i.1] f₂ S := by
  rw [proposition_id_unique X μ hsupp d f₁ f₂ hi₁ hi₂ hz₁ hz₂]
  constructor
  · intro h S hS
    have hmp := measurePreserving_restrict μ S
    let ν : Measure (S → ℝ) := Measure.pi fun i : S ↦ μ i.1
    let g₁ := (hi₁ S hS).aestronglyMeasurable.mk (f₁ S)
    let g₂ := (hi₂ S hS).aestronglyMeasurable.mk (f₂ S)
    have h1 : f₁ S =ᵐ[ν] g₁ := (hi₁ S hS).aestronglyMeasurable.ae_eq_mk
    have h2 : f₂ S =ᵐ[ν] g₂ := (hi₂ S hS).aestronglyMeasurable.ae_eq_mk
    have h1' := hmp.quasiMeasurePreserving.ae_eq_comp h1
    have h2' := hmp.quasiMeasurePreserving.ae_eq_comp h2
    have hmk_pi : (fun x ↦ g₁ (S.restrict x)) =ᵐ[Measure.pi μ] (fun x ↦ g₂ (S.restrict x)) :=
      h1'.symm.trans ((h S hS).trans h2')
    have hsub_meas : Measurable (fun y : S → ℝ ↦ g₁ y - g₂ y) :=
      (hi₁ S hS).aestronglyMeasurable.stronglyMeasurable_mk.measurable.sub
        (hi₂ S hS).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hm_set : MeasurableSet {y : S → ℝ | g₁ y ≠ g₂ y} := by
      have hset : {y : S → ℝ | g₁ y ≠ g₂ y} = (fun y ↦ g₁ y - g₂ y) ⁻¹' ({0}ᶜ : Set ℝ) := by
        ext y
        simp [sub_eq_zero]
      rw [hset]
      exact hsub_meas (measurableSet_singleton 0).compl
    have hnull_pi : Measure.pi μ (S.restrict ⁻¹' {y : S → ℝ | g₁ y ≠ g₂ y}) = 0 :=
      ae_iff.mp hmk_pi
    have hnull_ν : ν {y : S → ℝ | g₁ y ≠ g₂ y} = 0 := by
      rw [← hmp.measure_preimage hm_set.nullMeasurableSet]
      exact hnull_pi
    have hmk_ν : g₁ =ᵐ[ν] g₂ := ae_iff.mpr hnull_ν
    exact h1.trans (hmk_ν.trans h2.symm)
  · intro h S hS
    exact (measurePreserving_restrict μ S).quasiMeasurePreserving.ae_eq_comp (h S hS)

/-- Identifiability for `gaModel` (`\label{thm:id_unique}`), splitting the intercept `β₀` from the
nonempty interaction components `1 ≤ S.card ∧ S.card ≤ d`. -/
theorem proposition_id_unique_gaModel {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (X j)ᶜ = 0) (d : ℕ) (β₁ β₂ : ℝ)
    (f₁ f₂ : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (h0₁ : f₁ ∅ = 0) (h0₂ : f₂ ∅ = 0)
    (hi₁ : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d →
      Integrable (f₁ S) (Measure.pi fun i : S ↦ μ i.1))
    (hi₂ : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d →
      Integrable (f₂ S) (Measure.pi fun i : S ↦ μ i.1))
    (hz₁ : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d → SumToZero X μ S (f₁ S))
    (hz₂ : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d → SumToZero X μ S (f₂ S)) :
    gaModel d β₁ f₁ =ᵐ[Measure.pi μ] gaModel d β₂ f₂ ↔
      β₁ = β₂ ∧ ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d →
        (fun x ↦ f₁ S (S.restrict x)) =ᵐ[Measure.pi μ] (fun x ↦ f₂ S (S.restrict x)) := by
  let g : ℝ → (∀ S : Finset (Fin p), (S → ℝ) → ℝ) → ∀ S : Finset (Fin p), (S → ℝ) → ℝ :=
    fun β f S ↦ if S = ∅ then fun _ ↦ β else f S
  let F : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d)
  have hmem0 : (∅ : Finset (Fin p)) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le d⟩
  have hga : ∀ (β : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ), f ∅ = 0 →
      gaModel d β f = fun x ↦ ∑ S ∈ F, g β f S (S.restrict x) := by
    intro β f h0
    ext x
    rw [gaModel_apply]
    have hsplit₁ := Finset.add_sum_erase F (fun S ↦ f S (S.restrict x)) hmem0
    have hsplit₂ := Finset.add_sum_erase F (fun S ↦ g β f S (S.restrict x)) hmem0
    rw [← hsplit₁, ← hsplit₂]
    simp only [h0, Pi.zero_apply, zero_add, g, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    simp [hne]
  have hgi : ∀ (β : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ),
      (∀ S, 1 ≤ S.card → S.card ≤ d → Integrable (f S) (Measure.pi fun i : S ↦ μ i.1)) →
      ∀ S, S.card ≤ d → Integrable (g β f S) (Measure.pi fun i : S ↦ μ i.1) := by
    intro β f hi S hS
    by_cases hE : S = ∅
    · subst hE; simp [g]
    · simp only [g, hE, ↓reduceIte]
      exact hi S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)) hS
  have hgz : ∀ (β : ℝ) (f : ∀ S : Finset (Fin p), (S → ℝ) → ℝ),
      (∀ S, 1 ≤ S.card → S.card ≤ d → SumToZero X μ S (f S)) →
      ∀ S, S.card ≤ d → SumToZero X μ S (g β f S) := by
    intro β f hz S hS
    by_cases hE : S = ∅
    · subst hE; exact sumToZero_empty X μ _
    · simp only [g, hE, ↓reduceIte]
      exact hz S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)) hS
  rw [hga β₁ f₁ h0₁, hga β₂ f₂ h0₂, proposition_id_unique X μ hsupp d (g β₁ f₁) (g β₂ f₂)
    (hgi β₁ f₁ hi₁) (hgi β₂ f₂ hi₂) (hgz β₁ f₁ hz₁) (hgz β₂ f₂ hz₂)]
  constructor
  · intro h
    refine ⟨?_, fun S h1 hSd ↦ ?_⟩
    · have h0 := h (∅ : Finset (Fin p)) (Nat.zero_le d)
      simp only [g, ↓reduceIte] at h0
      obtain ⟨_, hβ⟩ := h0.exists
      exact hβ
    · have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h1)
      simpa [g, hne] using h S hSd
  · rintro ⟨hβ, hcomp⟩ S hSd
    by_cases hE : S = ∅
    · subst hE; simp [g, hβ]
    · simp only [g, hE, ↓reduceIte]
      exact hcomp S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)) hSd

end Identifiability

section AnovaShap

/-- The SHAP value of coordinate `j` for a prediction function `f : (Fin p → ℝ) → ℝ` at input
`x` under product feature measure `Measure.pi μ`:
$$\phi_j(f, \mathbf{x}) = \sum_{S \subseteq [p] \setminus \{j\}}
\frac{|S|!(p-|S|-1)!}{p!} (v_f(\mathbf{x}_{S \cup \{j\}}) - v_f(\mathbf{x}_S)).$$ -/
def shapleyValue {p : ℕ} (μ : Fin p → Measure ℝ) (f : (Fin p → ℝ) → ℝ)
    (j : Fin p) (x : Fin p → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S),
    ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) *
      (marginalIntegral μ (insert j S)ᶜ f x - marginalIntegral μ Sᶜ f x)

/-- Definitional unfolding of `shapleyValue`. -/
lemma shapleyValue_def {p : ℕ} (μ : Fin p → Measure ℝ) (f : (Fin p → ℝ) → ℝ)
    (j : Fin p) :
    shapleyValue μ f j = fun x ↦
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S),
        ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) *
          (marginalIntegral μ (insert j S)ᶜ f x - marginalIntegral μ Sᶜ f x) :=
  rfl

/-- Pointwise evaluation of `shapleyValue`. -/
@[simp]
lemma shapleyValue_apply {p : ℕ} (μ : Fin p → Measure ℝ) (f : (Fin p → ℝ) → ℝ)
    (j : Fin p) (x : Fin p → ℝ) :
    shapleyValue μ f j x =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S),
        ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) *
          (marginalIntegral μ (insert j S)ᶜ f x - marginalIntegral μ Sᶜ f x) :=
  rfl

/-- Combinatorial Shapley weight identity: for any subset `T` containing `j`, the sum of Shapley
weights over all `S ⊆ [p] \ {j}` containing `T \ {j}` equals `|T|⁻¹`. -/
lemma sum_shapley_weights {p : ℕ} {T : Finset (Fin p)} {j : Fin p} (hj : j ∈ T) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S ∧ T.erase j ⊆ S),
      ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) =
      (T.card : ℝ)⁻¹ := by
  let k : ℕ := (T.erase j).card
  let m : ℕ := Tᶜ.card
  have hTk : T.card = k + 1 := by
    rw [← Finset.card_erase_add_one hj]
  have hTle : T.card ≤ p := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ T
  have hm_eq : m + k + 1 = p := by
    have hcomp : Tᶜ.card + T.card = p := by
      simp
    omega
  have hnat : T.card *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S ∧ T.erase j ⊆ S),
        S.card.factorial * (p - S.card - 1).factorial = p.factorial := by
    have hbij :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S ∧ T.erase j ⊆ S),
          S.card.factorial * (p - S.card - 1).factorial =
        ∑ U ∈ Tᶜ.powerset,
          (k + U.card).factorial * (p - (k + U.card) - 1).factorial := by
      refine Finset.sum_bij (fun S _ ↦ S \ T.erase j) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_powerset]
        intro i hi
        rw [Finset.mem_sdiff] at hi
        rw [Finset.mem_compl]
        intro hiT
        by_cases hij : i = j
        · exact hS.2.1 (hij ▸ hi.1)
        · exact hi.2 (Finset.mem_erase.mpr ⟨hij, hiT⟩)
      · intro S₁ hS₁ S₂ hS₂ heq
        have hs1 := (Finset.mem_filter.mp hS₁).2.2
        have hs2 := (Finset.mem_filter.mp hS₂).2.2
        rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
      · intro U hU
        rw [Finset.mem_powerset] at hU
        refine ⟨T.erase j ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · simp only [Finset.mem_union, Finset.notMem_erase, false_or]
          intro hjU
          exact Finset.mem_compl.mp (hU hjU) hj
        · exact Finset.subset_union_left
        · rw [Finset.union_sdiff_cancel_left]
          refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
          exact Finset.mem_compl.mp (hU hi2) (Finset.erase_subset j T hi1)
      · intro S hS
        have hs := (Finset.mem_filter.mp hS).2.2
        have hdisj : Disjoint (T.erase j) (S \ T.erase j) := disjoint_sdiff_self_right
        have hcard : S.card = k + (S \ T.erase j).card := by
          rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hs]
        rw [hcard]
    rw [hbij, Finset.sum_powerset_apply_card
      (fun r ↦ (k + r).factorial * (p - (k + r) - 1).factorial)]
    simp only [smul_eq_mul]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        m.choose i * ((k + i).factorial * (p - (k + i) - 1).factorial) =
          k.factorial * m.factorial * (i + k).choose k := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : p - (k + i) - 1 = m - i := by omega
      rw [hsub]
      have h1 : m.choose i * i.factorial * (m - i).factorial = m.factorial := by
        simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial him
      have h2 : (i + k).choose k * k.factorial * i.factorial = (i + k).factorial := by
        have hle : k ≤ i + k := Nat.le_add_left k i
        simpa [Nat.add_sub_cancel, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hle
      have hmul : i.factorial * (m.choose i * ((k + i).factorial * (m - i).factorial)) =
          i.factorial * (k.factorial * m.factorial * (i + k).choose k) := by
        calc i.factorial * (m.choose i * ((k + i).factorial * (m - i).factorial))
            = (m.choose i * i.factorial * (m - i).factorial) * (i + k).factorial := by
              rw [add_comm k i]; ring
          _ = m.factorial * ((i + k).choose k * k.factorial * i.factorial) := by
              rw [h1, h2]
          _ = i.factorial * (k.factorial * m.factorial * (i + k).choose k) := by ring
      exact Nat.mul_left_cancel (Nat.factorial_pos i) hmul
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_add_choose m k, hm_eq]
    have hk1_le : k + 1 ≤ p := by omega
    have hmp : p - (k + 1) = m := by omega
    calc T.card * (k.factorial * m.factorial * p.choose (k + 1))
        = p.choose (k + 1) * ((k + 1) * k.factorial) * m.factorial := by rw [hTk]; ring
      _ = p.choose (k + 1) * (k + 1).factorial * (p - (k + 1)).factorial := by
          rw [Nat.factorial_succ, hmp]
      _ = p.factorial := Nat.choose_mul_factorial_mul_factorial hk1_le
  have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hreal : (T.card : ℝ) *
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S ∧ T.erase j ⊆ S),
        ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial)) = 1 := by
    rw [← Finset.sum_div, mul_div_assoc', div_eq_one_iff_eq hp0]
    exact_mod_cast hnat
  exact eq_inv_of_mul_eq_one_right hreal

/-- Exact ANOVA-SHAP decomposition (`\label{eq:ANOVA-SHAP}`): for a `gaModel` whose components
satisfy `SumToZero` and `AllMarginalIntegrable`, the SHAP value of coordinate `j` at `x ∈ X`
equals $\sum_{S \subseteq [p], |S| \le d, j \in S} f_S(\mathbf{x}_S) / |S|$. -/
theorem proposition_anova_shap {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (X i)ᶜ = 0) (d : ℕ) (β₀ : ℝ)
    (fS : ∀ S : Finset (Fin p), (S → ℝ) → ℝ)
    (hi : ∀ T : Finset (Fin p), T.card ≤ d →
      AllMarginalIntegrable μ (fun y ↦ fS T (T.restrict y)))
    (hz : ∀ T : Finset (Fin p), T.card ≤ d → SumToZero X μ T (fS T))
    (j : Fin p) {x : Fin p → ℝ} (hx : ∀ i, x i ∈ X i) :
    shapleyValue μ (gaModel d β₀ fS) j x =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun T ↦ T.card ≤ d ∧ j ∈ T),
        fS T (T.restrict x) / (T.card : ℝ) := by
  let F : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun T : Finset (Fin p) ↦ T.card ≤ d)
  have hmarg : ∀ V : Finset (Fin p),
      marginalIntegral μ Vᶜ (gaModel d β₀ fS) x =
        β₀ + ∑ T ∈ F.filter (fun T ↦ T ⊆ V), fS T (T.restrict x) := by
    intro V
    have hcomp_int : ∀ T ∈ F,
        Integrable (fun y : ↥(Vᶜ) → ℝ ↦ fS T (T.restrict (Function.updateFinset x Vᶜ y)))
          (Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1) := fun T hT ↦
      hi T (Finset.mem_filter.mp hT).2 Vᶜ x
    have hsum_int : Integrable (fun y : ↥(Vᶜ) → ℝ ↦
        ∑ T ∈ F, fS T (T.restrict (Function.updateFinset x Vᶜ y)))
        (Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1) :=
      integrable_finsetSum F hcomp_int
    have hconst_int : Integrable (fun _ : ↥(Vᶜ) → ℝ ↦ β₀)
        (Measure.pi fun v : ↥(Vᶜ) ↦ μ v.1) :=
      integrable_const β₀
    have hga_eq : gaModel d β₀ fS = fun y ↦ β₀ + ∑ T ∈ F, fS T (T.restrict y) := by
      ext y; exact gaModel_apply d β₀ fS y
    rw [hga_eq, marginalIntegral_add μ Vᶜ hconst_int hsum_int,
      marginalIntegral_const μ Vᶜ β₀ x, marginalIntegral_finset_sum F μ Vᶜ hcomp_int]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not F (fun T ↦ T ⊆ V)]
    have hzero : ∑ T ∈ F.filter (fun T ↦ ¬ T ⊆ V),
        marginalIntegral μ Vᶜ (fun y ↦ fS T (T.restrict y)) x = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hT' := Finset.mem_filter.mp hT
      have hTd : T.card ≤ d := (Finset.mem_filter.mp hT'.1).2
      exact marginalIntegral_component_eq_zero_of_not_subset hsupp (hz T hTd) hx hT'.2
        (hcomp_int T hT'.1)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTV := (Finset.mem_filter.mp hT).2
    exact marginalIntegral_eq_self_of_subset μ (by rw [compl_compl]; exact hTV) (fS T) x
  have hdiff : ∀ S : Finset (Fin p), j ∉ S →
      marginalIntegral μ (insert j S)ᶜ (gaModel d β₀ fS) x -
        marginalIntegral μ Sᶜ (gaModel d β₀ fS) x =
      ∑ T ∈ F.filter (fun T ↦ j ∈ T ∧ T.erase j ⊆ S), fS T (T.restrict x) := by
    intro S hjS
    rw [hmarg (insert j S), hmarg S, add_sub_add_left_eq_sub]
    have hsub : F.filter (fun T ↦ T ⊆ S) ⊆ F.filter (fun T ↦ T ⊆ insert j S) := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hT'.1, hT'.2.trans (Finset.subset_insert j S)⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1
    ext T
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hTF, hTins⟩, hnot⟩
      have hnotS : ¬ T ⊆ S := fun hTS ↦ hnot ⟨hTF, hTS⟩
      have hjT : j ∈ T := by
        by_contra hjT
        exact hnotS fun i hi ↦ (Finset.mem_insert.mp (hTins hi)).resolve_left
          fun hij ↦ hjT (hij ▸ hi)
      have herase : T.erase j ⊆ S := fun i hi ↦ by
        obtain ⟨hij, hiT⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (hTins hiT)).resolve_left hij
      exact ⟨hTF, hjT, herase⟩
    · rintro ⟨hTF, hjT, herase⟩
      refine ⟨⟨hTF, fun i hi ↦ ?_⟩, fun h ↦ hjS (h.2 hjT)⟩
      by_cases hij : i = j
      · exact hij ▸ Finset.mem_insert_self j S
      · exact Finset.mem_insert_of_mem (herase (Finset.mem_erase.mpr ⟨hij, hi⟩))
  rw [shapleyValue_apply]
  have hsum_eq :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S),
        ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) *
          (marginalIntegral μ (insert j S)ᶜ (gaModel d β₀ fS) x -
            marginalIntegral μ Sᶜ (gaModel d β₀ fS) x) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ j ∉ S),
        ∑ T ∈ F.filter (fun T ↦ j ∈ T ∧ T.erase j ⊆ S),
          ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) *
            fS T (T.restrict x) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hdiff S (Finset.mem_filter.mp hS).2, Finset.mul_sum]
  have hswap :
      ∑ q ∈ (Finset.univ.filter (fun S : Finset (Fin p) ↦ j ∉ S)).sigma
          (fun S ↦ F.filter (fun T ↦ j ∈ T ∧ T.erase j ⊆ S)),
        ((q.1.card.factorial * (p - q.1.card - 1).factorial : ℝ) / p.factorial) *
          fS q.2 (q.2.restrict x) =
      ∑ q ∈ (F.filter (fun T ↦ j ∈ T)).sigma
          (fun T ↦ Finset.univ.filter (fun S : Finset (Fin p) ↦ j ∉ S ∧ T.erase j ⊆ S)),
        ((q.2.card.factorial * (p - q.2.card - 1).factorial : ℝ) / p.factorial) *
          fS q.1 (q.1.restrict x) := by
    refine Finset.sum_bij (fun q _ ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨S, T⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨⟨hq.2.1, hq.2.2.1⟩, hq.1, hq.2.2.2⟩
    · intro ⟨S₁, T₁⟩ _ ⟨S₂, T₂⟩ _ heq
      cases heq
      rfl
    · intro ⟨T, S⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨⟨S, T⟩, ⟨hq.2.1, hq.1.1, hq.1.2, hq.2.2⟩, rfl⟩
    · intro ⟨S, T⟩ _
      rfl
  have hRHS_sigma :
      ∑ T ∈ F.filter (fun T ↦ j ∈ T),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) ↦ j ∉ S ∧ T.erase j ⊆ S),
          ((S.card.factorial * (p - S.card - 1).factorial : ℝ) / p.factorial) *
            fS T (T.restrict x) =
      ∑ q ∈ (F.filter (fun T ↦ j ∈ T)).sigma
          (fun T ↦ Finset.univ.filter (fun S : Finset (Fin p) ↦ j ∉ S ∧ T.erase j ⊆ S)),
        ((q.2.card.factorial * (p - q.2.card - 1).factorial : ℝ) / p.factorial) *
          fS q.1 (q.1.restrict x) :=
    Finset.sum_sigma' _ _ _
  rw [hsum_eq, Finset.sum_sigma', hswap, ← hRHS_sigma]
  have hF_eq : F.filter (fun T ↦ j ∈ T) =
      (Finset.univ : Finset (Finset (Fin p))).filter (fun T ↦ T.card ≤ d ∧ j ∈ T) := by
    ext T
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hF_eq]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hjT : j ∈ T := (Finset.mem_filter.mp hT).2.2
  rw [← Finset.sum_mul, sum_shapley_weights hjT, inv_mul_eq_div]

/-- Exact ANOVA-SHAP decomposition specialized to `anovaTPNN` (`\label{eq:ANOVA-SHAP}`):
for any `anovaTPNN` model whose marginal probability measures `μ` are supported on `X`, the
SHAP value at any `x ∈ X` equals the weighted sum of `tpnnComponent` terms. -/
theorem shapleyValue_anovaTPNN {p : ℕ}
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (X i)ᶜ = 0) (d : ℕ) (β₀ : ℝ)
    (K : Finset (Fin p) → ℕ) (β : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
    (b γ : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ)
    (j : Fin p) {x : Fin p → ℝ} (hx : ∀ i, x i ∈ X i) :
    shapleyValue μ (anovaTPNN μ d β₀ K β b γ) j x =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin p))).filter
          (fun T ↦ 1 ≤ T.card ∧ T.card ≤ d ∧ j ∈ T),
        tpnnComponent μ T (K T) (β T) (b T) (γ T) (T.restrict x) / (T.card : ℝ) := by
  let fS : ∀ S : Finset (Fin p), (S → ℝ) → ℝ := fun S y ↦
    if S = ∅ then 0 else tpnnComponent μ S (K S) (β S) (b S) (γ S) y
  have hga : anovaTPNN μ d β₀ K β b γ = gaModel d β₀ fS := by
    ext y
    rw [anovaTPNN_apply, gaModel_apply]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ d) (fun S ↦ S ≠ ∅)]
    have hzero : ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ d).filter
        (fun S ↦ ¬ S ≠ ∅), fS S (S.restrict y) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hE : S = ∅ := not_not.mp (Finset.mem_filter.mp hS).2
      simp [fS, hE]
    rw [hzero, add_zero]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ d).filter
        (fun S ↦ S ≠ ∅) =
        Finset.univ.filter (fun S : Finset (Fin p) ↦ 1 ≤ S.card ∧ S.card ≤ d) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hSd, hne⟩
        exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), hSd⟩
      · rintro ⟨h1, hSd⟩
        exact ⟨hSd, Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h1)⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (Finset.mem_filter.mp hS).2.1)
    simp [fS, hne]
  have hi : ∀ T : Finset (Fin p), T.card ≤ d →
      AllMarginalIntegrable μ (fun y ↦ fS T (T.restrict y)) := fun T _ ↦ by
    by_cases hE : T = ∅
    · simp only [fS, hE, ↓reduceIte]
      exact allMarginalIntegrable_of_measurable_bounded μ measurable_const (M := 0)
        fun _ ↦ by simp
    · simp only [fS, hE, ↓reduceIte]
      have hcont : Continuous (fun y : Fin p → ℝ ↦
          tpnnComponent μ T (K T) (β T) (b T) (γ T) (T.restrict y)) :=
        (continuous_tpnnComponent μ T (K T) (β T) (b T) (γ T)).comp
          (continuous_pi fun i ↦ continuous_apply i.1)
      let M : ℝ := ∑ k : Fin (K T), |β T k| *
        ∏ i : T, max 1 (-tpnnC (μ i.1) (b T k i) (γ T k i))
      refine allMarginalIntegrable_of_measurable_bounded μ hcont.measurable (M := M) fun y ↦ ?_
      rw [tpnnComponent_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_tpnnBasis_le μ T (b T k) (γ T k) _) (abs_nonneg _)
  have hz : ∀ T : Finset (Fin p), T.card ≤ d → SumToZero X μ T (fS T) := fun T _ ↦ by
    by_cases hE : T = ∅
    · simp only [fS, hE, ↓reduceIte]
      exact sumToZero_zero X μ T
    · simp only [fS, hE, ↓reduceIte]
      exact sumToZero_tpnnComponent X μ hsupp T (K T) (β T) (b T) (γ T)
  rw [hga, proposition_anova_shap X μ hsupp d β₀ fS hi hz j hx]
  have hfilt : (Finset.univ : Finset (Finset (Fin p))).filter (fun T ↦ T.card ≤ d ∧ j ∈ T) =
      Finset.univ.filter (fun T : Finset (Fin p) ↦ 1 ≤ T.card ∧ T.card ≤ d ∧ j ∈ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hTd, hjT⟩ ↦ ⟨Finset.card_pos.mpr ⟨j, hjT⟩, hTd, hjT⟩, fun ⟨_, hTd, hjT⟩ ↦
      ⟨hTd, hjT⟩⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
    (Finset.card_pos.mp (Finset.mem_filter.mp hT).2.1)
  simp [fS, hne]

/-- Non-vacuity witness showing that `shapleyValue_anovaTPNN` holds on a non-atomic continuous
product probability space over `[0, 1]^2` with nontrivial TPNN interaction weights. -/
lemma nonvacuous_shapleyValue_anovaTPNN :
    ∃ (μ : Fin 2 → Measure ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i (r : ℝ), μ i {r} = 0) ∧
      (∀ i, μ i (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      let K : Finset (Fin 2) → ℕ := fun _ ↦ 1
      let β : ∀ S : Finset (Fin 2), Fin (K S) → ℝ := fun _ _ ↦ 1
      let b : ∀ S : Finset (Fin 2), Fin (K S) → S → ℝ := fun _ _ _ ↦ 1 / 2
      let γ : ∀ S : Finset (Fin 2), Fin (K S) → S → ℝ := fun _ _ _ ↦ 1
      ∀ (j : Fin 2) (x : Fin 2 → ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        shapleyValue μ (anovaTPNN μ 2 0 K β b γ) j x =
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin 2))).filter
              (fun T ↦ 1 ≤ T.card ∧ T.card ≤ 2 ∧ j ∈ T),
            tpnnComponent μ T (K T) (β T) (b T) (γ T) (T.restrict x) / (T.card : ℝ) := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun _ ↦
    ⟨by simp [μ, Real.volume_Icc]⟩
  have hnoatom : ∀ (i : Fin 2) (r : ℝ), μ i {r} = 0 := fun _ r ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton r)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton r)
  have hsupp : ∀ i : Fin 2, μ i (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun _ ↦ by
    simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
  exact ⟨μ, hprob, hnoatom, hsupp, fun j x hx ↦
    @shapleyValue_anovaTPNN 2 (fun _ ↦ Set.Icc (0 : ℝ) 1) μ hprob hsupp 2 0 _ _ _ _ j x hx⟩

end AnovaShap

end Papers.arxiv_2502_15215
