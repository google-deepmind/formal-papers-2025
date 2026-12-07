module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04208.FiltrationSupermartingale

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixture Prior Extensions for One-Sided Test Supermartingales

This module formalizes the mixture prior extension in Section 3 (`\label{sec:discussion}`) of
Grünwald and Koolen (`arXiv:2502.04208v2`) under standard Lean axioms:

1. **Integrated statistic and process likelihood ratios**: `mixtureStatLR` and `mixtureLR`,
   representing `∫ δ', statLR f S δ₀ δ' t ∂W` and `∫ δ', L δ' n ω ∂W` under a prior measure `W`.
2. **Mixture MLR monotonicity**: `monotoneOn_mixtureStatLR` (for `W`-integrable likelihood ratios)
   and `monotoneOn_lintegral_statLR` (unconditional in `ℝ≥0∞`) for priors `W` concentrated on
   `{δ' ∈ Δ | δ₀ ≤ δ'}`.
3. **Simple-null mixture test martingales and one-sided composite-null test supermartingales**:
   `isTestMartingale_mixture_of_filtrationLikelihoodRatio` for arbitrary probability priors `W`
   supported on `Δ`, and `isTestSupermartingale_mixture_of_sufficient_mlr` (together with
   `isEProcess_mixture_of_sufficient_mlr`) for arbitrary probability priors `W` supported on
   `{δ' ∈ Δ | δ₀ ≤ δ'}`.

## Main declarations

- `Papers.«arxiv-2502.04208».mixtureStatLR`,
  `Papers.«arxiv-2502.04208».mixtureLR`.
- `Papers.«arxiv-2502.04208».monotoneOn_mixtureStatLR`,
  `Papers.«arxiv-2502.04208».monotoneOn_lintegral_statLR`.
- `Papers.«arxiv-2502.04208».isTestMartingale_mixture_of_filtrationLikelihoodRatio`,
  `Papers.«arxiv-2502.04208».isTestSupermartingale_mixture_of_sufficient_mlr`,
  `Papers.«arxiv-2502.04208».isEProcess_mixture_of_sufficient_mlr`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`):

- `\label{eq:testmart}` and Section 3 (`\label{sec:discussion}`, mixture priors `W`):
  `mixtureStatLR`, `mixtureLR`, `monotoneOn_mixtureStatLR`,
  `isTestMartingale_mixture_of_filtrationLikelihoodRatio`,
  `isTestSupermartingale_mixture_of_sufficient_mlr`,
  `isEProcess_mixture_of_sufficient_mlr`.

## Formalization notes

None in the results formalized in this module.
-/

public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section MixturePriors

/-- Mixture statistic likelihood ratio `∫ δ', statLR f S δ₀ δ' t ∂W` under a prior measure `W` on
the parameter space. -/
@[expose] noncomputable def mixtureStatLR (W : Measure ℝ) (f : ℝ → ℝ → ℝ) (S : Set ℝ)
    (δ₀ t : ℝ) : ℝ :=
  ∫ δ', statLR f S δ₀ δ' t ∂W

lemma mixtureStatLR_def (W : Measure ℝ) (f : ℝ → ℝ → ℝ) (S : Set ℝ) (δ₀ t : ℝ) :
    mixtureStatLR W f S δ₀ t = ∫ δ', statLR f S δ₀ δ' t ∂W :=
  rfl

/-- Integrated likelihood-ratio process `M_W n ω = ∫ δ', L δ' n ω ∂W` against a prior measure `W`.
-/
@[expose] noncomputable def mixtureLR {Ω : Type*} (W : Measure ℝ) (L : ℝ → ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∫ δ', L δ' n ω ∂W

lemma mixtureLR_def {Ω : Type*} (W : Measure ℝ) (L : ℝ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mixtureLR W L n ω = ∫ δ', L δ' n ω ∂W :=
  rfl

/-- **Mixture likelihood-ratio monotonicity on `S`**: if `f` satisfies `HasMLRProperty Δ S ν f`
with `δ₀ ∈ Δ`, `W` is concentrated on `{δ' ∈ Δ | δ₀ ≤ δ'}`, and `δ' ↦ statLR f S δ₀ δ' t` is
`W`-integrable for every `t ∈ S`, then `mixtureStatLR W f S δ₀` is nondecreasing on `S`. -/
theorem monotoneOn_mixtureStatLR {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Δ) {W : Measure ℝ}
    (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0)
    (hint : ∀ t ∈ S, Integrable (fun δ' ↦ statLR f S δ₀ δ' t) W) :
    MonotoneOn (mixtureStatLR W f S δ₀) S := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  refine integral_mono_ae (hint t₁ ht₁) (hint t₂ ht₂) ?_
  filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
  exact monotoneOn_statLR h hδ₀ hδ'.1 hδ'.2 ht₁ ht₂ ht₁₂

/-- **Unconditional `ℝ≥0∞` mixture likelihood-ratio monotonicity on `S`**: for any measure `W`
concentrated on `{δ' ∈ Δ | δ₀ ≤ δ'}`, `t ↦ ∫⁻ δ', ENNReal.ofReal (statLR f S δ₀ δ' t) ∂W` is
nondecreasing on `S` without any integrability hypothesis on `W`. -/
theorem monotoneOn_lintegral_statLR {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Δ) {W : Measure ℝ}
    (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0) :
    MonotoneOn (fun t ↦ ∫⁻ δ', ENNReal.ofReal (statLR f S δ₀ δ' t) ∂W) S := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
  exact ENNReal.ofReal_le_ofReal (monotoneOn_statLR h hδ₀ hδ'.1 hδ'.2 ht₁ ht₂ ht₁₂)

/-- **Simple-null mixture test martingale theorem**: for any probability measure `W` concentrated
on a measurable parameter domain `Δ` (`W Δᶜ = 0`) and any jointly measurable filtration
likelihood-ratio family `L` relative to `δ₀ ∈ Δ`, the mixture likelihood-ratio process
`mixtureLR W L` is a test martingale on `(Ω, ℱ, P δ₀)` (with no moment or boundedness assumptions
on `W`). -/
theorem isTestMartingale_mixture_of_filtrationLikelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) (hΔ : MeasurableSet Δ)
    (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    (W : Measure ℝ) [IsProbabilityMeasure W] (hW_supp : W Δᶜ = 0) :
    IsTestMartingale (mixtureLR W L) ℱ (P δ₀) := by
  let _ := hLR.2.1 δ₀ hLR.1
  let lΔ : ∀ n, ℝ × β n → ℝ := fun n ↦ (Δ ×ˢ univ).indicator fun p ↦ l p.1 n p.2
  have hlΔ_meas : ∀ n, Measurable (lΔ n) := fun n ↦
    (hl_joint n).indicator (hΔ.prod MeasurableSet.univ)
  have hlΔ_nn : ∀ n p, 0 ≤ lΔ n p := fun n p ↦ by
    dsimp only [lΔ]
    by_cases hp : p ∈ Δ ×ˢ (univ : Set (β n))
    · rw [indicator_of_mem hp]
      exact hLR.2.2.2.2.2.1 p.1 (mem_prod.1 hp).1 n p.2
    · rw [indicator_of_notMem hp]
  let gΔ : ∀ n, ℝ × Ω → ℝ := fun n q ↦ lΔ n (q.1, X n q.2)
  have hgΔ_meas : ∀ n, Measurable (gΔ n) := fun n ↦
    (hlΔ_meas n).comp (measurable_fst.prodMk ((hLR.measurable_X n).comp measurable_snd))
  have hmix_eq : ∀ n ω, mixtureLR W L n ω = ∫ δ', gΔ n (δ', ω) ∂W := fun n ω ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
    have hmem : (δ', X n ω) ∈ Δ ×ˢ (univ : Set (β n)) := ⟨hδ', mem_univ _⟩
    simp [gΔ, lΔ, indicator_of_mem hmem, hLR.2.2.2.2.2.2.1 δ' hδ' n ω]
  have hadp : StronglyAdapted ℱ (mixtureLR W L) := fun n ↦ by
    have hbar : StronglyMeasurable fun x : β n ↦ ∫ δ', lΔ n (δ', x) ∂W :=
      (hlΔ_meas n).stronglyMeasurable.integral_prod_left'
    have heq : mixtureLR W L n = (fun x : β n ↦ ∫ δ', lΔ n (δ', x) ∂W) ∘ X n :=
      funext fun ω ↦ hmix_eq n ω
    rw [heq]
    exact hbar.comp_measurable (hLR.measurable_X_filtration n)
  have hgΔ_int : ∀ n, Integrable (gΔ n) (W.prod (P δ₀)) := fun n ↦ by
    refine ⟨(hgΔ_meas n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have henorm : ∀ q : ℝ × Ω, ‖gΔ n q‖ₑ = ENNReal.ofReal (gΔ n q) := fun q ↦
      Real.eNorm_eq_ofReal (hlΔ_nn n (q.1, X n q.2))
    simp_rw [henorm]
    rw [lintegral_prod _ (hgΔ_meas n).ennreal_ofReal.aemeasurable]
    have hle1 : ∫⁻ δ', ∫⁻ ω, ENNReal.ofReal (gΔ n (δ', ω)) ∂P δ₀ ∂W ≤ 1 := by
      calc ∫⁻ δ', ∫⁻ ω, ENNReal.ofReal (gΔ n (δ', ω)) ∂P δ₀ ∂W
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂W := by
            refine lintegral_mono fun δ' ↦ ?_
            by_cases hmem : δ' ∈ Δ
            · have heq_ω : (fun ω ↦ ENNReal.ofReal (gΔ n (δ', ω))) =
                  fun ω ↦ ENNReal.ofReal (L δ' n ω) := by
                ext ω
                have hp : (δ', X n ω) ∈ Δ ×ˢ (univ : Set (β n)) := ⟨hmem, mem_univ _⟩
                simp [gΔ, lΔ, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hmem n ω]
              rw [heq_ω]
              have huniv := hLR.setLIntegral_eq hmem n (@MeasurableSet.univ Ω (ℱ n))
              let _ := hLR.2.1 δ' hmem
              simpa only [Measure.restrict_univ, measure_univ] using huniv.le
            · have heq0 : (fun ω ↦ ENNReal.ofReal (gΔ n (δ', ω))) = fun _ ↦ (0 : ℝ≥0∞) := by
                ext ω
                have hp : (δ', X n ω) ∉ Δ ×ˢ (univ : Set (β n)) := fun h ↦ hmem (mem_prod.1 h).1
                simp [gΔ, lΔ, indicator_of_notMem hp]
              simp [heq0]
        _ = 1 := by simp
    exact hle1.trans_lt ENNReal.one_lt_top
  have hint_M : ∀ n, Integrable (mixtureLR W L n) (P δ₀) := fun n ↦ by
    have heq : mixtureLR W L n = fun ω ↦ ∫ δ', gΔ n (δ', ω) ∂W := funext (hmix_eq n)
    rw [heq]
    exact (hgΔ_int n).integral_prod_right
  refine ⟨martingale_of_setIntegral_eq_succ hadp hint_M fun n A hA ↦ ?_,
    fun n ↦ Eventually.of_forall fun ω ↦ ?_, ?_⟩
  · have hA_Ω : MeasurableSet A := ℱ.le n A hA
    have hA_succ : MeasurableSet[ℱ (n + 1)] A := ℱ.mono n.le_succ A hA
    have hg_res_n : Integrable (gΔ n) (W.prod ((P δ₀).restrict A)) := by
      have hle : W.prod ((P δ₀).restrict A) ≤ W.prod (P δ₀) :=
        Measure.prod_mono le_rfl Measure.restrict_le_self
      exact (hgΔ_int n).mono_measure hle
    have hg_res_succ : Integrable (gΔ (n + 1)) (W.prod ((P δ₀).restrict A)) := by
      have hle : W.prod ((P δ₀).restrict A) ≤ W.prod (P δ₀) :=
        Measure.prod_mono le_rfl Measure.restrict_le_self
      exact (hgΔ_int (n + 1)).mono_measure hle
    calc ∫ ω in A, mixtureLR W L n ω ∂P δ₀
        = ∫ ω in A, (∫ δ', gΔ n (δ', ω) ∂W) ∂P δ₀ :=
          setIntegral_congr_fun hA_Ω fun ω _ ↦ hmix_eq n ω
      _ = ∫ δ', (∫ ω in A, gΔ n (δ', ω) ∂P δ₀) ∂W := by
          rw [← integral_prod_symm (fun z : ℝ × Ω ↦ gΔ n z) hg_res_n, integral_prod _ hg_res_n]
      _ = ∫ δ', (∫ ω in A, gΔ (n + 1) (δ', ω) ∂P δ₀) ∂W := by
          refine integral_congr_ae ?_
          filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
          have heq_n : ∫ ω in A, gΔ n (δ', ω) ∂P δ₀ = (P δ').real A := by
            have hfn : (fun ω ↦ gΔ n (δ', ω)) = L δ' n := by
              ext ω
              have hp : (δ', X n ω) ∈ Δ ×ˢ (univ : Set (β n)) := ⟨hδ', mem_univ _⟩
              simp [gΔ, lΔ, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hδ' n ω]
            rw [hfn, hLR.2.2.2.2.2.2.2 δ' hδ' n A hA]
          have heq_s : ∫ ω in A, gΔ (n + 1) (δ', ω) ∂P δ₀ = (P δ').real A := by
            have hfs : (fun ω ↦ gΔ (n + 1) (δ', ω)) = L δ' (n + 1) := by
              ext ω
              have hp : (δ', X (n + 1) ω) ∈ Δ ×ˢ (univ : Set (β (n + 1))) := ⟨hδ', mem_univ _⟩
              simp [gΔ, lΔ, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hδ' (n + 1) ω]
            rw [hfs, hLR.2.2.2.2.2.2.2 δ' hδ' (n + 1) A hA_succ]
          rw [heq_n, heq_s]
      _ = ∫ ω in A, (∫ δ', gΔ (n + 1) (δ', ω) ∂W) ∂P δ₀ := by
          rw [← integral_prod _ hg_res_succ,
            integral_prod_symm (fun z : ℝ × Ω ↦ gΔ (n + 1) z) hg_res_succ]
      _ = ∫ ω in A, mixtureLR W L (n + 1) ω ∂P δ₀ :=
          setIntegral_congr_fun hA_Ω fun ω _ ↦ (hmix_eq (n + 1) ω).symm
  · rw [hmix_eq n ω]
    exact integral_nonneg fun δ' ↦ hlΔ_nn n (δ', X n ω)
  · have h0 : ∀ ω, mixtureLR W L 0 ω = 1 := fun ω ↦ by
      rw [hmix_eq 0 ω]
      have hae1 : (fun δ' ↦ gΔ 0 (δ', ω)) =ᵐ[W] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
        have hp : (δ', X 0 ω) ∈ Δ ×ˢ (univ : Set (β 0)) := ⟨hδ', mem_univ _⟩
        simp [gΔ, lΔ, indicator_of_mem hp, hLR.2.2.2.2.1 δ' hδ']
      rw [integral_congr_ae hae1]
      simp
    simp [h0]

/-- **One-sided mixture supermartingale theorem**: if `L` is a jointly measurable filtration
likelihood-ratio family relative to `δ₀ ∈ Δ` with stepwise sufficient MLR statistics, and `W` is
any probability measure concentrated on `{δ' ∈ Δ | δ₀ ≤ δ'}`, then the integrated likelihood-ratio
process `mixtureLR W L` is a test supermartingale on `(Ω, ℱ, P δ)` for every composite-null
parameter `δ ∈ Δ` with `δ ≤ δ₀`. -/
theorem isTestSupermartingale_mixture_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    (hΔ : MeasurableSet Δ) (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    (W : Measure ℝ) [IsProbabilityMeasure W] (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0)
    {δ : ℝ} (hδ : δ ∈ Δ) (hle₀ : δ ≤ δ₀) :
    IsTestSupermartingale (mixtureLR W L) ℱ (P δ) := by
  let _ := hLR.2.1 δ hδ
  let ΔPlus : Set ℝ := {δ' ∈ Δ | δ₀ ≤ δ'}
  have hΔPlus : MeasurableSet ΔPlus := hΔ.inter measurableSet_Ici
  let lPlus : ∀ n, ℝ × β n → ℝ := fun n ↦ (ΔPlus ×ˢ univ).indicator fun p ↦ l p.1 n p.2
  have hlPlus_meas : ∀ n, Measurable (lPlus n) := fun n ↦
    (hl_joint n).indicator (hΔPlus.prod MeasurableSet.univ)
  have hlPlus_nn : ∀ n p, 0 ≤ lPlus n p := fun n p ↦ by
    dsimp only [lPlus]
    by_cases hp : p ∈ ΔPlus ×ˢ (univ : Set (β n))
    · rw [indicator_of_mem hp]
      exact hLR.2.2.2.2.2.1 p.1 (mem_prod.1 hp).1.1 n p.2
    · rw [indicator_of_notMem hp]
  let gPlus : ∀ n, ℝ × Ω → ℝ := fun n q ↦ lPlus n (q.1, X n q.2)
  have hgPlus_meas : ∀ n, Measurable (gPlus n) := fun n ↦
    (hlPlus_meas n).comp (measurable_fst.prodMk ((hLR.measurable_X n).comp measurable_snd))
  have hmix_eq : ∀ n ω, mixtureLR W L n ω = ∫ δ', gPlus n (δ', ω) ∂W := fun n ω ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
    have hp : (δ', X n ω) ∈ ΔPlus ×ˢ (univ : Set (β n)) := ⟨hδ', mem_univ _⟩
    simp [gPlus, lPlus, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hδ'.1 n ω]
  have hadp : StronglyAdapted ℱ (mixtureLR W L) := fun n ↦ by
    have hbar : StronglyMeasurable fun x : β n ↦ ∫ δ', lPlus n (δ', x) ∂W :=
      (hlPlus_meas n).stronglyMeasurable.integral_prod_left'
    have heq : mixtureLR W L n = (fun x : β n ↦ ∫ δ', lPlus n (δ', x) ∂W) ∘ X n :=
      funext fun ω ↦ hmix_eq n ω
    rw [heq]
    exact hbar.comp_measurable (hLR.measurable_X_filtration n)
  have hgPlus_int : ∀ n, Integrable (gPlus n) (W.prod (P δ)) := fun n ↦ by
    refine ⟨(hgPlus_meas n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have henorm : ∀ q : ℝ × Ω, ‖gPlus n q‖ₑ = ENNReal.ofReal (gPlus n q) := fun q ↦
      Real.eNorm_eq_ofReal (hlPlus_nn n (q.1, X n q.2))
    simp_rw [henorm]
    rw [lintegral_prod _ (hgPlus_meas n).ennreal_ofReal.aemeasurable]
    have hle1 : ∫⁻ δ', ∫⁻ ω, ENNReal.ofReal (gPlus n (δ', ω)) ∂P δ ∂W ≤ 1 := by
      calc ∫⁻ δ', ∫⁻ ω, ENNReal.ofReal (gPlus n (δ', ω)) ∂P δ ∂W
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂W := by
            refine lintegral_mono fun δ' ↦ ?_
            by_cases hmem : δ' ∈ ΔPlus
            · have hsup := isTestSupermartingale_of_sufficient_mlr hLR hSuff hδ hmem.1 hle₀ hmem.2
              have heq_ω : (fun ω ↦ ENNReal.ofReal (gPlus n (δ', ω))) =
                  fun ω ↦ ENNReal.ofReal (L δ' n ω) := by
                ext ω
                have hp : (δ', X n ω) ∈ ΔPlus ×ˢ (univ : Set (β n)) := ⟨hmem, mem_univ _⟩
                simp [gPlus, lPlus, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hmem.1 n ω]
              rw [heq_ω, ← ofReal_integral_eq_lintegral_ofReal (hsup.integrable n)
                (hsup.ae_nonneg n)]
              exact (ENNReal.ofReal_le_ofReal (hsup.integral_le_one n)).trans_eq ENNReal.ofReal_one
            · have heq0 : (fun ω ↦ ENNReal.ofReal (gPlus n (δ', ω))) = fun _ ↦ (0 : ℝ≥0∞) := by
                ext ω
                have hp : (δ', X n ω) ∉ ΔPlus ×ˢ (univ : Set (β n)) :=
                  fun h ↦ hmem (mem_prod.1 h).1
                simp [gPlus, lPlus, indicator_of_notMem hp]
              simp [heq0]
        _ = 1 := by simp
    exact hle1.trans_lt ENNReal.one_lt_top
  have hint_M : ∀ n, Integrable (mixtureLR W L n) (P δ) := fun n ↦ by
    have heq : mixtureLR W L n = fun ω ↦ ∫ δ', gPlus n (δ', ω) ∂W := funext (hmix_eq n)
    rw [heq]
    exact (hgPlus_int n).integral_prod_right
  refine ⟨supermartingale_of_setIntegral_succ_le hadp hint_M fun n A hA ↦ ?_,
    fun n ↦ Eventually.of_forall fun ω ↦ ?_, ?_⟩
  · have hA_Ω : MeasurableSet A := ℱ.le n A hA
    have hg_res_n : Integrable (gPlus n) (W.prod ((P δ).restrict A)) :=
      (hgPlus_int n).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hg_res_succ : Integrable (gPlus (n + 1)) (W.prod ((P δ).restrict A)) :=
      (hgPlus_int (n + 1)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    calc ∫ ω in A, mixtureLR W L (n + 1) ω ∂P δ
        = ∫ ω in A, (∫ δ', gPlus (n + 1) (δ', ω) ∂W) ∂P δ :=
          setIntegral_congr_fun hA_Ω fun ω _ ↦ hmix_eq (n + 1) ω
      _ = ∫ δ', (∫ ω in A, gPlus (n + 1) (δ', ω) ∂P δ) ∂W := by
          rw [← integral_prod_symm (fun z : ℝ × Ω ↦ gPlus (n + 1) z) hg_res_succ,
            integral_prod _ hg_res_succ]
      _ ≤ ∫ δ', (∫ ω in A, gPlus n (δ', ω) ∂P δ) ∂W := by
          refine integral_mono hg_res_succ.integral_prod_left hg_res_n.integral_prod_left
            fun δ' ↦ ?_
          by_cases hmem : δ' ∈ ΔPlus
          · have hsup := isTestSupermartingale_of_sufficient_mlr hLR hSuff hδ hmem.1 hle₀ hmem.2
            have hfn : (fun ω ↦ gPlus n (δ', ω)) = L δ' n := by
              ext ω
              have hp : (δ', X n ω) ∈ ΔPlus ×ˢ (univ : Set (β n)) := ⟨hmem, mem_univ _⟩
              simp [gPlus, lPlus, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hmem.1 n ω]
            have hfs : (fun ω ↦ gPlus (n + 1) (δ', ω)) = L δ' (n + 1) := by
              ext ω
              have hp : (δ', X (n + 1) ω) ∈ ΔPlus ×ˢ (univ : Set (β (n + 1))) := ⟨hmem, mem_univ _⟩
              simp [gPlus, lPlus, indicator_of_mem hp, hLR.2.2.2.2.2.2.1 δ' hmem.1 (n + 1) ω]
            rw [hfn, hfs]
            exact hsup.supermartingale.setIntegral_le n.le_succ hA
          · have heq0_s : (fun ω ↦ gPlus (n + 1) (δ', ω)) = fun _ ↦ (0 : ℝ) := by
              ext ω
              have hp : (δ', X (n + 1) ω) ∉ ΔPlus ×ˢ (univ : Set (β (n + 1))) :=
                fun h ↦ hmem (mem_prod.1 h).1
              simp [gPlus, lPlus, indicator_of_notMem hp]
            have heq0_n : (fun ω ↦ gPlus n (δ', ω)) = fun _ ↦ (0 : ℝ) := by
              ext ω
              have hp : (δ', X n ω) ∉ ΔPlus ×ˢ (univ : Set (β n)) :=
                fun h ↦ hmem (mem_prod.1 h).1
              simp [gPlus, lPlus, indicator_of_notMem hp]
            simp [heq0_s, heq0_n]
      _ = ∫ ω in A, (∫ δ', gPlus n (δ', ω) ∂W) ∂P δ := by
          rw [← integral_prod _ hg_res_n, integral_prod_symm (fun z : ℝ × Ω ↦ gPlus n z) hg_res_n]
      _ = ∫ ω in A, mixtureLR W L n ω ∂P δ :=
          setIntegral_congr_fun hA_Ω fun ω _ ↦ (hmix_eq n ω).symm
  · rw [hmix_eq n ω]
    exact integral_nonneg fun δ' ↦ hlPlus_nn n (δ', X n ω)
  · have h0 : ∀ ω, mixtureLR W L 0 ω = 1 := fun ω ↦ by
      rw [hmix_eq 0 ω]
      have hae1 : (fun δ' ↦ gPlus 0 (δ', ω)) =ᵐ[W] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
        have hp : (δ', X 0 ω) ∈ ΔPlus ×ˢ (univ : Set (β 0)) := ⟨hδ', mem_univ _⟩
        simp [gPlus, lPlus, indicator_of_mem hp, hLR.2.2.2.2.1 δ' hδ'.1]
      rw [integral_congr_ae hae1]
      simp
    simp [h0]

/-- Every one-sided mixture test supermartingale `mixtureLR W L` is an e-process on
`(Ω, ℱ, P δ)` for all `δ ∈ Δ` with `δ ≤ δ₀`. -/
theorem isEProcess_mixture_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    (hΔ : MeasurableSet Δ) (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    (W : Measure ℝ) [IsProbabilityMeasure W] (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0)
    {δ : ℝ} (hδ : δ ∈ Δ) (hle₀ : δ ≤ δ₀) :
    IsEProcess (mixtureLR W L) ℱ (P δ) := by
  let _ := hLR.2.1 δ hδ
  exact (isTestSupermartingale_mixture_of_sufficient_mlr hLR hSuff hΔ hl_joint W hW_supp hδ
    hle₀).isEProcess

end MixturePriors

end Papers.arxiv_2502_04208

end
