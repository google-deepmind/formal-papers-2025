module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.MixedBias.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.StrongLaw

/-!
# Finite-Sample One-Step Reduction and Doubly Robust Consistency

This module formalizes under standard Lean axioms the exact finite-sample coincidence between the
semiparametric one-step estimator `MeasureTheory.oneStepEstimator` and `mixedBiasEstimator`, the
population product-bias double robustness identity, and convergence in probability
(`MeasureTheory.TendstoInMeasure`) of `mixedBiasEstimator` for both finite-basis linear nuisance
estimators and arbitrary non-linear nuisance estimators.

## Main declarations

- `Papers.arxiv_2509_22452.oneStepEstimator_eq_mixedBiasEstimator`: finite-sample equivalence
  between `MeasureTheory.oneStepEstimator` and `mixedBiasEstimator` for nonempty samples.
- `Papers.arxiv_2509_22452.integral_mixedBiasScore_sub_eq`,
  `Papers.arxiv_2509_22452.integral_mixedBiasScore_eq_of_ae_eq_or`,
  `Papers.arxiv_2509_22452.integral_mixedBiasScore_eq_of_ae_eq_left`,
  `Papers.arxiv_2509_22452.integral_mixedBiasScore_eq_of_ae_eq_right`: population product-bias
  identity and double robustness under $s_0 = 0$.
- `Papers.arxiv_2509_22452.tendstoInMeasure_mixedBiasEstimator`: doubly robust consistency in
  probability for finite-basis linear nuisance estimators.
- `Papers.arxiv_2509_22452.tendstoInMeasure_mixedBiasEstimator_general`: doubly robust consistency
  in probability for arbitrary (possibly non-linear) nuisance estimators under empirical $L^2$ and
  empirical linear-functional convergence.
-/

public section

namespace Papers.arxiv_2509_22452

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section EstimatorsAndConsistency

private lemma integral_influenceFunction_eq_zero_of_prob {𝒪 : Type*} [MeasurableSpace 𝒪]
    (M : Set (Measure 𝒪)) (χ : Measure 𝒪 → ℝ) (P : Measure 𝒪) [IsProbabilityMeasure P] :
    ∫ o, influenceFunction M χ P o ∂P = 0 := by
  classical
  refine MeasureTheory.mem_zeroMeanL2_iff.mp ?_
  by_cases hdiff : MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P
  · exact MeasureTheory.semiparametricTangentSpace_le_zeroMeanL2 M P
      (hdiff.isCanonicalGradientAt_canonicalGradient.1 (0 : Fin 1))
  · rw [influenceFunction_def, MeasureTheory.canonicalGradient_def, dite_eq_right hdiff]
    exact Submodule.zero_mem _

private lemma param_eq_neg_integral_prod_add_of_decomp {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒵] {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ}
    {a b : Measure 𝒪 → 𝒵 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀) {P : Measure 𝒪} (hP : P ∈ M) :
    χ P = -(∫ o, s_ab o * a P (Z o) * b P (Z o) ∂P) + ∫ o, s₀ o ∂P := by
  have : IsProbabilityMeasure P := hd.1.1 hP
  obtain ⟨ha, hb⟩ := hd.2.1 P hP
  have hint_prod := hd.2.2.2.1 P hP (a P) (b P) ha hb
  have hint_m₁ := (hd.2.2.2.2.1 P hP (a P) ha).1
  have hint_m₂ := (hd.2.2.2.2.2 P hP (b P) hb).1
  have hint_12 : Integrable (fun o ↦ s_ab o * a P (Z o) * b P (Z o) + m₁ (a P) o) P :=
    hint_prod.add hint_m₁
  have hint_123 : Integrable (fun o ↦ s_ab o * a P (Z o) * b P (Z o) + m₁ (a P) o + m₂ (b P) o) P :=
    hint_12.add hint_m₂
  have hint_1234 : Integrable
      (fun o ↦ s_ab o * a P (Z o) * b P (Z o) + m₁ (a P) o + m₂ (b P) o + s₀ o) P :=
    hint_123.add (hd.2.2.1 P hP)
  have h0 := integral_influenceFunction_eq_zero_of_prob M χ P
  rw [integral_congr_ae (hd.1.2.2 P hP), integral_sub hint_1234 (integrable_const (χ P)),
    integral_add hint_123 (hd.2.2.1 P hP), integral_add hint_12 hint_m₂,
    integral_add hint_prod hint_m₁, integral_const, probReal_univ, one_smul] at h0
  linarith [(hd.2.2.2.2.1 P hP (a P) ha).2, (hd.2.2.2.2.2 P hP (b P) hb).2]

/-- For any nonempty sample ($n \neq 0$), the general one-step estimator
`MeasureTheory.oneStepEstimator χ D P_hat O` with influence score
$D(\widehat{P})(o) = s_{ab}(o) \widehat{a}(Z(o)) \widehat{b}(Z(o)) + m_1(o, \widehat{a})
+ m_2(o, \widehat{b}) - \chi(\widehat{P})$ coincides identically with `mixedBiasEstimator`. -/
theorem oneStepEstimator_eq_mixedBiasEstimator {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] {n : ℕ}
    (hn : n ≠ 0) (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ) (D : Measure 𝒪 → 𝒪 → ℝ)
    (P_hat : Measure 𝒪) (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ)
    (hD : ∀ o, D P_hat o =
      s_ab o * a_hat (Z o) * b_hat (Z o) + m₁ a_hat o + m₂ b_hat o - χ P_hat) :
    MeasureTheory.oneStepEstimator χ D P_hat O =
      mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat := by
  have hD_eq : D P_hat =
      fun o ↦ (s_ab o * a_hat (Z o) * b_hat (Z o) + m₁ a_hat o + m₂ b_hat o) - χ P_hat :=
    funext hD
  rw [MeasureTheory.oneStepEstimator_def, hD_eq, MeasureTheory.empiricalMean_sub,
    MeasureTheory.empiricalMean_const hn, ← mixedBiasEstimator_eq_empiricalMean]
  ring

/-- Population product-bias identity for the mixed-bias score under $s_0 = 0$: for any candidate
nuisance functions $a, b \in L^2((P_0)_Z)$, the population expectation error of
$s_{ab} a(Z) b(Z) + m_1(O, a) + m_2(O, b)$ relative to $\chi(P_0)$ equals
$E_{P_0}[s_{ab}(O)(a(Z) - a_{P_0}(Z))(b(Z) - b_{P_0}(Z))]$. -/
theorem integral_mixedBiasScore_sub_eq {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒵]
    {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ}
    {a₀ b₀ : Measure 𝒪 → 𝒵 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a₀ b₀ m₁ m₂ 0)
    {P₀ : Measure 𝒪} (hP₀ : P₀ ∈ M) {a b : 𝒵 → ℝ}
    (ha : MemLp a 2 (P₀.map Z)) (hb : MemLp b 2 (P₀.map Z)) :
    (∫ o, (s_ab o * a (Z o) * b (Z o) + m₁ a o + m₂ b o) ∂P₀) - χ P₀ =
      ∫ o, s_ab o * (a (Z o) - a₀ P₀ (Z o)) * (b (Z o) - b₀ P₀ (Z o)) ∂P₀ := by
  obtain ⟨ha₀, hb₀⟩ := hd.2.1 P₀ hP₀
  have hi_ab := hd.2.2.2.1 P₀ hP₀ a b ha hb
  have hi_m₁ := hd.2.2.2.2.1 P₀ hP₀ a ha
  have hi_m₂ := hd.2.2.2.2.2 P₀ hP₀ b hb
  have hi_ab₀ := hd.2.2.2.1 P₀ hP₀ a (b₀ P₀) ha hb₀
  have hi_a₀b := hd.2.2.2.1 P₀ hP₀ (a₀ P₀) b ha₀ hb
  have hi_00 := hd.2.2.2.1 P₀ hP₀ (a₀ P₀) (b₀ P₀) ha₀ hb₀
  have hχ := param_eq_neg_integral_prod_add_of_decomp hd hP₀
  rw [Pi.zero_def, integral_zero, add_zero] at hχ
  have h12 : Integrable (fun o ↦ s_ab o * a (Z o) * b (Z o) + m₁ a o) P₀ := hi_ab.add hi_m₁.1
  rw [integral_add h12 hi_m₂.1, integral_add hi_ab hi_m₁.1, hi_m₁.2, hi_m₂.2, hχ]
  have h_expand : (fun o ↦ s_ab o * (a (Z o) - a₀ P₀ (Z o)) * (b (Z o) - b₀ P₀ (Z o))) =
      fun o ↦ s_ab o * a (Z o) * b (Z o) - s_ab o * a (Z o) * b₀ P₀ (Z o) -
        s_ab o * a₀ P₀ (Z o) * b (Z o) + s_ab o * a₀ P₀ (Z o) * b₀ P₀ (Z o) := by ext o; ring
  have hd12 : Integrable
      (fun o ↦ s_ab o * a (Z o) * b (Z o) - s_ab o * a (Z o) * b₀ P₀ (Z o)) P₀ :=
    hi_ab.sub hi_ab₀
  have hd123 : Integrable
      (fun o ↦ s_ab o * a (Z o) * b (Z o) - s_ab o * a (Z o) * b₀ P₀ (Z o) -
        s_ab o * a₀ P₀ (Z o) * b (Z o)) P₀ :=
    hd12.sub hi_a₀b
  rw [h_expand, integral_add hd123 hi_00, integral_sub hd12 hi_a₀b, integral_sub hi_ab hi_ab₀]
  ring

/-- Population double robustness: if either $a = a_{P_0}$ or $b = b_{P_0}$ almost everywhere under
$(P_0)_Z$, then the mixed-bias score has expectation $\chi(P_0)$ under $P_0$. -/
theorem integral_mixedBiasScore_eq_of_ae_eq_or {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒵] {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {P₀ : Measure 𝒪}
    (hZ : AEMeasurable Z P₀) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a₀ b₀ : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a₀ b₀ m₁ m₂ 0)
    (hP₀ : P₀ ∈ M) {a b : 𝒵 → ℝ}
    (ha : MemLp a 2 (P₀.map Z)) (hb : MemLp b 2 (P₀.map Z))
    (hdr : (a =ᵐ[P₀.map Z] a₀ P₀) ∨ (b =ᵐ[P₀.map Z] b₀ P₀)) :
    ∫ o, (s_ab o * a (Z o) * b (Z o) + m₁ a o + m₂ b o) ∂P₀ = χ P₀ := by
  rw [← sub_eq_zero, integral_mixedBiasScore_sub_eq hd hP₀ ha hb]
  rcases hdr with ha_eq | hb_eq
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_of_ae_map hZ (p := fun z ↦ a z = a₀ P₀ z) ha_eq] with o ho
    change s_ab o * (a (Z o) - a₀ P₀ (Z o)) * (b (Z o) - b₀ P₀ (Z o)) = 0
    rw [ho, sub_self, mul_zero, zero_mul]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_of_ae_map hZ (p := fun z ↦ b z = b₀ P₀ z) hb_eq] with o ho
    change s_ab o * (a (Z o) - a₀ P₀ (Z o)) * (b (Z o) - b₀ P₀ (Z o)) = 0
    rw [ho, sub_self, mul_zero]

/-- Left-nuisance specialization of `integral_mixedBiasScore_eq_of_ae_eq_or`. -/
theorem integral_mixedBiasScore_eq_of_ae_eq_left {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒵] {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {P₀ : Measure 𝒪}
    (hZ : AEMeasurable Z P₀) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a₀ b₀ : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a₀ b₀ m₁ m₂ 0)
    (hP₀ : P₀ ∈ M) {a b : 𝒵 → ℝ} (ha : MemLp a 2 (P₀.map Z)) (hb : MemLp b 2 (P₀.map Z))
    (ha_eq : a =ᵐ[P₀.map Z] a₀ P₀) :
    ∫ o, (s_ab o * a (Z o) * b (Z o) + m₁ a o + m₂ b o) ∂P₀ = χ P₀ :=
  integral_mixedBiasScore_eq_of_ae_eq_or hZ hd hP₀ ha hb (Or.inl ha_eq)

/-- Right-nuisance specialization of `integral_mixedBiasScore_eq_of_ae_eq_or`. -/
theorem integral_mixedBiasScore_eq_of_ae_eq_right {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒵] {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {P₀ : Measure 𝒪}
    (hZ : AEMeasurable Z P₀) {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a₀ b₀ : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a₀ b₀ m₁ m₂ 0)
    (hP₀ : P₀ ∈ M) {a b : 𝒵 → ℝ} (ha : MemLp a 2 (P₀.map Z)) (hb : MemLp b 2 (P₀.map Z))
    (hb_eq : b =ᵐ[P₀.map Z] b₀ P₀) :
    ∫ o, (s_ab o * a (Z o) * b (Z o) + m₁ a o + m₂ b o) ∂P₀ = χ P₀ :=
  integral_mixedBiasScore_eq_of_ae_eq_or hZ hd hP₀ ha hb (Or.inr hb_eq)

private lemma memLp_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_and_integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma linearMap_finset_sum_mul {𝒪 𝒵 ι : Type*} (m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    (s : Finset ι) (c : ι → ℝ) (φ : 𝒵 → ι → ℝ) :
    m (fun z ↦ ∑ i ∈ s, c i * φ z i) = fun o ↦ ∑ i ∈ s, c i * m (fun z ↦ φ z i) o := by
  have h_fn : (fun z ↦ ∑ i ∈ s, c i * φ z i) = ∑ i ∈ s, c i • (fun z ↦ φ z i) := by
    ext z; simp [Finset.sum_apply, smul_eq_mul]
  rw [h_fn, map_sum]; ext o; simp [Finset.sum_apply, map_smul, smul_eq_mul]

private lemma tendstoInMeasure_const_fn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} {l : Filter ι} (c : ℝ) :
    MeasureTheory.TendstoInMeasure μ (fun _ _ ↦ c) l (fun _ ↦ c) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm]
  intro ε hε
  have h_empty : {ω : Ω | ε ≤ ‖c - c‖} = ∅ := by ext ω; simp [hε.not_ge]
  simp_rw [h_empty, measure_empty]; exact tendsto_const_nhds

private lemma tendstoInMeasure_add_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {f₁ f₂ : ι → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : MeasureTheory.TendstoInMeasure μ f₁ l g₁)
    (h₂ : MeasureTheory.TendstoInMeasure μ f₂ l g₂) :
    MeasureTheory.TendstoInMeasure μ (fun i ω ↦ f₁ i ω + f₂ i ω) l (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hsum : Tendsto
      (fun i ↦ μ {ω | ε / 2 ≤ ‖f₁ i ω - g₁ ω‖} + μ {ω | ε / 2 ≤ ‖f₂ i ω - g₂ ω‖}) l (𝓝 0) := by
    simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra! hlt
  have htri : ‖f₁ i ω + f₂ i ω - (g₁ ω + g₂ ω)‖ ≤ ‖f₁ i ω - g₁ ω‖ + ‖f₂ i ω - g₂ ω‖ := by
    rw [show f₁ i ω + f₂ i ω - (g₁ ω + g₂ ω) = (f₁ i ω - g₁ ω) + (f₂ i ω - g₂ ω) by ring]
    exact norm_add_le _ _
  linarith [Set.mem_ofPred_eq.mp hω, hlt.1, hlt.2]

private lemma tendstoInMeasure_finset_sum_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι α : Type*} {l : Filter ι} (s : Finset α) {f : α → ι → Ω → ℝ} {g : α → Ω → ℝ}
    (h : ∀ a ∈ s, MeasureTheory.TendstoInMeasure μ (f a) l (g a)) :
    MeasureTheory.TendstoInMeasure μ (fun i ω ↦ ∑ a ∈ s, f a i ω) l (fun ω ↦ ∑ a ∈ s, g a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInMeasure_const_fn μ 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendstoInMeasure_add_fn (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma tendstoInMeasure_mul_const_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {u v : ι → Ω → ℝ} {c₁ c₂ : ℝ}
    (hu : MeasureTheory.TendstoInMeasure μ u l (fun _ ↦ c₁))
    (hv : MeasureTheory.TendstoInMeasure μ v l (fun _ ↦ c₂)) :
    MeasureTheory.TendstoInMeasure μ (fun i ω ↦ u i ω * v i ω) l (fun _ ↦ c₁ * c₂) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hu hv
  have h_prod_zero : MeasureTheory.TendstoInMeasure μ
      (fun i ω ↦ (u i ω - c₁) * (v i ω - c₂)) l (fun _ ↦ 0) := by
    rw [MeasureTheory.tendstoInMeasure_iff_norm]
    intro ε hε
    have hsum : Tendsto
        (fun i ↦ μ {ω | √ε ≤ ‖u i ω - c₁‖} + μ {ω | √ε ≤ ‖v i ω - c₂‖}) l (𝓝 0) := by
      simpa using (hu √ε (Real.sqrt_pos.mpr hε)).add (hv √ε (Real.sqrt_pos.mpr hε))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have hm : ‖(u i ω - c₁) * (v i ω - c₂) - 0‖ < ε := by
      rw [sub_zero, norm_mul]
      exact (mul_lt_mul'' hlt.1 hlt.2 (norm_nonneg _) (norm_nonneg _)).trans_eq
        (Real.mul_self_sqrt hε.le)
    exact hm.not_ge (Set.mem_ofPred_eq.mp hω)
  have h_smul_left : ∀ (c : ℝ) {w : ι → Ω → ℝ} {d : ℝ},
      (∀ ε > 0, Tendsto (fun i ↦ μ {ω | ε ≤ ‖w i ω - d‖}) l (𝓝 0)) →
      MeasureTheory.TendstoInMeasure μ (fun i ω ↦ c * (w i ω - d)) l (fun _ ↦ 0) := by
    intro c w d hw
    rw [MeasureTheory.tendstoInMeasure_iff_norm]
    intro ε hε
    by_cases hc : c = 0
    · have h_empty : ∀ i, {ω : Ω | ε ≤ ‖c * (w i ω - d) - 0‖} = ∅ := fun _ ↦ by
        ext ω; simp [hc, hε.not_ge]
      simp_rw [h_empty, measure_empty]; exact tendsto_const_nhds
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hw (ε / ‖c‖) (div_pos hε hc_pos)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
      exact (div_le_iff₀' hc_pos).mpr (by simpa [sub_zero, norm_mul] using hω)
  exact (tendstoInMeasure_add_fn (tendstoInMeasure_add_fn
    (tendstoInMeasure_add_fn h_prod_zero (h_smul_left c₁ hv)) (h_smul_left c₂ hu))
    (tendstoInMeasure_const_fn μ (c₁ * c₂))).congr
    (fun i ↦ ae_of_all _ fun ω ↦ by dsimp; ring) (ae_of_all _ fun _ ↦ by dsimp; ring)

private lemma tendstoInMeasure_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} (hfg : ∀ i ω, f i ω ^ 2 ≤ g i ω)
    (hg : MeasureTheory.TendstoInMeasure μ g l (fun _ ↦ 0)) :
    MeasureTheory.TendstoInMeasure μ f l (fun _ ↦ 0) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hg (ε ^ 2) (sq_pos_of_pos hε)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  have hω' : ε ≤ |f i ω| := by simpa [Real.norm_eq_abs] using hω
  rw [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
  exact ((sq_le_sq.mpr (by rwa [abs_of_pos hε])).trans (hfg i ω)).trans (le_abs_self _)

private lemma empiricalMean_weighted_mul_sq_le {𝒪 : Type*} {n : ℕ} (O : Fin (n + 1) → 𝒪)
    {w : 𝒪 → ℝ} {C : ℝ} (hw : ∀ o, |w o| ≤ C) (u v : 𝒪 → ℝ) :
    (MeasureTheory.empiricalMean O (fun o ↦ w o * u o * v o)) ^ 2 ≤
      C ^ 2 * (MeasureTheory.empiricalMean O (fun o ↦ u o ^ 2) *
        MeasureTheory.empiricalMean O (fun o ↦ v o ^ 2)) := by
  rw [MeasureTheory.empiricalMean_def, MeasureTheory.empiricalMean_def,
    MeasureTheory.empiricalMean_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h_abs : |∑ i : Fin (n + 1), w (O i) * u (O i) * v (O i)| ≤
      ∑ i : Fin (n + 1), (C * |u (O i)|) * |v (O i)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw (O i)) (abs_nonneg _)) (abs_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ C * |u (O i)|) (fun i ↦ |v (O i)|)
  have hsq : (∑ i : Fin (n + 1), w (O i) * u (O i) * v (O i)) ^ 2 ≤
      C ^ 2 * ((∑ i : Fin (n + 1), u (O i) ^ 2) * ∑ i : Fin (n + 1), v (O i) ^ 2) := by
    calc (∑ i : Fin (n + 1), w (O i) * u (O i) * v (O i)) ^ 2
        = |∑ i : Fin (n + 1), w (O i) * u (O i) * v (O i)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : Fin (n + 1), (C * |u (O i)|) * |v (O i)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      _ ≤ (∑ i : Fin (n + 1), (C * |u (O i)|) ^ 2) * ∑ i : Fin (n + 1), |v (O i)| ^ 2 := hcs
      _ = C ^ 2 * ((∑ i : Fin (n + 1), u (O i) ^ 2) * ∑ i : Fin (n + 1), v (O i) ^ 2) := by
          simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]; ring
  calc ((↑(n + 1) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w (O i) * u (O i) * v (O i)) ^ 2
      = ((↑(n + 1) : ℝ)⁻¹) ^ 2 * (∑ i : Fin (n + 1), w (O i) * u (O i) * v (O i)) ^ 2 := by ring
    _ ≤ ((↑(n + 1) : ℝ)⁻¹) ^ 2 *
          (C ^ 2 * ((∑ i : Fin (n + 1), u (O i) ^ 2) * ∑ i : Fin (n + 1), v (O i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = C ^ 2 * (((↑(n + 1) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u (O i) ^ 2) *
          ((↑(n + 1) : ℝ)⁻¹ * ∑ i : Fin (n + 1), v (O i) ^ 2)) := by ring

private lemma tendstoInMeasure_empiricalMean_of_integrable {𝒪 Ω : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P₀ : Measure 𝒪}
    {O_seq : ℕ → Ω → 𝒪} (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on O_seq))
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (O_seq i) P₀ μ) {f : 𝒪 → ℝ} (hf : Integrable f P₀) :
    MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω) f)
      atTop (fun _ ↦ ∫ o, f o ∂P₀) := by
  let X : ℕ → Ω → ℝ := fun i ↦ f ∘ O_seq i
  have hf_aem : AEMeasurable f P₀ := hf.aestronglyMeasurable.aemeasurable
  have hX_int : ∀ i, Integrable (X i) μ := fun i ↦
    (integrable_map_measure ((hlaw i).map_eq.symm ▸ hf.aestronglyMeasurable)
      (hlaw i).aemeasurable).mp ((hlaw i).map_eq.symm ▸ hf)
  have hX_indep : Pairwise ((· ⟂ᵢ[μ] ·) on X) := fun i j hij ↦
    (hindep hij).comp₀ (hlaw i).aemeasurable (hlaw j).aemeasurable
      ((hlaw i).map_eq.symm ▸ hf_aem) ((hlaw j).map_eq.symm ▸ hf_aem)
  have hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ProbabilityTheory.IdentDistrib.comp_of_aemeasurable
      ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
      ((hlaw i).map_eq.symm ▸ hf_aem)
  have h_slln := ProbabilityTheory.strong_law_ae_real X (hX_int 0) hX_indep hX_ident
  have h_exp : ∫ ω, X 0 ω ∂μ = ∫ o, f o ∂P₀ := by
    dsimp [X]; rw [← (hlaw 0).map_eq]
    exact (integral_map (hlaw 0).aemeasurable
      ((hlaw 0).map_eq.symm ▸ hf.aestronglyMeasurable)).symm
  have h_ae : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω) f)
      atTop (𝓝 (∫ o, f o ∂P₀)) := by
    filter_upwards [h_slln] with ω hω
    have hcomp := hω.comp (tendsto_add_atTop_nat 1)
    rw [h_exp] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp [X, Function.comp_def]
    rw [MeasureTheory.empiricalMean_def,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ f (O_seq i ω)) (n + 1),
      Nat.cast_add, Nat.cast_one, smul_eq_mul, div_eq_inv_mul]
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) h_ae
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin (n + 1), X i ω) μ :=
    (integrable_and_integral_finset_sum_fn (Finset.univ : Finset (Fin (n + 1)))
      fun i _ ↦ hX_int i).1
  exact (hsum_int.const_mul (↑(n + 1) : ℝ)⁻¹).aestronglyMeasurable

/-- Asymptotic doubly robust consistency in probability (`MeasureTheory.TendstoInMeasure`) of
`mixedBiasEstimator` on pairwise independent identically distributed observations of law $P_0$:
when finite-basis nuisance estimators $\widehat{a}_n(z) = \sum_j \widehat{\beta}_{n,j} \varphi_j(z)$
and $\widehat{b}_n(z) = \sum_k \widehat{\alpha}_{n,k} \psi_k(z)$ have coefficients converging in
probability to $\beta^*$ and $\alpha^*$, and either $\sum_j \beta^*_j \varphi_j = a_{P_0}$ or
$\sum_k \alpha^*_k \psi_k = b_{P_0}$ almost everywhere under $(P_0)_Z$, the estimator converges in
probability to $\chi(P_0)$. -/
theorem tendstoInMeasure_mixedBiasEstimator {𝒪 𝒵 Ω J K : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] [Fintype J] [Fintype K] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} (hZ : Measurable Z)
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a₀ b₀ : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a₀ b₀ m₁ m₂ 0)
    {P₀ : Measure 𝒪} (hP₀ : P₀ ∈ M) (O_seq : ℕ → Ω → 𝒪)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on O_seq))
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (O_seq i) P₀ μ)
    {φ : 𝒵 → J → ℝ} (hφ : ∀ j, MemLp (fun z ↦ φ z j) 2 (P₀.map Z))
    {ψ : 𝒵 → K → ℝ} (hψ : ∀ k, MemLp (fun z ↦ ψ z k) 2 (P₀.map Z))
    {β_hat : ℕ → Ω → J → ℝ} {β_star : J → ℝ}
    (hβ : ∀ j, MeasureTheory.TendstoInMeasure μ (fun n ω ↦ β_hat n ω j) atTop (fun _ ↦ β_star j))
    {α_hat : ℕ → Ω → K → ℝ} {α_star : K → ℝ}
    (hα : ∀ k, MeasureTheory.TendstoInMeasure μ (fun n ω ↦ α_hat n ω k) atTop (fun _ ↦ α_star k))
    (hdr : ((fun z ↦ ∑ j : J, β_star j * φ z j) =ᵐ[P₀.map Z] a₀ P₀) ∨
      ((fun z ↦ ∑ k : K, α_star k * ψ z k) =ᵐ[P₀.map Z] b₀ P₀)) :
    MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ mixedBiasEstimator (fun i : Fin (n + 1) ↦ O_seq i ω) Z s_ab m₁ m₂
        (fun z ↦ ∑ j : J, β_hat n ω j * φ z j)
        (fun z ↦ ∑ k : K, α_hat n ω k * ψ z k))
      atTop (fun _ ↦ χ P₀) := by
  let a_star : 𝒵 → ℝ := fun z ↦ ∑ j : J, β_star j * φ z j
  let b_star : 𝒵 → ℝ := fun z ↦ ∑ k : K, α_star k * ψ z k
  have ha_star : MemLp a_star 2 (P₀.map Z) :=
    memLp_finset_sum_fn Finset.univ fun j _ ↦ (hφ j).const_mul (β_star j)
  have hb_star : MemLp b_star 2 (P₀.map Z) :=
    memLp_finset_sum_fn Finset.univ fun k _ ↦ (hψ k).const_mul (α_star k)
  have h_t1 := tendstoInMeasure_finset_sum_fn Finset.univ fun j _ ↦
    tendstoInMeasure_finset_sum_fn Finset.univ fun k _ ↦
      tendstoInMeasure_mul_const_limit (tendstoInMeasure_mul_const_limit (hβ j) (hα k))
        (tendstoInMeasure_empiricalMean_of_integrable hindep hlaw
          (hd.2.2.2.1 P₀ hP₀ _ _ (hφ j) (hψ k)))
  have h_t2 := tendstoInMeasure_finset_sum_fn Finset.univ fun j _ ↦
    tendstoInMeasure_mul_const_limit (hβ j)
      (tendstoInMeasure_empiricalMean_of_integrable hindep hlaw (hd.2.2.2.2.1 P₀ hP₀ _ (hφ j)).1)
  have h_t3 := tendstoInMeasure_finset_sum_fn Finset.univ fun k _ ↦
    tendstoInMeasure_mul_const_limit (hα k)
      (tendstoInMeasure_empiricalMean_of_integrable hindep hlaw (hd.2.2.2.2.2 P₀ hP₀ _ (hψ k)).1)
  have h_sum := tendstoInMeasure_add_fn (tendstoInMeasure_add_fn h_t1 h_t2) h_t3
  have h_est_eq : ∀ n ω,
      (∑ j : J, ∑ k : K, (β_hat n ω j * α_hat n ω k) *
          MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
            (fun o ↦ s_ab o * φ (Z o) j * ψ (Z o) k)) +
        (∑ j : J, β_hat n ω j *
          MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω) (m₁ (fun z ↦ φ z j))) +
        (∑ k : K, α_hat n ω k *
          MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω) (m₂ (fun z ↦ ψ z k))) =
      mixedBiasEstimator (fun i : Fin (n + 1) ↦ O_seq i ω) Z s_ab m₁ m₂
        (fun z ↦ ∑ j : J, β_hat n ω j * φ z j)
        (fun z ↦ ∑ k : K, α_hat n ω k * ψ z k) := fun n ω ↦ by
    rw [mixedBiasEstimator_def, linearMap_finset_sum_mul m₁, linearMap_finset_sum_mul m₂]
    simp only [MeasureTheory.empiricalMean_def, smul_eq_mul]
    congr 1
    · congr 1
      · calc (∑ j : J, ∑ k : K, (β_hat n ω j * α_hat n ω k) *
              ((↑(n + 1) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
                s_ab (O_seq i ω) * φ (Z (O_seq i ω)) j * ψ (Z (O_seq i ω)) k))
            = ∑ j : J, ∑ k : K, ∑ i : Fin (n + 1),
                (↑(n + 1) : ℝ)⁻¹ * (s_ab (O_seq i ω) *
                  (β_hat n ω j * φ (Z (O_seq i ω)) j) *
                  (α_hat n ω k * ψ (Z (O_seq i ω)) k)) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
                simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin (n + 1), ∑ j : J, ∑ k : K,
                (↑(n + 1) : ℝ)⁻¹ * (s_ab (O_seq i ω) *
                  (β_hat n ω j * φ (Z (O_seq i ω)) j) *
                  (α_hat n ω k * ψ (Z (O_seq i ω)) k)) := by
              exact (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans Finset.sum_comm
          _ = (↑(n + 1) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
                s_ab (O_seq i ω) * (∑ j : J, β_hat n ω j * φ (Z (O_seq i ω)) j) *
                  (∑ k : K, α_hat n ω k * ψ (Z (O_seq i ω)) k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_assoc (s_ab (O_seq i ω)), Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h_lim_eq :
      (∑ j : J, ∑ k : K, (β_star j * α_star k) * ∫ o, s_ab o * φ (Z o) j * ψ (Z o) k ∂P₀) +
        (∑ j : J, β_star j * ∫ o, m₁ (fun z ↦ φ z j) o ∂P₀) +
        (∑ k : K, α_star k * ∫ o, m₂ (fun z ↦ ψ z k) o ∂P₀) = χ P₀ := by
    have h_int1 : (∑ j : J, ∑ k : K, (β_star j * α_star k) *
          ∫ o, s_ab o * φ (Z o) j * ψ (Z o) k ∂P₀) =
        ∫ o, s_ab o * a_star (Z o) * b_star (Z o) ∂P₀ := by
      have h1 : ∀ j : J, (∑ k : K, (β_star j * α_star k) *
            ∫ o, s_ab o * φ (Z o) j * ψ (Z o) k ∂P₀) =
          ∫ o, ∑ k : K, (β_star j * α_star k) * (s_ab o * φ (Z o) j * ψ (Z o) k) ∂P₀ := fun j ↦ by
        rw [(integrable_and_integral_finset_sum_fn Finset.univ fun k _ ↦
          (hd.2.2.2.1 P₀ hP₀ _ _ (hφ j) (hψ k)).const_mul _).2]
        exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
      simp_rw [h1]
      rw [← (integrable_and_integral_finset_sum_fn Finset.univ fun j _ ↦
        (integrable_and_integral_finset_sum_fn Finset.univ fun k _ ↦
          (hd.2.2.2.1 P₀ hP₀ _ _ (hφ j) (hψ k)).const_mul _).1).2]
      refine integral_congr_ae (ae_of_all _ fun o ↦ ?_)
      dsimp [a_star, b_star]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h_int2 : (∑ j : J, β_star j * ∫ o, m₁ (fun z ↦ φ z j) o ∂P₀) = ∫ o, m₁ a_star o ∂P₀ := by
      change _ = ∫ o, m₁ (fun z ↦ ∑ j : J, β_star j * φ z j) o ∂P₀
      rw [linearMap_finset_sum_mul, (integrable_and_integral_finset_sum_fn Finset.univ fun j _ ↦
        ((hd.2.2.2.2.1 P₀ hP₀ _ (hφ j)).1).const_mul _).2]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    have h_int3 : (∑ k : K, α_star k * ∫ o, m₂ (fun z ↦ ψ z k) o ∂P₀) = ∫ o, m₂ b_star o ∂P₀ := by
      change _ = ∫ o, m₂ (fun z ↦ ∑ k : K, α_star k * ψ z k) o ∂P₀
      rw [linearMap_finset_sum_mul, (integrable_and_integral_finset_sum_fn Finset.univ fun k _ ↦
        ((hd.2.2.2.2.2 P₀ hP₀ _ (hψ k)).1).const_mul _).2]
      exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    have hi_ab := hd.2.2.2.1 P₀ hP₀ _ _ ha_star hb_star
    have hi_m₁ := (hd.2.2.2.2.1 P₀ hP₀ _ ha_star).1
    have h12 : Integrable (fun o ↦ s_ab o * a_star (Z o) * b_star (Z o) + m₁ a_star o) P₀ :=
      hi_ab.add hi_m₁
    rw [h_int1, h_int2, h_int3, ← integral_add hi_ab hi_m₁,
      ← integral_add h12 (hd.2.2.2.2.2 P₀ hP₀ _ hb_star).1]
    exact integral_mixedBiasScore_eq_of_ae_eq_or hZ.aemeasurable hd hP₀ ha_star hb_star hdr
  exact h_sum.congr (fun n ↦ ae_of_all _ fun ω ↦ h_est_eq n ω) (ae_of_all _ fun _ ↦ h_lim_eq)

/-- General asymptotic doubly robust consistency in probability (`MeasureTheory.TendstoInMeasure`)
of `mixedBiasEstimator` for arbitrary (possibly non-linear) nuisance estimators
$\widehat{a}_n(\omega), \widehat{b}_n(\omega)$ on pairwise independent identically distributed
observations of law $P_0 \in M$: when $s_{ab}$ is bounded, $a^*, b^* \in L^2((P_0)_Z)$ satisfy
$a^* = a_{P_0}$ or $b^* = b_{P_0}$ almost everywhere under $(P_0)_Z$, and
$\widehat{a}_n, \widehat{b}_n$ converge to $a^*, b^*$ in empirical $L^2$ and empirical linear
functionals in probability, the estimator converges in probability to $\chi(P_0)$. -/
theorem tendstoInMeasure_mixedBiasEstimator_general {𝒪 𝒵 Ω : Type*} [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} (hZ : Measurable Z)
    {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a₀ b₀ : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hd : IsMixedBiasDecomposition M Z χ s_ab a₀ b₀ m₁ m₂ 0)
    {P₀ : Measure 𝒪} (hP₀ : P₀ ∈ M) (O_seq : ℕ → Ω → 𝒪)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on O_seq))
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (O_seq i) P₀ μ)
    {C_sab : ℝ} (hs_ab : ∀ o, |s_ab o| ≤ C_sab)
    {a_hat b_hat : ℕ → Ω → 𝒵 → ℝ} {a_star b_star : 𝒵 → ℝ}
    (ha_star : MemLp a_star 2 (P₀.map Z)) (hb_star : MemLp b_star 2 (P₀.map Z))
    (ha_hat : MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
        (fun o ↦ (a_hat n ω (Z o) - a_star (Z o)) ^ 2)) atTop (fun _ ↦ 0))
    (hb_hat : MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
        (fun o ↦ (b_hat n ω (Z o) - b_star (Z o)) ^ 2)) atTop (fun _ ↦ 0))
    (hm₁_hat : MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
        (fun o ↦ m₁ (fun z ↦ a_hat n ω z - a_star z) o)) atTop (fun _ ↦ 0))
    (hm₂_hat : MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
        (fun o ↦ m₂ (fun z ↦ b_hat n ω z - b_star z) o)) atTop (fun _ ↦ 0))
    (hdr : (a_star =ᵐ[P₀.map Z] a₀ P₀) ∨ (b_star =ᵐ[P₀.map Z] b₀ P₀)) :
    MeasureTheory.TendstoInMeasure μ
      (fun n ω ↦ mixedBiasEstimator (fun i : Fin (n + 1) ↦ O_seq i ω) Z s_ab m₁ m₂
        (a_hat n ω) (b_hat n ω))
      atTop (fun _ ↦ χ P₀) := by
  have hP₀_prob : IsProbabilityMeasure P₀ := hd.1.1 hP₀
  have hPZ_prob : IsProbabilityMeasure (P₀.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hs_ab_int : Integrable s_ab P₀ :=
    (hd.2.2.2.1 P₀ hP₀ (fun _ ↦ 1) (fun _ ↦ 1) (memLp_const 1) (memLp_const 1)).congr
      (ae_of_all _ fun o ↦ by simp)
  have hΩ_ne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have huniv : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at huniv; exact zero_ne_one huniv
  obtain ⟨ω₀⟩ := hΩ_ne
  have hC_nonneg : 0 ≤ C_sab := (abs_nonneg _).trans (hs_ab (O_seq 0 ω₀))
  have h_sab_sq_int : ∀ {g : 𝒵 → ℝ}, MemLp g 2 (P₀.map Z) →
      Integrable (fun o ↦ (s_ab o * g (Z o)) ^ 2) P₀ := by
    intro g hg
    have hgZ : MemLp (g ∘ Z) 2 P₀ := hg.comp_of_map hZ.aemeasurable
    have hg_sq : Integrable (fun o ↦ (g (Z o)) ^ 2) P₀ :=
      (hgZ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun o ↦ by simp [Real.norm_eq_abs, sq_abs])
    refine (hg_sq.const_mul (C_sab ^ 2)).mono'
      ((hs_ab_int.aestronglyMeasurable.mul hgZ.aestronglyMeasurable).pow 2)
      (ae_of_all _ fun o ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hC_nonneg]; exact hs_ab o)) (sq_nonneg _)
  let T₀ : ℕ → Ω → ℝ := fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
    (fun o ↦ s_ab o * a_star (Z o) * b_star (Z o) + m₁ a_star o + m₂ b_star o)
  let T₃ : ℕ → Ω → ℝ := fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
    (fun o ↦ (1 : ℝ) * (a_hat n ω (Z o) - a_star (Z o)) * (s_ab o * b_star (Z o)))
  let T₄ : ℕ → Ω → ℝ := fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
    (fun o ↦ (1 : ℝ) * (b_hat n ω (Z o) - b_star (Z o)) * (s_ab o * a_star (Z o)))
  let T₅ : ℕ → Ω → ℝ := fun n ω ↦ MeasureTheory.empiricalMean (fun i : Fin (n + 1) ↦ O_seq i ω)
    (fun o ↦ s_ab o * (a_hat n ω (Z o) - a_star (Z o)) * (b_hat n ω (Z o) - b_star (Z o)))
  have hT₀ : MeasureTheory.TendstoInMeasure μ T₀ atTop (fun _ ↦ χ P₀) := by
    have hf₀_int : Integrable
        (fun o ↦ s_ab o * a_star (Z o) * b_star (Z o) + m₁ a_star o + m₂ b_star o) P₀ :=
      ((hd.2.2.2.1 P₀ hP₀ a_star b_star ha_star hb_star).add
        (hd.2.2.2.2.1 P₀ hP₀ a_star ha_star).1).add
        (hd.2.2.2.2.2 P₀ hP₀ b_star hb_star).1
    exact (integral_mixedBiasScore_eq_of_ae_eq_or hZ.aemeasurable hd hP₀ ha_star hb_star hdr) ▸
      tendstoInMeasure_empiricalMean_of_integrable hindep hlaw hf₀_int
  have hT₃ : MeasureTheory.TendstoInMeasure μ T₃ atTop (fun _ ↦ 0) := by
    have hlim3 := tendstoInMeasure_mul_const_limit ha_hat
      (tendstoInMeasure_empiricalMean_of_integrable hindep hlaw (h_sab_sq_int hb_star))
    rw [zero_mul] at hlim3
    exact tendstoInMeasure_of_sq_le (fun n ω ↦ by
      simpa only [T₃, one_pow, one_mul] using empiricalMean_weighted_mul_sq_le
        (O := fun i : Fin (n + 1) ↦ O_seq i ω) (w := fun _ ↦ (1 : ℝ)) (C := 1)
        (fun _ ↦ by norm_num) (fun o ↦ a_hat n ω (Z o) - a_star (Z o))
        (fun o ↦ s_ab o * b_star (Z o))) hlim3
  have hT₄ : MeasureTheory.TendstoInMeasure μ T₄ atTop (fun _ ↦ 0) := by
    have hlim4 := tendstoInMeasure_mul_const_limit hb_hat
      (tendstoInMeasure_empiricalMean_of_integrable hindep hlaw (h_sab_sq_int ha_star))
    rw [zero_mul] at hlim4
    exact tendstoInMeasure_of_sq_le (fun n ω ↦ by
      simpa only [T₄, one_pow, one_mul] using empiricalMean_weighted_mul_sq_le
        (O := fun i : Fin (n + 1) ↦ O_seq i ω) (w := fun _ ↦ (1 : ℝ)) (C := 1)
        (fun _ ↦ by norm_num) (fun o ↦ b_hat n ω (Z o) - b_star (Z o))
        (fun o ↦ s_ab o * a_star (Z o))) hlim4
  have hT₅ : MeasureTheory.TendstoInMeasure μ T₅ atTop (fun _ ↦ 0) := by
    have hlim5 := tendstoInMeasure_mul_const_limit
      (tendstoInMeasure_const_fn μ (C_sab ^ 2)) (tendstoInMeasure_mul_const_limit ha_hat hb_hat)
    rw [zero_mul, mul_zero] at hlim5
    exact tendstoInMeasure_of_sq_le (fun n ω ↦
      empiricalMean_weighted_mul_sq_le (O := fun i : Fin (n + 1) ↦ O_seq i ω)
        (w := s_ab) (C := C_sab) hs_ab (fun o ↦ a_hat n ω (Z o) - a_star (Z o))
        (fun o ↦ b_hat n ω (Z o) - b_star (Z o))) hlim5
  refine (tendstoInMeasure_add_fn (tendstoInMeasure_add_fn (tendstoInMeasure_add_fn
    (tendstoInMeasure_add_fn (tendstoInMeasure_add_fn hT₀ hm₁_hat) hm₂_hat) hT₃) hT₄) hT₅).congr
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ by dsimp; ring)
  dsimp [T₀, T₃, T₄, T₅]
  rw [mixedBiasEstimator_eq_empiricalMean, ← MeasureTheory.empiricalMean_add,
    ← MeasureTheory.empiricalMean_add, ← MeasureTheory.empiricalMean_add,
    ← MeasureTheory.empiricalMean_add, ← MeasureTheory.empiricalMean_add]
  congr 1; ext o
  have hm₁_sub : m₁ (fun z ↦ a_hat n ω z - a_star z) o = m₁ (a_hat n ω) o - m₁ a_star o := by
    change m₁ (a_hat n ω - a_star) o = m₁ (a_hat n ω) o - m₁ a_star o; rw [map_sub, Pi.sub_apply]
  have hm₂_sub : m₂ (fun z ↦ b_hat n ω z - b_star z) o = m₂ (b_hat n ω) o - m₂ b_star o := by
    change m₂ (b_hat n ω - b_star) o = m₂ (b_hat n ω) o - m₂ b_star o; rw [map_sub, Pi.sub_apply]
  rw [hm₁_sub, hm₂_sub]; ring

end EstimatorsAndConsistency

end Papers.arxiv_2509_22452
