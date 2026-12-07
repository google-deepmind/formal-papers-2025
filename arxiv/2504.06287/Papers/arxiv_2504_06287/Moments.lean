module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.DissociatedArray
public import Papers.arxiv_2504_06287.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# First and Second Moments of the Portfolio Loss

This module establishes the expectation and variance identities for both the single-event
portfolio loss `L₁(n)` and the dynamic total portfolio loss `S(n, t)` via Wald's equations,
together with `L²(P)` integrability of `totalLoss` and the cubic asymptotic variance limit
`sigmaLSq P G n / n ^ 3 → tauSq P G`.

## Main Results

* `Papers.arxiv_2504_06287.tauSq_eq_jointArrayAsympVar`, `tauSq_nonneg`: identification and
  nonnegativity of `tauSq P G`.
* `Papers.arxiv_2504_06287.muL_eq`, `sigmaLSq_eq_variance_sum_sq`,
  `tendsto_sigmaLSq_div_cube`: closed-form mean and variance of the single-event portfolio loss
  and its cubic growth limit.
* `Papers.arxiv_2504_06287.memLp_totalLoss`, `integrable_totalLoss`: `L²(P)` and `L¹(P)`
  integrability of `totalLoss Gₖ N n t`.
* `Papers.arxiv_2504_06287.muS_eq`, `sigmaSSq_eq`, `thm1_a`, `thm1_b`: Wald's first and second
  moment equations for `totalLoss Gₖ N n t` and full moment formulas (`thm1`).

## Source correspondence

Formalizes Theorem 7 (Section 3.1, `Risk-model.tex`) from `arXiv:2504.06287v2`.

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section SingleEventMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `tauSq P G` coincides with `ProbabilityTheory.jointArrayAsympVar P G`. -/
theorem tauSq_eq_jointArrayAsympVar (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) :
    tauSq P G = ProbabilityTheory.jointArrayAsympVar P G := by
  rw [tauSq_def, jointArrayAsympVar_def]

/-- Nonnegativity of the asymptotic cubic variance parameter `tauSq P G` under Assumptions 1
and 2. -/
theorem tauSq_nonneg [IsProbabilityMeasure P] {G : ℕ × ℕ → Ω → ℝ}
    (h1 : Assumption1 P G) (h2 : Assumption2 P G) :
    0 ≤ tauSq P G := by
  rw [tauSq_eq_jointArrayAsympVar]
  exact jointArrayAsympVar_nonneg h1.jointlyExchangeable h2.jointlyDissociated
    h1.measurable h1.memLp

/-- Closed-form formula for the expected single-event portfolio loss `muL P G n` under
Assumption 1. -/
theorem muL_eq [IsProbabilityMeasure P] {G : ℕ × ℕ → Ω → ℝ}
    (h1 : Assumption1 P G) (n : ℕ) :
    muL P G n = (n : ℝ) * (∫ ω, G (0, 0) ω ∂P) +
      (n : ℝ) * ((n : ℝ) - 1) * (∫ ω, G (0, 1) ω ∂P) := by
  have hAEM : ∀ p, AEMeasurable (G p) P := fun p ↦ (h1.measurable p).aemeasurable
  have hint : ∀ p, Integrable (G p) P := fun p ↦ (h1.memLp p).integrable one_le_two
  rw [muL_def, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint (i, j)]
  have hrow : ∀ i ∈ Finset.range n,
      ∫ ω, ∑ j ∈ Finset.range n, G (i, j) ω ∂P =
        (∫ ω, G (0, 0) ω ∂P) + ((n - 1 : ℕ) : ℝ) * (∫ ω, G (0, 1) ω ∂P) := by
    intro i hi
    rw [integral_finsetSum _ fun j _ ↦ hint (i, j),
      ← Finset.add_sum_erase (Finset.range n) _ hi,
      jointlyExchangeable_integral_diag h1.jointlyExchangeable hAEM i]
    have hcongr : ∑ j ∈ (Finset.range n).erase i, ∫ ω, G (i, j) ω ∂P =
        ∑ _j ∈ (Finset.range n).erase i, ∫ ω, G (0, 1) ω ∂P :=
      Finset.sum_congr rfl fun j hj ↦ jointlyExchangeable_integral_offDiag
        h1.jointlyExchangeable hAEM (Finset.mem_erase.mp hj).1.symm
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]; push_cast; ring

/-- Closed-form variance formula for `sigmaLSq P G n` under Assumptions 1 and 2. -/
theorem sigmaLSq_eq_variance_sum_sq [IsProbabilityMeasure P] {G : ℕ × ℕ → Ω → ℝ}
    (h1 : Assumption1 P G) (h2 : Assumption2 P G) (n : ℕ) :
    sigmaLSq P G n =
      (n : ℝ) * Var[G (0, 0); P] +
        (n : ℝ) * ((n : ℝ) - 1) *
          (2 * cov[G (0, 0), G (0, 1); P] + 2 * cov[G (0, 0), G (1, 0); P] +
            Var[G (0, 1); P] + cov[G (0, 1), G (1, 0); P]) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * tauSq P G := by
  rw [sigmaLSq_def, tauSq_eq_jointArrayAsympVar]
  exact jointlyExchangeable_variance_sum_sq_eq h1.jointlyExchangeable h2.jointlyDissociated
    h1.measurable h1.memLp n

/-- Asymptotic cubic growth of the single-event portfolio loss variance:
`sigmaLSq P G n / (n : ℝ) ^ 3 → tauSq P G` as `n → ∞`. -/
theorem tendsto_sigmaLSq_div_cube [IsProbabilityMeasure P] {G : ℕ × ℕ → Ω → ℝ}
    (h1 : Assumption1 P G) (h2 : Assumption2 P G) :
    Tendsto (fun n : ℕ ↦ sigmaLSq P G n / (n : ℝ) ^ 3) atTop (𝓝 (tauSq P G)) := by
  let a : ℝ := Var[G (0, 0); P]
  let b : ℝ := 2 * cov[G (0, 0), G (0, 1); P] + 2 * cov[G (0, 0), G (1, 0); P] +
    Var[G (0, 1); P] + cov[G (0, 1), G (1, 0); P]
  let τ : ℝ := tauSq P G
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      a * ((n : ℝ)⁻¹) ^ 2 + b * ((n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2) +
        τ * (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹))
      atTop (𝓝 (a * (0 : ℝ) ^ 2 + b * (0 - (0 : ℝ) ^ 2) + τ * (1 - 0) * (1 - 2 * 0))) :=
    ((tendsto_const_nhds.mul (hinv.pow 2)).add
      (tendsto_const_nhds.mul (hinv.sub (hinv.pow 2)))).add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)))
  rw [show a * (0 : ℝ) ^ 2 + b * (0 - (0 : ℝ) ^ 2) + τ * (1 - 0) * (1 - 2 * 0) = τ by ring]
    at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sigmaLSq_eq_variance_sum_sq h1 h2 n]
  change a * ((n : ℝ)⁻¹) ^ 2 + b * ((n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2) +
      τ * (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹) =
    ((n : ℝ) * a + (n : ℝ) * ((n : ℝ) - 1) * b +
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * τ) / (n : ℝ) ^ 3
  field_simp

end SingleEventMoments

section WaldEquations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

private lemma nullMeasurableSet_preimage_counting
    (h3 : Assumption3 P N) (t : ℝ≥0) (m : ℕ) :
    NullMeasurableSet (N t ⁻¹' {m}) P := by
  have hpre : (N t ⁻¹' {m} : Set Ω) = (fun ω ↦ (N t ω : ℝ)) ⁻¹' {(m : ℝ)} := by
    ext ω; simp
  rw [hpre]
  exact (h3.memLp t).aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage
    (measurableSet_singleton (m : ℝ))

private lemma pairwise_aedisjoint_preimage_counting (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) :
    Pairwise fun i j ↦ AEDisjoint P (N t ⁻¹' {i}) (N t ⁻¹' {j}) := by
  intro i j hij
  refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj))

omit [MeasurableSpace Ω] in
private lemma iUnion_preimage_counting (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) :
    (⋃ m : ℕ, N t ⁻¹' {m}) = Set.univ := by
  ext ω; simp

private lemma totalLoss_comp_ae_restrict (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ)
    (h3 : Assumption3 P N) (n : ℕ) (t : ℝ≥0) (m : ℕ) (f : ℝ → ℝ) :
    (fun ω ↦ f (totalLoss Gₖ N n t ω)) =ᵐ[P.restrict (N t ⁻¹' {m})]
      fun ω ↦ f (fixedCountTotalLoss Gₖ n m ω) := by
  filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_preimage_counting h3 t m)] with ω hω
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
  rw [totalLoss_eq_fixedCountTotalLoss, hω]

private lemma aestronglyMeasurable_totalLoss
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    AEStronglyMeasurable (totalLoss Gₖ N n t) P := by
  rw [← Measure.restrict_univ (μ := P), ← iUnion_preimage_counting N t,
    aestronglyMeasurable_iUnion_iff]
  intro m
  exact (measurable_fixedCountTotalLoss h4.measurable_copy n m).stronglyMeasurable
    |>.aestronglyMeasurable.congr (totalLoss_comp_ae_restrict Gₖ h3 n t m fun x ↦ x).symm

private lemma setIntegral_comp_eventLoss_eq
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) (m : ℕ) {Φ : (ℕ → ℝ) → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω ↦ Φ (fun k ↦ eventLoss Gₖ n k ω)) P) :
    ∫ ω in N t ⁻¹' {m}, Φ (fun k ↦ eventLoss Gₖ n k ω) ∂P =
      P.real (N t ⁻¹' {m}) * ∫ ω, Φ (fun k ↦ eventLoss Gₖ n k ω) ∂P := by
  let s : Set Ω := N t ⁻¹' {m}
  let Y : Ω → ℝ := fun ω ↦ Φ (fun k ↦ eventLoss Gₖ n k ω)
  have hs_null : NullMeasurableSet s P := nullMeasurableSet_preimage_counting h3 t m
  have hind_mul : s.indicator Y = s.indicator (fun _ ↦ (1 : ℝ)) * Y := by
    ext ω; by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
  have hindep : IndepFun (s.indicator (fun _ ↦ (1 : ℝ))) Y P := by
    have h_eq : s.indicator (fun _ ↦ (1 : ℝ)) =
        (fun k : ℕ ↦ if k = m then (1 : ℝ) else 0) ∘ (fun ω ↦ N t ω) := by
      ext ω; by_cases hω : N t ω = m <;> simp [s, Set.indicator, hω]
    rw [h_eq]
    exact (h4.indepFun_counting_eventLoss n t).comp (measurable_of_countable _) hΦ
  have haes_ind : AEStronglyMeasurable (s.indicator (fun _ ↦ (1 : ℝ))) P := by
    have h_eq : s.indicator (fun _ ↦ (1 : ℝ)) =
        (fun x : ℝ ↦ if x = (m : ℝ) then (1 : ℝ) else 0) ∘ (fun ω ↦ (N t ω : ℝ)) := by
      ext ω; by_cases hω : N t ω = m <;> simp [s, Set.indicator, hω]
    rw [h_eq]
    exact ((Measurable.ite (measurableSet_singleton (m : ℝ)) measurable_const measurable_const)
      |>.comp_aemeasurable (h3.memLp t).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  rw [← integral_indicator₀ hs_null, hind_mul,
    hindep.integral_mul_eq_mul_integral haes_ind hint.aestronglyMeasurable,
    integral_indicator₀ hs_null, setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_totalLoss_eq
    (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) (m : ℕ) :
    ∫ ω in N t ⁻¹' {m}, totalLoss Gₖ N n t ω ∂P =
      P.real (N t ⁻¹' {m}) * ((m : ℝ) * muL P G n) := by
  have := h4.isProbabilityMeasure
  let Φ : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ Finset.range m, x k
  have hΦ : Measurable Φ := Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hY : (fun ω ↦ Φ (fun k ↦ eventLoss Gₖ n k ω)) = fixedCountTotalLoss Gₖ n m :=
    funext fun ω ↦ (fixedCountTotalLoss_eq_sum_eventLoss Gₖ n m ω).symm
  have hint : Integrable (fun ω ↦ Φ (fun k ↦ eventLoss Gₖ n k ω)) P := by
    rw [hY]; exact (h4.memLp_fixedCountTotalLoss h1 n m).integrable one_le_two
  rw [integral_congr_ae (totalLoss_comp_ae_restrict Gₖ h3 n t m fun x ↦ x), ← hY,
    setIntegral_comp_eventLoss_eq h3 h4 n t m hΦ hint, hY,
    h4.integral_fixedCountTotalLoss_eq h1 n m]

private lemma setIntegral_sq_totalLoss_eq
    (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) (m : ℕ) :
    ∫ ω in N t ⁻¹' {m}, totalLoss Gₖ N n t ω ^ 2 ∂P =
      P.real (N t ⁻¹' {m}) *
        ((m : ℝ) * sigmaLSq P G n + (m : ℝ) ^ 2 * (muL P G n) ^ 2) := by
  have := h4.isProbabilityMeasure
  let Φ : (ℕ → ℝ) → ℝ := fun x ↦ (∑ k ∈ Finset.range m, x k) ^ 2
  have hΦ : Measurable Φ := (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).pow_const 2
  have hY : (fun ω ↦ Φ (fun k ↦ eventLoss Gₖ n k ω)) =
      fun ω ↦ fixedCountTotalLoss Gₖ n m ω ^ 2 := by
    ext ω; simp [Φ, fixedCountTotalLoss_eq_sum_eventLoss]
  have hint : Integrable (fun ω ↦ Φ (fun k ↦ eventLoss Gₖ n k ω)) P := by
    rw [hY]; exact (h4.memLp_fixedCountTotalLoss h1 n m).integrable_sq
  have hvar := variance_eq_sub (h4.memLp_fixedCountTotalLoss h1 n m)
  simp only [Pi.pow_apply] at hvar
  rw [h4.integral_fixedCountTotalLoss_eq h1 n m,
    h4.variance_fixedCountTotalLoss_eq h1 n m] at hvar
  have hsq_int : ∫ ω, fixedCountTotalLoss Gₖ n m ω ^ 2 ∂P =
      (m : ℝ) * sigmaLSq P G n + (m : ℝ) ^ 2 * (muL P G n) ^ 2 := by
    linarith [show ((m : ℝ) * muL P G n) ^ 2 = (m : ℝ) ^ 2 * (muL P G n) ^ 2 by ring]
  rw [integral_congr_ae (totalLoss_comp_ae_restrict Gₖ h3 n t m (· ^ 2)), ← hY,
    setIntegral_comp_eventLoss_eq h3 h4 n t m hΦ hint, hY, hsq_int]

private lemma hasSum_setIntegral_counting
    (h3 : Assumption3 P N) (t : ℝ≥0) {f : Ω → ℝ} (hint : Integrable f P) :
    HasSum (fun m : ℕ ↦ ∫ ω in N t ⁻¹' {m}, f ω ∂P) (∫ ω, f ω ∂P) := by
  have hint_on : IntegrableOn f (⋃ m : ℕ, N t ⁻¹' {m}) P := by
    rw [iUnion_preimage_counting, integrableOn_univ]; exact hint
  have hsum := hasSum_integral_iUnion_ae (fun m ↦ nullMeasurableSet_preimage_counting h3 t m)
    (pairwise_aedisjoint_preimage_counting P N t) hint_on
  rwa [iUnion_preimage_counting, Measure.restrict_univ] at hsum

private lemma hasSum_counting_comp
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (t : ℝ≥0)
    (g : ℕ → ℝ) (hint : Integrable (fun ω ↦ g (N t ω)) P) :
    HasSum (fun m : ℕ ↦ P.real (N t ⁻¹' {m}) * g m) (∫ ω, g (N t ω) ∂P) := by
  have := h4.isProbabilityMeasure
  refine (hasSum_setIntegral_counting h3 t hint).congr_fun fun m ↦ ?_
  have hae : (fun ω ↦ g (N t ω)) =ᵐ[P.restrict (N t ⁻¹' {m})] fun _ ↦ g m := by
    filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_preimage_counting h3 t m)] with ω hω
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]

private lemma hasSum_setIntegral_sq_totalLoss
    (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    HasSum (fun m : ℕ ↦ ∫ ω in N t ⁻¹' {m}, totalLoss Gₖ N n t ω ^ 2 ∂P)
      (muN P N t * sigmaLSq P G n + (∫ ω, (N t ω : ℝ) ^ 2 ∂P) * (muL P G n) ^ 2) := by
  have := h4.isProbabilityMeasure
  have hs1 := (hasSum_counting_comp h3 h4 t (fun m : ℕ ↦ (m : ℝ))
    ((h3.memLp t).integrable one_le_two)).mul_right (sigmaLSq P G n)
  have hs2 := (hasSum_counting_comp h3 h4 t (fun m : ℕ ↦ (m : ℝ) ^ 2)
    (h3.integrable_sq t)).mul_right ((muL P G n) ^ 2)
  rw [← muN_def] at hs1
  refine (hs1.add hs2).congr_fun fun m ↦ ?_
  rw [setIntegral_sq_totalLoss_eq h1 h3 h4 n t m]; ring

private lemma integrable_sq_totalLoss
    (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω ↦ totalLoss Gₖ N n t ω ^ 2) P := by
  have := h4.isProbabilityMeasure
  have h_piece : ∀ m : ℕ, IntegrableOn (fun ω ↦ totalLoss Gₖ N n t ω ^ 2) (N t ⁻¹' {m}) P :=
    fun m ↦ ((h4.memLp_fixedCountTotalLoss h1 n m).integrable_sq.integrableOn).congr
      (totalLoss_comp_ae_restrict Gₖ h3 n t m (· ^ 2)).symm
  have h_summ : Summable (fun m : ℕ ↦ ∫ ω in N t ⁻¹' {m}, ‖totalLoss Gₖ N n t ω ^ 2‖ ∂P) := by
    have heq : (fun m : ℕ ↦ ∫ ω in N t ⁻¹' {m}, ‖totalLoss Gₖ N n t ω ^ 2‖ ∂P) =
        fun m : ℕ ↦ ∫ ω in N t ⁻¹' {m}, totalLoss Gₖ N n t ω ^ 2 ∂P :=
      funext fun _ ↦ integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [heq]
    exact (hasSum_setIntegral_sq_totalLoss h1 h3 h4 n t).summable
  have h_iUnion := integrableOn_iUnion_of_summable_integral_norm h_piece h_summ
  rwa [iUnion_preimage_counting, integrableOn_univ] at h_iUnion

/-- Square-integrability of `totalLoss Gₖ N n t` in `L²(P)` under Assumptions 1, 3, and 4. -/
theorem memLp_totalLoss (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    MemLp (totalLoss Gₖ N n t) 2 P :=
  (memLp_two_iff_integrable_sq (aestronglyMeasurable_totalLoss h3 h4 n t)).mpr
    (integrable_sq_totalLoss h1 h3 h4 n t)

/-- Integrability of `totalLoss Gₖ N n t` under Assumptions 1, 3, and 4. -/
theorem integrable_totalLoss (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    Integrable (totalLoss Gₖ N n t) P :=
  have := h4.isProbabilityMeasure
  (memLp_totalLoss h1 h3 h4 n t).integrable one_le_two

/-- Second moment formula for `totalLoss Gₖ N n t` under Assumptions 1, 3, and 4. -/
theorem integral_sq_totalLoss_eq (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, totalLoss Gₖ N n t ω ^ 2 ∂P =
      muN P N t * sigmaLSq P G n + (∫ ω, (N t ω : ℝ) ^ 2 ∂P) * (muL P G n) ^ 2 :=
  (hasSum_setIntegral_counting h3 t (integrable_sq_totalLoss h1 h3 h4 n t)).unique
    (hasSum_setIntegral_sq_totalLoss h1 h3 h4 n t)

/-- Wald's first equation for the expected total portfolio loss `muS P Gₖ N n t`. -/
theorem muS_eq (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    muS P Gₖ N n t = muN P N t * muL P G n := by
  have := h4.isProbabilityMeasure
  have hsum1 := hasSum_setIntegral_counting h3 t (integrable_totalLoss h1 h3 h4 n t)
  rw [← muS_def] at hsum1
  have hsum2 : HasSum (fun m : ℕ ↦ ∫ ω in N t ⁻¹' {m}, totalLoss Gₖ N n t ω ∂P)
      (muN P N t * muL P G n) := by
    have hs := (hasSum_counting_comp h3 h4 t (fun m : ℕ ↦ (m : ℝ))
      ((h3.memLp t).integrable one_le_two)).mul_right (muL P G n)
    rw [← muN_def] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [setIntegral_totalLoss_eq h1 h3 h4 n t m]; ring
  exact hsum1.unique hsum2

/-- Wald's second equation for the variance `sigmaSSq P Gₖ N n t` of the total portfolio loss. -/
theorem sigmaSSq_eq (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) (t : ℝ≥0) :
    sigmaSSq P Gₖ N n t = sigmaNSq P N t * (muL P G n) ^ 2 + muN P N t * sigmaLSq P G n := by
  have := h4.isProbabilityMeasure
  have hvarS := variance_eq_sub (memLp_totalLoss h1 h3 h4 n t)
  have hvarN := variance_eq_sub (h3.memLp t)
  simp only [Pi.pow_apply] at hvarS hvarN
  rw [← sigmaSSq_def, ← muS_def] at hvarS
  rw [← sigmaNSq_def, ← muN_def] at hvarN
  rw [hvarS, integral_sq_totalLoss_eq h1 h3 h4 n t, muS_eq h1 h3 h4 n t, hvarN]
  ring

end WaldEquations

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

/-- Expectation of the total portfolio loss `S(n, t)` and the single-event portfolio loss
`L₁(n)`. -/
theorem thm1_a (h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) :
    muS P Gₖ N n t = muN P N t * muL P G n ∧
      muL P G n = (n : ℝ) * (∫ ω, G (0, 0) ω ∂P) +
        (n : ℝ) * ((n : ℝ) - 1) * (∫ ω, G (0, 1) ω ∂P) :=
  have := h4.isProbabilityMeasure
  ⟨muS_eq h1 h3 h4 n t, muL_eq h1 n⟩

/-- Variance of the total portfolio loss `S(n, t)` and the single-event portfolio loss
`L₁(n)`. -/
theorem thm1_b (h1 : Assumption1 P G) (h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) :
    sigmaSSq P Gₖ N n t = sigmaNSq P N t * (muL P G n) ^ 2 + muN P N t * sigmaLSq P G n ∧
      sigmaLSq P G n =
        (n : ℝ) * Var[G (0, 0); P] +
          (n : ℝ) * ((n : ℝ) - 1) *
            (2 * cov[G (0, 0), G (0, 1); P] + 2 * cov[G (0, 0), G (1, 0); P] +
              Var[G (0, 1); P] + cov[G (0, 1), G (1, 0); P]) +
          (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * tauSq P G :=
  have := h4.isProbabilityMeasure
  ⟨sigmaSSq_eq h1 h3 h4 n t, sigmaLSq_eq_variance_sum_sq h1 h2 n⟩

end Theorem1

end Papers.arxiv_2504_06287
