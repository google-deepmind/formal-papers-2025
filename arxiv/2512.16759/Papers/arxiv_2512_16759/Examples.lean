module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16759.RaoBlackwellEStats
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Examples of Rao-Blackwellized E-Variables and Limitations

This module formalizes the illustrative examples in Section 2 of `arXiv:2512.16759v2`:

- **Bernoulli naive e-variable and strict utility improvement (`ex:bern-naive-eval`,
  `main.tex:110-125`)**: sufficiency of `bernSum` (`isSufficientStatistic_bernSum`), null
  validity and conditional expectation coincidence of `bernNaiveEVar` and `bernRBEVar`, and strict
  expected utility improvement (`erealExpectation_extendConcaveUtility_bernNaiveEVar_lt_bernRBEVar`)
  for every strictly concave utility on `(0, ∞)`.
- **Non-optimality remark (`main.tex:129`)**: `bernRBEVar` is never equal (even `P_{p₁}`-a.s.) to
  the likelihood-ratio GRO e-variable `bernLikelihoodRatio` when `n ≥ 2` and `p₀ ≠ p₁`.
- **Gaussian vs. Cauchy counterexample (`ex:cauchy`, `main.tex:148-156, 168-174`)**: sufficiency of
  `|X|` (`isSufficientStatistic_abs_cauchyEx`), symmetrization formula
  (`nonnegCondExp_abs_cauchyEx_ae_eq`), nonexistence of `E_{Cauchy}[log E]` alongside
  `E_{Cauchy}[log G] = ∞`, and `E_{Cauchy}[log(E / G)] = -∞`
  (`erealExpectation_extendLogUtility_eRatio_cauchy_eq_bot`).

## Main declarations

- `bernSampleMeasure`, `bernSum`, `isSufficientStatistic_bernSum`, `bernPsi`, `bernNaiveEVar`,
  `bernRBEVar`, `lintegral_bernNaiveEVar_eq_one`, `isNullEVariable_bernNaiveEVar`,
  `nonnegCondExp_bernNaiveEVar_ae_eq`, `lintegral_bernRBEVar_eq_one`, `isNullEVariable_bernRBEVar`,
  `erealExpectation_extendConcaveUtility_bernNaiveEVar_lt_bernRBEVar`.
- `bernLikelihoodRatio`, `isGROEVariable_bernLikelihoodRatio`,
  `not_bernRBEVar_ae_eq_bernLikelihoodRatio`, `bernRBEVar_ne_bernLikelihoodRatio`.
- `cauchyExMeasure`, `isSufficientStatistic_abs_cauchyEx`, `nonnegCondExp_abs_cauchyEx_ae_eq`,
  `cauchyNaiveEVar`, `cauchyRBEVar`, `isExtendedEVariable_cauchyNaiveEVar`,
  `cauchyRBEVar_ae_eq_nonnegCondExp`, `isExtendedEVariable_cauchyRBEVar`,
  `not_hasWellDefinedExpectation_extendLogUtility_cauchyNaiveEVar`,
  `hasWellDefinedExpectation_extendLogUtility_cauchyRBEVar`,
  `erealExpectation_extendLogUtility_cauchyRBEVar_eq_top`,
  `eRatio_cauchyNaiveEVar_cauchyRBEVar`, `extendLogUtility_eRatio_cauchy_le`,
  `erealExpectation_extendLogUtility_eRatio_cauchy_eq_bot`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):
Bernoulli strict utility improvement (`ex:bern-naive-eval`, `main.tex:110-125`), non-optimality
remark (`main.tex:129`), and Gaussian vs. Cauchy counterexample (`ex:cauchy`, `main.tex:148-156`
and `main.tex:168-174`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2512_16759

/-! ### 1. Bernoulli Naive E-Variable and Strict Utility Improvement -/

section BernoulliExample

/-- Joint distribution of `n` i.i.d. `Ber(p)` random variables supported on `{0, 1}ⁿ ⊆ ℝⁿ`
(`main.tex:112`). -/
@[nolint defsWithUnderscore]
noncomputable def bernSampleMeasure (n : ℕ) (p : unitInterval) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p

lemma bernSampleMeasure_def (n : ℕ) (p : unitInterval) :
    bernSampleMeasure n p = Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p := by
  unfold bernSampleMeasure; rfl

instance instIsProbabilityMeasureBernSampleMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernSampleMeasure n p) := by
  rw [bernSampleMeasure_def]; infer_instance

/-- Total number of successes `S(x) = ∑ᵢ xᵢ` (`main.tex:115`). -/
@[nolint defsWithUnderscore]
noncomputable def bernSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i

lemma bernSum_def {n : ℕ} (x : Fin n → ℝ) : bernSum x = ∑ i : Fin n, x i := by
  unfold bernSum; rfl

@[fun_prop]
lemma measurable_bernSum {n : ℕ} : Measurable (bernSum (n := n)) := by
  simp_rw [funext (bernSum_def (n := n))]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private lemma coe_toNNReal_eq_ofReal (q : unitInterval) :
    ((unitInterval.toNNReal q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
  rw [← unitInterval.coe_toNNReal q, ENNReal.ofReal_coe_nnreal]

private noncomputable def bernRelDensity1D (p : unitInterval) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if y = 1 then 2 * (p : ℝ) else if y = 0 then 2 * (1 - (p : ℝ)) else 0)

private lemma measurable_bernRelDensity1D (p : unitInterval) :
    Measurable (bernRelDensity1D p) :=
  Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 1) measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const))

private noncomputable def bernHalf : unitInterval := ⟨1 / 2, by norm_num⟩

private lemma bernoulliMeasure_eq_withDensity_half (p : unitInterval) :
    bernoulliMeasure (1 : ℝ) 0 p =
      (bernoulliMeasure (1 : ℝ) 0 bernHalf).withDensity (bernRelDensity1D p) := by
  classical
  ext s hs
  have hm_d := measurable_bernRelDensity1D p
  have hcoe_q : ((unitInterval.toNNReal (σ p) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [coe_toNNReal_eq_ofReal (σ p), unitInterval.coe_symm_eq]
  have hhalf_coe : ((unitInterval.toNNReal bernHalf : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [coe_toNNReal_eq_ofReal bernHalf]; rfl
  have hhalf_sym :
      ((unitInterval.toNNReal (σ bernHalf) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [coe_toNNReal_eq_ofReal (σ bernHalf), unitInterval.coe_symm_eq]; congr 1
    norm_num [bernHalf]
  have hmul2 : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * r) = ENNReal.ofReal r := fun r hr ↦ by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [bernoulliMeasure_apply p hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hm_d.indicator hs), lintegral_dirac' _ (hm_d.indicator hs)]
  simp only [ENNReal.smul_def, smul_eq_mul, hhalf_coe, hhalf_sym]
  by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h0s : (0 : ℝ) ∈ s
  · simp only [h1s, ↓reduceIte, h0s, Set.indicator_of_mem, bernRelDensity1D, zero_ne_one,
      hmul2 _ p.2.1, hmul2 _ (sub_nonneg.mpr p.2.2),
      ← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2), add_sub_cancel, ENNReal.ofReal_one]
  · simp only [h1s, ↓reduceIte, h0s, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, mul_zero, add_zero, bernRelDensity1D, coe_toNNReal_eq_ofReal p]
    exact (hmul2 _ p.2.1).symm
  · simp only [h1s, ↓reduceIte, h0s, Set.indicator_of_notMem, Set.indicator_of_mem,
      not_false_eq_true, mul_zero, zero_add, bernRelDensity1D, hcoe_q, zero_ne_one]
    exact (hmul2 _ (sub_nonneg.mpr p.2.2)).symm
  · simp [h1s, h0s]

private lemma bernSampleMeasure_eq_withDensity_half (n : ℕ) (p : unitInterval) :
    bernSampleMeasure n p = (bernSampleMeasure n bernHalf).withDensity
      (fun x ↦ ENNReal.ofReal (∏ i : Fin n,
        if x i = 1 then 2 * (p : ℝ) else if x i = 0 then 2 * (1 - (p : ℝ)) else 0)) := by
  have hfactor : ∀ x : Fin n → ℝ,
      (∏ i : Fin n, bernRelDensity1D p (x i)) = ENNReal.ofReal (∏ i : Fin n,
        if x i = 1 then 2 * (p : ℝ) else if x i = 0 then 2 * (1 - (p : ℝ)) else 0) := fun x ↦
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by split_ifs <;> linarith [p.2.1, p.2.2]).symm
  have hsf : ∀ _ : Fin n, SigmaFinite
      ((bernoulliMeasure (1 : ℝ) 0 bernHalf).withDensity (bernRelDensity1D p)) := fun _ ↦ by
    rw [← bernoulliMeasure_eq_withDensity_half p]; infer_instance
  have hpi : (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) =
      Measure.pi fun _ : Fin n ↦
        (bernoulliMeasure (1 : ℝ) 0 bernHalf).withDensity (bernRelDensity1D p) :=
    congrArg Measure.pi (funext fun _ ↦ bernoulliMeasure_eq_withDensity_half p)
  rw [bernSampleMeasure_def, bernSampleMeasure_def, hpi,
    @TauCeti.pi_withDensity (Fin n) _ (fun _ ↦ ℝ) _
      (fun _ ↦ bernoulliMeasure (1 : ℝ) 0 bernHalf) _ (fun _ ↦ bernRelDensity1D p)
      (fun _ ↦ measurable_bernRelDensity1D p) hsf]
  congr 1; ext x; exact hfactor x

private lemma prod_bern_eq_pow_sum {n : ℕ} {p : unitInterval}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    (∏ i : Fin n, if x i = 1 then 2 * (p : ℝ)
        else if x i = 0 then 2 * (1 - (p : ℝ)) else 0) =
      (2 : ℝ) ^ n * (p : ℝ) ^ (bernSum x) * (1 - (p : ℝ)) ^ ((n : ℝ) - bernSum x) := by
  set S₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = 1)
  set S₀ : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i ≠ 1)
  have hcard : S₁.card + S₀.card = n := by
    simpa [S₁, S₀, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ x i = 1)
  have hsum : bernSum x = (S₁.card : ℝ) := by
    rw [bernSum_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases hx i with h0 | h1 <;> simp [*]
  have hsub : (n : ℝ) - bernSum x = (S₀.card : ℝ) := by
    have hc : (n : ℝ) = (S₁.card : ℝ) + (S₀.card : ℝ) := by exact_mod_cast hcard.symm
    linarith
  have hprod_split : (∏ i : Fin n, if x i = 1 then 2 * (p : ℝ)
      else if x i = 0 then 2 * (1 - (p : ℝ)) else 0) =
      (∏ _i ∈ S₁, (2 * (p : ℝ))) * ∏ _i ∈ S₀, (2 * (1 - (p : ℝ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ x i = 1)]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
      (Finset.prod_congr rfl fun i hi ↦ by simp [(hx i).resolve_right (Finset.mem_filter.mp hi).2])
  rw [hprod_split, Finset.prod_const, Finset.prod_const, mul_pow, mul_pow, hsub, hsum,
    Real.rpow_natCast, Real.rpow_natCast]
  calc (2 : ℝ) ^ S₁.card * (p : ℝ) ^ S₁.card * ((2 : ℝ) ^ S₀.card * (1 - (p : ℝ)) ^ S₀.card)
      = ((2 : ℝ) ^ S₁.card * (2 : ℝ) ^ S₀.card) *
          (p : ℝ) ^ S₁.card * (1 - (p : ℝ)) ^ S₀.card := by ring
    _ = (2 : ℝ) ^ n * (p : ℝ) ^ S₁.card * (1 - (p : ℝ)) ^ S₀.card := by rw [← pow_add, hcard]

/-- Sufficiency of the sample sum `bernSum` for the i.i.d. Bernoulli family
`{Ber(p)⊗ⁿ : p ∈ (0, 1)}` (`main.tex:115`). -/
theorem isSufficientStatistic_bernSum (n : ℕ) :
    IsSufficientStatistic (bernSampleMeasure n)
      {p : unitInterval | 0 < (p : ℝ) ∧ (p : ℝ) < 1} (bernSum (n := n)) := by
  rw [isSufficientStatistic_iff]
  refine ⟨measurable_bernSum, ?_⟩
  let h : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦ if ∀ i : Fin n, x i = 0 ∨ x i = 1 then 1 else 0
  let g : unitInterval → (Fin n → ℝ) → ℝ≥0∞ := fun p x ↦
    ENNReal.ofReal ((2 : ℝ) ^ n * (p : ℝ) ^ (bernSum x) * (1 - (p : ℝ)) ^ ((n : ℝ) - bernSum x))
  have hms : MeasurableSet {x : Fin n → ℝ | ∀ i : Fin n, x i = 0 ∨ x i = 1} := by
    rw [show {x : Fin n → ℝ | ∀ i : Fin n, x i = 0 ∨ x i = 1} =
        ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' ({0} ∪ {1}) by ext x; simp [or_comm]]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) ((measurableSet_singleton 0).union (measurableSet_singleton 1))
  have hg_meas : ∀ p ∈ {p : unitInterval | 0 < (p : ℝ) ∧ (p : ℝ) < 1},
      Measurable[MeasurableSpace.comap (bernSum (n := n)) inferInstance] (g p) := fun p _ ↦ by
    let g₀ : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal ((2 : ℝ) ^ n * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ ((n : ℝ) - s))
    exact fun s hs ↦ ⟨g₀ ⁻¹' s, (by fun_prop : Measurable g₀) hs, rfl⟩
  refine isSufficientSigmaField_of_factorization measurable_bernSum.comap_le
    (bernSampleMeasure n bernHalf) (fun _ _ ↦ inferInstance) (h := h)
    (Measurable.ite hms measurable_const measurable_const) hg_meas fun p _ ↦ ?_
  rw [bernSampleMeasure_eq_withDensity_half n p]
  congr 1; ext x
  by_cases hx : ∀ i : Fin n, x i = 0 ∨ x i = 1
  · dsimp only [h, g]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn), one_mul, prod_bern_eq_pow_sum hx]
  · have hzero : (∏ i : Fin n,
        if x i = 1 then 2 * (p : ℝ) else if x i = 0 then 2 * (1 - (p : ℝ)) else 0) = 0 := by
      push Not at hx; obtain ⟨i, hi0, hi1⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0, hi1])
    simp [h, hx, hzero]

/-- Cumulant-generating function `ψ(λ) = log(p₀ e^λ + 1 - p₀)` for `Ber(p₀)` (`main.tex:115`). -/
@[nolint defsWithUnderscore]
noncomputable def bernPsi (p₀ : unitInterval) (lam : ℝ) : ℝ :=
  Real.log ((p₀ : ℝ) * Real.exp lam + (1 - (p₀ : ℝ)))

lemma bernPsi_def (p₀ : unitInterval) (lam : ℝ) :
    bernPsi p₀ lam = Real.log ((p₀ : ℝ) * Real.exp lam + (1 - (p₀ : ℝ))) := by
  unfold bernPsi; rfl

private lemma bernPsi_arg_pos (p₀ : unitInterval) (lam : ℝ) :
    0 < (p₀ : ℝ) * Real.exp lam + (1 - (p₀ : ℝ)) := by
  have hexp := Real.exp_pos lam
  rcases p₀.2.1.eq_or_lt with h0 | hpos
  · rw [← h0]; linarith [p₀.2.2]
  · linarith [mul_pos hpos hexp, sub_nonneg.mpr p₀.2.2]

/-- Naive Bernoulli e-variable `E(x) = exp(λ x₀ - ψ(λ))` using only the first coordinate
(`main.tex:115`). -/
@[nolint defsWithUnderscore]
noncomputable def bernNaiveEVar {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (lam * x ⟨0, hn⟩ - bernPsi p₀ lam))

lemma bernNaiveEVar_def {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ) (x : Fin n → ℝ) :
    bernNaiveEVar hn p₀ lam x = ENNReal.ofReal (Real.exp (lam * x ⟨0, hn⟩ - bernPsi p₀ lam)) := by
  unfold bernNaiveEVar; rfl

@[fun_prop]
lemma measurable_bernNaiveEVar {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ) :
    Measurable (bernNaiveEVar hn p₀ lam) := by
  simp_rw [funext (bernNaiveEVar_def hn p₀ lam)]; fun_prop

/-- Rao-Blackwellized Bernoulli e-variable `G(x) = exp(-ψ(λ)) (1 + (e^λ - 1) S(x) / n)`
(`main.tex:116-120`). -/
@[nolint defsWithUnderscore]
noncomputable def bernRBEVar (n : ℕ) (p₀ : unitInterval) (lam : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-bernPsi p₀ lam) * (1 + (Real.exp lam - 1) * (bernSum x / (n : ℝ))))

lemma bernRBEVar_def (n : ℕ) (p₀ : unitInterval) (lam : ℝ) (x : Fin n → ℝ) :
    bernRBEVar n p₀ lam x =
      ENNReal.ofReal (Real.exp (-bernPsi p₀ lam) *
        (1 + (Real.exp lam - 1) * (bernSum x / (n : ℝ)))) := by
  unfold bernRBEVar; rfl

@[fun_prop]
lemma measurable_bernRBEVar (n : ℕ) (p₀ : unitInterval) (lam : ℝ) :
    Measurable (bernRBEVar n p₀ lam) := by
  simp_rw [funext (bernRBEVar_def n p₀ lam)]; fun_prop

private lemma measurable_comap_bernRBEVar (n : ℕ) (p₀ : unitInterval) (lam : ℝ) :
    Measurable[MeasurableSpace.comap (bernSum (n := n)) inferInstance]
      (bernRBEVar n p₀ lam) := by
  let g₀ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (Real.exp (-bernPsi p₀ lam) * (1 + (Real.exp lam - 1) * (s / (n : ℝ))))
  have hcomp : bernRBEVar n p₀ lam = g₀ ∘ bernSum := by ext x; rw [bernRBEVar_def]; rfl
  rw [hcomp]
  exact fun s hs ↦ ⟨g₀ ⁻¹' s, (by fun_prop : Measurable g₀) hs, rfl⟩

/-- Exact unit expectation `E_{p₀}[E] = 1` for the naive Bernoulli e-variable (`main.tex:115`). -/
theorem lintegral_bernNaiveEVar_eq_one {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ) :
    ∫⁻ x, bernNaiveEVar hn p₀ lam x ∂bernSampleMeasure n p₀ = 1 := by
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (lam * y - bernPsi p₀ lam))
  have hf : Measurable f := by fun_prop
  have hcomp : (fun x : Fin n → ℝ ↦ bernNaiveEVar hn p₀ lam x) = fun x ↦ f (x ⟨0, hn⟩) := by
    ext x; rw [bernNaiveEVar_def]
  rw [hcomp, bernSampleMeasure_def]
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p₀) ⟨0, hn⟩
  rw [hmp.lintegral_comp hf, bernoulliMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  have hcoe_q : ((unitInterval.toNNReal (σ p₀) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p₀ : ℝ)) := by
    rw [coe_toNNReal_eq_ofReal (σ p₀), unitInterval.coe_symm_eq]
  simp only [ENNReal.smul_def, smul_eq_mul, coe_toNNReal_eq_ofReal p₀, hcoe_q]
  dsimp only [f]
  rw [← ENNReal.ofReal_mul p₀.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p₀.2.2),
    ← ENNReal.ofReal_add (mul_nonneg p₀.2.1 (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr p₀.2.2) (Real.exp_pos _).le)]
  have hval : (p₀ : ℝ) * Real.exp (lam * 1 - bernPsi p₀ lam) +
      (1 - (p₀ : ℝ)) * Real.exp (lam * 0 - bernPsi p₀ lam) = 1 := by
    rw [mul_one, mul_zero, zero_sub, sub_eq_add_neg, Real.exp_add, bernPsi_def,
      Real.exp_neg, Real.exp_log (bernPsi_arg_pos p₀ lam)]
    have hpos := (bernPsi_arg_pos p₀ lam).ne'; field_simp
  rw [hval, ENNReal.ofReal_one]

/-- Null validity of `bernNaiveEVar` under `{p₀}` (`main.tex:115`). -/
theorem isNullEVariable_bernNaiveEVar {n : ℕ} (hn : 0 < n) {p₀ : unitInterval}
    (hp₀ : 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1) (lam : ℝ) :
    IsNullEVariable (bernSampleMeasure n) {p₀} (bernNaiveEVar hn p₀ lam) := by
  rw [isNullEVariable_iff]; rintro p hp
  rw [Set.mem_singleton_iff] at hp; subst hp; rw [isExtendedEVariable_iff]
  exact ⟨measurable_bernNaiveEVar hn p lam, (lintegral_bernNaiveEVar_eq_one hn p lam).le⟩

private lemma bernSampleMeasure_ae_zero_or_one (n : ℕ) (p : unitInterval) :
    ∀ᵐ x ∂bernSampleMeasure n p, ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  rw [ae_all_iff]; intro i
  have hmp : MeasurePreserving (Function.eval i) (bernSampleMeasure n p)
      (bernoulliMeasure (1 : ℝ) 0 p) := by
    rw [bernSampleMeasure_def]; exact measurePreserving_eval _ i
  have h1D : ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 p, y = 0 ∨ y = 1 := by
    rw [ae_iff, show {y : ℝ | ¬(y = 0 ∨ y = 1)} = ({0, 1} : Set ℝ)ᶜ by ext y; simp]
    have hm : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
    exact bernoulliMeasure_apply_of_notMem_of_notMem p hm (by simp) (by simp)
  exact hmp.quasiMeasurePreserving.ae h1D

private lemma sum_exp_bern_eq_real {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    (∑ i : Fin n, Real.exp (lam * x i - bernPsi p₀ lam)) =
      (n : ℝ) * (Real.exp (-bernPsi p₀ lam) *
        (1 + (Real.exp lam - 1) * (bernSum x / (n : ℝ)))) := by
  have hterm : ∀ i : Fin n, Real.exp (lam * x i - bernPsi p₀ lam) =
      Real.exp (-bernPsi p₀ lam) * (1 + (Real.exp lam - 1) * x i) := fun i ↦ by
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1, sub_eq_add_neg, Real.exp_add, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← bernSum_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

private lemma bernSampleMeasure_swap_mp {n : ℕ} (p : unitInterval) (i j : Fin n) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Equiv.swap i j))
      (bernSampleMeasure n p) (bernSampleMeasure n p) := by
  rw [bernSampleMeasure_def]
  exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p)
    (Equiv.swap i j)

/-- Explicit formula for the conditional expectation `E_p[E | S]` of the naive Bernoulli
e-variable (`main.tex:115-120`). -/
theorem nonnegCondExp_bernNaiveEVar_ae_eq {n : ℕ} (hn : 0 < n) (p₀ p : unitInterval) (lam : ℝ) :
    bernRBEVar n p₀ lam =ᵐ[bernSampleMeasure n p]
      nonnegCondExp (MeasurableSpace.comap (bernSum (n := n)) inferInstance)
        (bernSampleMeasure n p) (bernNaiveEVar hn p₀ lam) := by
  have hm : MeasurableSpace.comap (bernSum (n := n)) inferInstance ≤ MeasurableSpace.pi :=
    (measurable_bernSum (n := n)).comap_le
  refine nonnegCondExp_ae_eq_of_lintegral_eq (P := bernSampleMeasure n p) hm
    (measurable_comap_bernRBEVar n p₀ lam)
    (measurable_nonnegCondExp (MeasurableSpace.comap (bernSum (n := n)) inferInstance) _ _)
    fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm (measurable_bernNaiveEVar hn p₀ lam) hs]
  obtain ⟨B, hB, rfl⟩ := hs
  have hB_meas : MeasurableSet (bernSum (n := n) ⁻¹' B) := hm _ ⟨B, hB, rfl⟩
  have hcoord : ∀ i : Fin n,
      ∫⁻ x in bernSum ⁻¹' B, bernNaiveEVar hn p₀ lam x ∂bernSampleMeasure n p =
        ∫⁻ x in bernSum ⁻¹' B, ENNReal.ofReal (Real.exp (lam * x i - bernPsi p₀ lam))
          ∂bernSampleMeasure n p := fun i ↦ by
    let τ : Fin n ≃ Fin n := Equiv.swap i ⟨0, hn⟩
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ
    have hsum_e : ∀ x : Fin n → ℝ, bernSum (e x) = bernSum x := fun x ↦ by
      rw [bernSum_def, bernSum_def, ← τ.sum_comp]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have hpre : e ⁻¹' (bernSum ⁻¹' B) = bernSum ⁻¹' B := by ext x; simp [hsum_e]
    have he0 : ∀ x : Fin n → ℝ, (e x) ⟨0, hn⟩ = x i := fun x ↦ by
      simpa [τ, Equiv.swap_apply_left] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) τ x i
    calc ∫⁻ x in bernSum ⁻¹' B, bernNaiveEVar hn p₀ lam x ∂bernSampleMeasure n p
        = ∫⁻ x in e ⁻¹' (bernSum ⁻¹' B), bernNaiveEVar hn p₀ lam (e x) ∂bernSampleMeasure n p :=
          ((bernSampleMeasure_swap_mp p i ⟨0, hn⟩).setLIntegral_comp_preimage_emb
            e.measurableEmbedding _ _).symm
      _ = ∫⁻ x in bernSum ⁻¹' B, ENNReal.ofReal (Real.exp (lam * x i - bernPsi p₀ lam))
            ∂bernSampleMeasure n p := by
          rw [hpre]; exact setLIntegral_congr_fun hB_meas fun x _ ↦ by rw [bernNaiveEVar_def, he0]
  have hsum_int : (n : ℝ≥0∞) *
      ∫⁻ x in bernSum ⁻¹' B, bernNaiveEVar hn p₀ lam x ∂bernSampleMeasure n p =
      (n : ℝ≥0∞) * ∫⁻ x in bernSum ⁻¹' B, bernRBEVar n p₀ lam x ∂bernSampleMeasure n p := by
    calc (n : ℝ≥0∞) * ∫⁻ x in bernSum ⁻¹' B, bernNaiveEVar hn p₀ lam x ∂bernSampleMeasure n p
        = ∑ i : Fin n, ∫⁻ x in bernSum ⁻¹' B,
            ENNReal.ofReal (Real.exp (lam * x i - bernPsi p₀ lam)) ∂bernSampleMeasure n p := by
          rw [← Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ∫⁻ x in bernSum ⁻¹' B,
            ∑ i : Fin n, ENNReal.ofReal (Real.exp (lam * x i - bernPsi p₀ lam))
            ∂bernSampleMeasure n p := by rw [← lintegral_finsetSum]; intro i _; fun_prop
      _ = ∫⁻ x in bernSum ⁻¹' B, (n : ℝ≥0∞) * bernRBEVar n p₀ lam x ∂bernSampleMeasure n p := by
          refine setLIntegral_congr_fun_ae hB_meas ?_
          filter_upwards [bernSampleMeasure_ae_zero_or_one n p] with x hx _
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (Real.exp_pos _).le,
            sum_exp_bern_eq_real hn p₀ lam hx, ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ENNReal.ofReal_natCast, bernRBEVar_def]
      _ = (n : ℝ≥0∞) * ∫⁻ x in bernSum ⁻¹' B, bernRBEVar n p₀ lam x ∂bernSampleMeasure n p :=
          lintegral_const_mul _ (measurable_bernRBEVar n p₀ lam)
  exact ((ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hn.ne')
    (ENNReal.natCast_ne_top n)).mp hsum_int).symm

/-- Exact unit expectation `E_{p₀}[G] = 1` for the Rao-Blackwellized Bernoulli e-variable
(`main.tex:122`). -/
theorem lintegral_bernRBEVar_eq_one {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ) :
    ∫⁻ x, bernRBEVar n p₀ lam x ∂bernSampleMeasure n p₀ = 1 := by
  rw [lintegral_congr_ae (nonnegCondExp_bernNaiveEVar_ae_eq hn p₀ p₀ lam),
    lintegral_nonnegCondExp (measurable_bernSum (n := n)).comap_le
      (measurable_bernNaiveEVar hn p₀ lam)]
  exact lintegral_bernNaiveEVar_eq_one hn p₀ lam

/-- Null validity of `bernRBEVar` under `{p₀}` (`main.tex:122`). -/
theorem isNullEVariable_bernRBEVar {n : ℕ} (hn : 0 < n) {p₀ : unitInterval}
    (hp₀ : 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1) (lam : ℝ) :
    IsNullEVariable (bernSampleMeasure n) {p₀} (bernRBEVar n p₀ lam) := by
  rw [isNullEVariable_iff]; rintro p hp
  rw [Set.mem_singleton_iff] at hp; subst hp; rw [isExtendedEVariable_iff]
  exact ⟨measurable_bernRBEVar n p lam, (lintegral_bernRBEVar_eq_one hn p lam).le⟩

private lemma bernSampleMeasure_singleton_pos {n : ℕ} {p : unitInterval}
    (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1) {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    0 < bernSampleMeasure n p {x} := by
  have hpi : ({x} : Set (Fin n → ℝ)) = Set.pi Set.univ fun i : Fin n ↦ ({x i} : Set ℝ) := by
    ext y; simp [funext_iff]
  rw [bernSampleMeasure_def, hpi, Measure.pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  have h1 : (1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) := Set.mem_singleton _
  have h0 : (0 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := Set.mem_singleton _
  rcases hx i with hxi | hxi
  · rw [hxi, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by norm_num) h0,
      coe_toNNReal_eq_ofReal, unitInterval.coe_symm_eq]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).ne'
  · rw [hxi, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) h1 (by norm_num),
      coe_toNNReal_eq_ofReal]
    exact (ENNReal.ofReal_pos.mpr hp.1).ne'

private lemma bernRBReal_pos {n : ℕ} (hn : 0 < n) (p₀ : unitInterval) (lam : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    0 < Real.exp (-bernPsi p₀ lam) * (1 + (Real.exp lam - 1) * (bernSum x / (n : ℝ))) := by
  have hsum_nn : 0 ≤ bernSum x := by
    rw [bernSum_def]; exact Finset.sum_nonneg fun i _ ↦ by rcases hx i with h0 | h1 <;> simp [*]
  have hsum_le : bernSum x ≤ (n : ℝ) := by
    calc bernSum x = ∑ i : Fin n, x i := bernSum_def x
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by rcases hx i with h0 | h1 <;> simp [*]
      _ = (n : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht0 : 0 ≤ bernSum x / (n : ℝ) := div_nonneg hsum_nn hn_pos.le
  have ht1 : bernSum x / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hsum_le
  rw [show 1 + (Real.exp lam - 1) * (bernSum x / (n : ℝ)) =
      (1 - bernSum x / (n : ℝ)) * 1 + (bernSum x / (n : ℝ)) * Real.exp lam by ring]
  rcases ht0.eq_or_lt with h | h
  · rw [← h]; exact mul_pos (Real.exp_pos _) (by norm_num)
  · exact mul_pos (Real.exp_pos _)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) zero_le_one)
        (mul_pos h (Real.exp_pos lam)))

private lemma hasWellDefinedExpectation_of_ae_coe_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → EReal} {u : Ω → ℝ} (hu : Integrable u P)
    (hY : ∀ᵐ ω ∂P, Y ω = (u ω : EReal)) : HasWellDefinedExpectation P Y := by
  rw [hasWellDefinedExpectation_iff]; left
  have hpos_eq : ∫⁻ ω, erealPosPart (Y ω) ∂P = ENNReal.ofReal (∫ ω, max (u ω) 0 ∂P) := by
    rw [lintegral_congr_ae (hY.mono fun ω hω ↦ by rw [hω, erealPosPart_coe])]
    rw [show (fun ω ↦ ENNReal.ofReal (u ω)) = fun ω ↦ ENNReal.ofReal (max (u ω) 0) from
      funext fun ω ↦ by simp]
    exact (ofReal_integral_eq_lintegral_ofReal hu.pos_part
      (Eventually.of_forall fun ω ↦ le_max_right _ _)).symm
  rw [hpos_eq]; exact ENNReal.ofReal_lt_top

/-- Strict expected concave utility improvement `E_p[f(E)] < E_p[f(G)]` for any strictly
concave utility `f` on `(0, ∞)` when `n ≥ 2`, `p ∈ (0, 1)`, and `λ ≠ 0` (`main.tex:122-124`). -/
theorem erealExpectation_extendConcaveUtility_bernNaiveEVar_lt_bernRBEVar
    {n : ℕ} (hn : 2 ≤ n) (p₀ p : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    {lam : ℝ} (hlam : lam ≠ 0) {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Ioi 0) f) :
    HasWellDefinedExpectation (bernSampleMeasure n p)
      (fun x ↦ extendConcaveUtility f (bernNaiveEVar (by omega) p₀ lam x)) ∧
    HasWellDefinedExpectation (bernSampleMeasure n p)
      (fun x ↦ extendConcaveUtility f (bernRBEVar n p₀ lam x)) ∧
    erealExpectation (bernSampleMeasure n p)
      (fun x ↦ extendConcaveUtility f (bernNaiveEVar (by omega) p₀ lam x)) <
    erealExpectation (bernSampleMeasure n p)
      (fun x ↦ extendConcaveUtility f (bernRBEVar n p₀ lam x)) := by
  have hn0 : 0 < n := by omega
  let P := bernSampleMeasure n p
  let S₀₁ : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i : Fin n, x i = 0 ∨ x i = 1}
  have hS₀₁_meas : MeasurableSet S₀₁ := by
    rw [show S₀₁ = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' ({0} ∪ {1}) by
      ext x; simp [S₀₁, or_comm]]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) ((measurableSet_singleton 0).union (measurableSet_singleton 1))
  let Er : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ Real.exp (lam * x i - bernPsi p₀ lam)
  let Gr : (Fin n → ℝ) → ℝ := fun x ↦
    Real.exp (-bernPsi p₀ lam) * (1 + (Real.exp lam - 1) * (bernSum x / (n : ℝ)))
  let a := min (Real.exp (-bernPsi p₀ lam)) (Real.exp (lam - bernPsi p₀ lam))
  let b := max (Real.exp (-bernPsi p₀ lam)) (Real.exp (lam - bernPsi p₀ lam))
  have ha_pos : 0 < a := lt_min (Real.exp_pos _) (Real.exp_pos _)
  let g_clip : ℝ → ℝ := fun t ↦ f (max a (min t b))
  have hf_cont : ContinuousOn f (Ioi 0) := hf.concaveOn.continuousOn isOpen_Ioi
  have hclip_mem : ∀ t : ℝ, max a (min t b) ∈ Icc a b := fun t ↦
    ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩
  have hclip_eq : ∀ {t : ℝ}, t ∈ Icc a b → g_clip t = f t := fun ht ↦ by
    dsimp [g_clip]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hclip_cont : Continuous g_clip :=
    hf_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ lt_of_lt_of_le ha_pos (hclip_mem t).1
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hf_cont.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1)).isBounded.exists_norm_le
  have hg_clip_bd : ∀ t : ℝ, ‖g_clip t‖ ≤ max M 0 := fun t ↦
    (hM _ ⟨_, hclip_mem t, rfl⟩).trans (le_max_left M 0)
  let uE : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ if x ∈ S₀₁ then g_clip (Er i x) else 0
  let uG : (Fin n → ℝ) → ℝ := fun x ↦ if x ∈ S₀₁ then g_clip (Gr x) else 0
  have hclip_int : ∀ {φ : (Fin n → ℝ) → ℝ}, Measurable φ →
      Integrable (fun x ↦ if x ∈ S₀₁ then g_clip (φ x) else 0) P := fun hφ ↦
    (integrable_const (max M 0)).mono'
      (Measurable.ite hS₀₁_meas
        (hclip_cont.measurable.comp hφ) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by split_ifs; exacts [hg_clip_bd _, by simp])
  have huE_int : ∀ i, Integrable (uE i) P := fun i ↦ hclip_int (by fun_prop)
  have huG_int : Integrable uG P := hclip_int (by fun_prop)
  have hEr_range : ∀ {x}, x ∈ S₀₁ → ∀ i : Fin n, Er i x ∈ Icc a b := fun {x} hx i ↦ by
    rcases hx i with h0 | h1
    · rw [show Er i x = Real.exp (-bernPsi p₀ lam) by simp [Er, h0]]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [show Er i x = Real.exp (lam - bernPsi p₀ lam) by simp [Er, h1]]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hsum_inv : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0.ne')]
  have hGr_avg : ∀ {x}, x ∈ S₀₁ → Gr x = ∑ i : Fin n, (n : ℝ)⁻¹ * Er i x := fun {x} hx ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    dsimp [Gr, Er]; rw [← Finset.mul_sum, sum_exp_bern_eq_real hn0 p₀ lam hx]; field_simp
  have hGr_range : ∀ {x}, x ∈ S₀₁ → Gr x ∈ Icc a b := fun {x} hx ↦ by
    rw [hGr_avg hx]
    have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    refine ⟨(by rw [← one_mul a, ← hsum_inv, Finset.sum_mul]
                exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hEr_range hx i).1 hnn),
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hEr_range hx i).2 hnn).trans_eq
        (by rw [← Finset.sum_mul, hsum_inv, one_mul])⟩
  have huE_eq : ∀ {x}, x ∈ S₀₁ → ∀ i : Fin n, uE i x = f (Er i x) := fun hx i ↦ by
    dsimp [uE]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hclip_eq (hEr_range hx i)]
  have huG_eq : ∀ {x}, x ∈ S₀₁ → uG x = f (Gr x) := fun hx ↦ by
    dsimp [uG]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hclip_eq (hGr_range hx)]
  have hae_S₀₁ : ∀ᵐ x ∂P, x ∈ S₀₁ := bernSampleMeasure_ae_zero_or_one n p
  have hE_ae : (fun x ↦ extendConcaveUtility f (bernNaiveEVar hn0 p₀ lam x)) =ᵐ[P]
      fun x ↦ (uE ⟨0, hn0⟩ x : EReal) := hae_S₀₁.mono fun x hx ↦ by
    dsimp only; rw [bernNaiveEVar_def, extendConcaveUtility_ofReal (Real.exp_pos _), huE_eq hx _]
  have hG_ae : (fun x ↦ extendConcaveUtility f (bernRBEVar n p₀ lam x)) =ᵐ[P]
      fun x ↦ (uG x : EReal) := hae_S₀₁.mono fun x hx ↦ by
    dsimp only; rw [bernRBEVar_def, extendConcaveUtility_ofReal (bernRBReal_pos hn0 p₀ lam hx),
      huG_eq hx]
  refine ⟨hasWellDefinedExpectation_of_ae_coe_integrable (huE_int ⟨0, hn0⟩) hE_ae,
    hasWellDefinedExpectation_of_ae_coe_integrable huG_int hG_ae, ?_⟩
  rw [erealExpectation_eq_coe_integral (huE_int ⟨0, hn0⟩) hE_ae,
    erealExpectation_eq_coe_integral huG_int hG_ae, EReal.coe_lt_coe_iff]
  have hint_swap : ∀ i : Fin n, ∫ x, uE i x ∂P = ∫ x, uE ⟨0, hn0⟩ x ∂P := fun i ↦ by
    let τ : Fin n ≃ Fin n := Equiv.swap i ⟨0, hn0⟩
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ
    have he_apply : ∀ x (j : Fin n), (e x) j = x (τ.symm j) := fun x j ↦ by
      conv_lhs => rw [← τ.apply_symm_apply j]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) τ x (τ.symm j)
    have hcomp : ∀ x : Fin n → ℝ, uE ⟨0, hn0⟩ (e x) = uE i x := fun x ↦ by
      have hS_iff : e x ∈ S₀₁ ↔ x ∈ S₀₁ :=
        ⟨fun h j ↦ by simpa [e, MeasurableEquiv.piCongrLeft_apply_apply] using h (τ j),
          fun h j ↦ by rw [he_apply]; exact h (τ.symm j)⟩
      have he0 : (e x) ⟨0, hn0⟩ = x i := by
        simpa [τ, Equiv.swap_apply_left] using
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) τ x i
      by_cases hx : x ∈ S₀₁
      · rw [huE_eq (hS_iff.mpr hx) ⟨0, hn0⟩, huE_eq hx i]; simp [Er, he0]
      · dsimp [uE]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hS_iff.mp h) hx),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    calc ∫ x, uE i x ∂P = ∫ x, uE ⟨0, hn0⟩ (e x) ∂P := by simp_rw [hcomp]
      _ = ∫ x, uE ⟨0, hn0⟩ x ∂P := (bernSampleMeasure_swap_mp p i ⟨0, hn0⟩).integral_comp' _
  let avgE : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * uE i x
  have havgE_int : Integrable avgE P := integrable_finsetSum _ fun i _ ↦ (huE_int i).const_mul _
  have havgE_eq : ∫ x, uE ⟨0, hn0⟩ x ∂P = ∫ x, avgE x ∂P := by
    rw [show ∫ x, avgE x ∂P = ∑ i : Fin n, (n : ℝ)⁻¹ * ∫ x, uE i x ∂P by
      dsimp [avgE]; rw [integral_finsetSum _ fun i _ ↦ (huE_int i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _]
    simp_rw [hint_swap]; rw [← Finset.sum_mul, hsum_inv, one_mul]
  rw [havgE_eq]
  have hle_all : ∀ x : Fin n → ℝ, avgE x ≤ uG x := fun x ↦ by
    by_cases hx : x ∈ S₀₁
    · dsimp [avgE]; simp_rw [huE_eq hx]; rw [huG_eq hx, hGr_avg hx]
      simpa only [smul_eq_mul] using hf.concaveOn.le_map_sum (t := Finset.univ)
        (w := fun _ ↦ (n : ℝ)⁻¹) (p := fun i ↦ Er i x)
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_inv
        (fun i _ ↦ mem_Ioi.mpr (Real.exp_pos _))
    · simp [avgE, uE, uG, hx]
  let x₀ : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  have hx₀ : x₀ ∈ S₀₁ := fun i ↦ by dsimp [x₀]; split_ifs <;> simp
  have hlt_x₀ : avgE x₀ < uG x₀ := by
    dsimp [avgE]; simp_rw [huE_eq hx₀]; rw [huG_eq hx₀, hGr_avg hx₀]
    have hdiff : Er ⟨0, hn0⟩ x₀ ≠ Er ⟨1, by omega⟩ x₀ := by
      dsimp [Er]; simp only [x₀, ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero]
      exact Real.exp_injective.ne fun h ↦ hlam (by linarith)
    simpa only [smul_eq_mul] using hf.lt_map_sum (t := Finset.univ) (w := fun _ ↦ (n : ℝ)⁻¹)
      (p := fun i ↦ Er i x₀) (fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hn0)) hsum_inv
      (fun i _ ↦ mem_Ioi.mpr (Real.exp_pos _))
      ⟨⟨0, hn0⟩, Finset.mem_univ _, ⟨1, by omega⟩, Finset.mem_univ _, hdiff⟩
  let d : (Fin n → ℝ) → ℝ := fun x ↦ uG x - avgE x
  have hd_int : Integrable d P := huG_int.sub havgE_int
  have hsplit := integral_add_compl (measurableSet_singleton x₀) hd_int
  have hcompl_nn : 0 ≤ ∫ x in ({x₀} : Set (Fin n → ℝ))ᶜ, d x ∂P :=
    setIntegral_nonneg (measurableSet_singleton x₀).compl fun x _ ↦ sub_nonneg.mpr (hle_all x)
  have hsing_pos : 0 < ∫ x in ({x₀} : Set (Fin n → ℝ)), d x ∂P := by
    have hmass_pos : 0 < (P {x₀}).toReal :=
      ENNReal.toReal_pos (bernSampleMeasure_singleton_pos hp hx₀).ne' (measure_lt_top P {x₀}).ne
    change 0 < ∫ x, d x ∂(P.restrict {x₀})
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]
    exact mul_pos hmass_pos (sub_pos.mpr hlt_x₀)
  have hsub : ∫ x, d x ∂P = ∫ x, uG x ∂P - ∫ x, avgE x ∂P := integral_sub huG_int havgE_int
  linarith

/-- Likelihood-ratio GRO e-variable `Lₙ(x) = ∏ᵢ p₁(xᵢ) / p₀(xᵢ)` for `Ber(p₁)` vs. `Ber(p₀)`
(`main.tex:129`). -/
@[nolint defsWithUnderscore]
noncomputable def bernLikelihoodRatio (n : ℕ) (p₀ p₁ : unitInterval) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin n,
    if x i = 1 then (p₁ : ℝ) / (p₀ : ℝ)
    else if x i = 0 then (1 - (p₁ : ℝ)) / (1 - (p₀ : ℝ)) else 0)

lemma bernLikelihoodRatio_def (n : ℕ) (p₀ p₁ : unitInterval) (x : Fin n → ℝ) :
    bernLikelihoodRatio n p₀ p₁ x = ENNReal.ofReal (∏ i : Fin n,
      if x i = 1 then (p₁ : ℝ) / (p₀ : ℝ)
      else if x i = 0 then (1 - (p₁ : ℝ)) / (1 - (p₀ : ℝ)) else 0) := by
  unfold bernLikelihoodRatio; rfl

@[fun_prop]
lemma measurable_bernLikelihoodRatio (n : ℕ) (p₀ p₁ : unitInterval) :
    Measurable (bernLikelihoodRatio n p₀ p₁) := by
  simp_rw [funext (bernLikelihoodRatio_def n p₀ p₁)]
  refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ ↦ ?_)
  exact Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton 1)) measurable_const
    (Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton 0))
      measurable_const measurable_const)

private lemma prod_bernLR_indicator {n : ℕ} (s : Finset (Fin n)) (r₁ r₀ : ℝ) :
    (∏ i : Fin n, if (if i ∈ s then (1 : ℝ) else 0) = 1 then r₁
      else if (if i ∈ s then (1 : ℝ) else 0) = 0 then r₀ else 0) =
      r₁ ^ s.card * r₀ ^ (n - s.card) := by
  have hterm : ∀ i : Fin n,
      (if (if i ∈ s then (1 : ℝ) else 0) = 1 then r₁
        else if (if i ∈ s then (1 : ℝ) else 0) = 0 then r₀ else 0) =
        if i ∈ s then r₁ else r₀ := fun i ↦ by by_cases hi : i ∈ s <;> simp [hi]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ s) = s := by ext i; simp
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i ∉ s)).card = n - s.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ i ∈ s)
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hsum; omega
  simp_rw [hterm, Finset.prod_ite, hfilt, Finset.prod_const, hcard]

/-- For `n ≥ 2` and `p₀ ≠ p₁`, `bernRBEVar` is not even `P_{p₁}`-almost surely equal to the
likelihood-ratio e-variable `bernLikelihoodRatio` for any `λ : ℝ` (`main.tex:129`). -/
theorem not_bernRBEVar_ae_eq_bernLikelihoodRatio {n : ℕ} (hn : 2 ≤ n)
    {p₀ p₁ : unitInterval} (hp₀ : 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1)
    (hp₁ : 0 < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1) (hne : (p₀ : ℝ) ≠ (p₁ : ℝ)) (lam : ℝ) :
    ¬ (bernRBEVar n p₀ lam =ᵐ[bernSampleMeasure n p₁] bernLikelihoodRatio n p₀ p₁) := by
  intro hae
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let ind : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then 1 else 0
  have hind01 : ∀ s : Finset (Fin n), ∀ i : Fin n, ind s i = 0 ∨ ind s i = 1 :=
    fun s i ↦ by dsimp [ind]; split_ifs <;> simp
  have hsum_ind : ∀ s : Finset (Fin n), bernSum (ind s) = (s.card : ℝ) := fun s ↦ by
    simp [bernSum_def, ind]
  let r₁ : ℝ := (p₁ : ℝ) / (p₀ : ℝ)
  let r₀ : ℝ := (1 - (p₁ : ℝ)) / (1 - (p₀ : ℝ))
  have hr₀_pos : 0 < r₀ := div_pos (sub_pos.mpr hp₁.2) (sub_pos.mpr hp₀.2)
  have hr₁_pos : 0 < r₁ := div_pos hp₁.1 hp₀.1
  have hr_ne : r₁ ≠ r₀ := fun h ↦ hne (by
    have hq₀ : (1 - (p₀ : ℝ)) ≠ 0 := (sub_pos.mpr hp₀.2).ne'
    have hp₀_ne : (p₀ : ℝ) ≠ 0 := hp₀.1.ne'
    dsimp [r₁, r₀] at h; field_simp at h; linarith)
  let Gr : ℝ → ℝ := fun s ↦
    Real.exp (-bernPsi p₀ lam) * (1 + (Real.exp lam - 1) * (s / (n : ℝ)))
  have hEq : ∀ s : Finset (Fin n), Gr (s.card : ℝ) = r₁ ^ s.card * r₀ ^ (n - s.card) := fun s ↦ by
    have hxy : bernRBEVar n p₀ lam (ind s) = bernLikelihoodRatio n p₀ p₁ (ind s) := by
      by_contra hne_xy
      exact (bernSampleMeasure_singleton_pos hp₁ (hind01 s)).ne'
        (measure_mono_null (Set.singleton_subset_iff.mpr hne_xy) hae)
    have hG : (bernRBEVar n p₀ lam (ind s)).toReal = Gr (s.card : ℝ) := by
      rw [bernRBEVar_def, ENNReal.toReal_ofReal (bernRBReal_pos hn0 p₀ lam (hind01 s)).le,
        hsum_ind s]
    have hL : (bernLikelihoodRatio n p₀ p₁ (ind s)).toReal = r₁ ^ s.card * r₀ ^ (n - s.card) := by
      rw [bernLikelihoodRatio_def, prod_bernLR_indicator s r₁ r₀,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr₁_pos.le _) (pow_nonneg hr₀_pos.le _))]
    rw [← hG, hxy, hL]
  have e0 := hEq ∅; have e1 := hEq {i₀}; have e2 := hEq {i₀, i₁}
  simp only [Finset.card_empty, Nat.cast_zero, pow_zero, one_mul, Nat.sub_zero,
    Finset.card_singleton, Nat.cast_one, pow_one, Finset.card_pair hi01, Nat.cast_ofNat] at e0 e1 e2
  have hlin : Gr 2 - 2 * Gr 1 + Gr 0 = 0 := by dsimp [Gr]; ring
  have hpow0 : r₀ ^ n = r₀ ^ (n - 2) * r₀ ^ 2 := by rw [← pow_add, show n - 2 + 2 = n by omega]
  have hpow1 : r₀ ^ (n - 1) = r₀ ^ (n - 2) * r₀ := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_add, pow_one]
  have hquad : r₁ ^ 2 * r₀ ^ (n - 2) - 2 * (r₁ * r₀ ^ (n - 1)) + r₀ ^ n =
      r₀ ^ (n - 2) * (r₁ - r₀) ^ 2 := by rw [hpow0, hpow1]; ring
  have hpos : 0 < r₀ ^ (n - 2) * (r₁ - r₀) ^ 2 :=
    mul_pos (pow_pos hr₀_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne))
  linarith

/-- For `n ≥ 2` and `p₀ ≠ p₁`, `bernRBEVar n p₀ lam ≠ bernLikelihoodRatio n p₀ p₁` for every
`λ : ℝ` (`main.tex:129`). -/
theorem bernRBEVar_ne_bernLikelihoodRatio {n : ℕ} (hn : 2 ≤ n)
    {p₀ p₁ : unitInterval} (hp₀ : 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1)
    (hp₁ : 0 < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1) (hne : (p₀ : ℝ) ≠ (p₁ : ℝ)) (lam : ℝ) :
    bernRBEVar n p₀ lam ≠ bernLikelihoodRatio n p₀ p₁ := fun h ↦
  not_bernRBEVar_ae_eq_bernLikelihoodRatio hn hp₀ hp₁ hne lam (h ▸ Filter.EventuallyEq.rfl)

/-- For any `n`, `p₀, p₁ ∈ (0, 1)`, the likelihood ratio `bernLikelihoodRatio n p₀ p₁` is GRO
for testing `{p₀}` against `{p₁}` under `bernSampleMeasure n` (`main.tex:129`). -/
theorem isGROEVariable_bernLikelihoodRatio (n : ℕ) {p₀ p₁ : unitInterval}
    (hp₀ : 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1) (hp₁ : 0 < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1) :
    IsGROEVariable (bernSampleMeasure n) {p₀} p₁ (bernLikelihoodRatio n p₀ p₁) := by
  let L := bernLikelihoodRatio n p₀ p₁
  have hL_meas : Measurable L := measurable_bernLikelihoodRatio n p₀ p₁
  let ρ : unitInterval → (Fin n → ℝ) → ℝ≥0∞ := fun p x ↦ ENNReal.ofReal (∏ i : Fin n,
    if x i = 1 then 2 * (p : ℝ) else if x i = 0 then 2 * (1 - (p : ℝ)) else 0)
  have hρ_meas : ∀ p : unitInterval, Measurable (ρ p) := fun p ↦
    Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ ↦
      Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton 1)) measurable_const
        (Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton 0))
          measurable_const measurable_const))
  have hPQ : bernSampleMeasure n p₁ = (bernSampleMeasure n p₀).withDensity L := by
    rw [bernSampleMeasure_eq_withDensity_half n p₁, bernSampleMeasure_eq_withDensity_half n p₀,
      ← withDensity_mul _ (hρ_meas p₀) hL_meas]
    refine withDensity_congr_ae ((bernSampleMeasure_ae_zero_or_one n bernHalf).mono fun x hx ↦ ?_)
    dsimp only [Pi.mul_apply, ρ, L]
    rw [bernLikelihoodRatio_def,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by
        rcases hx i with h0 | h1
        · simp [h0]; linarith [p₀.2.2]
        · simp [h1]; linarith [p₀.2.1]),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases hx i with h0 | h1
    · simp only [h0, zero_ne_one, ↓reduceIte]
      have hq₀ : 1 - (p₀ : ℝ) ≠ 0 := (sub_pos.mpr hp₀.2).ne'
      field_simp
    · simp only [h1, ↓reduceIte]
      have hp₀_ne : (p₀ : ℝ) ≠ 0 := hp₀.1.ne'
      field_simp
  have hL_null : IsNullEVariable (bernSampleMeasure n) {p₀} L := by
    rw [isNullEVariable_iff]; intro p hp
    rw [Set.mem_singleton_iff] at hp; subst hp
    rw [isExtendedEVariable_iff]
    refine ⟨hL_meas, ?_⟩
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPQ, measure_univ]
  let r₁ : ℝ := (p₁ : ℝ) / (p₀ : ℝ)
  let r₀ : ℝ := (1 - (p₁ : ℝ)) / (1 - (p₀ : ℝ))
  have hr₀_pos : 0 < r₀ := div_pos (sub_pos.mpr hp₁.2) (sub_pos.mpr hp₀.2)
  have hr₁_pos : 0 < r₁ := div_pos hp₁.1 hp₀.1
  let M : ℝ := (max r₁ r₀) ^ n
  let m : ℝ := (min r₁ r₀) ^ n
  have hM_pos : 0 < M := pow_pos (lt_max_of_lt_left hr₁_pos) n
  have hm_pos : 0 < m := pow_pos (lt_min hr₁_pos hr₀_pos) n
  have hL_bounds : ∀ x : Fin n → ℝ, (∀ i : Fin n, x i = 0 ∨ x i = 1) →
      ENNReal.ofReal m ≤ L x ∧ L x ≤ ENNReal.ofReal M := fun x hx ↦ by
    have hprod_finset : ∀ s : Finset (Fin n),
        (min r₁ r₀) ^ s.card ≤
          (∏ i ∈ s, if x i = 1 then r₁ else if x i = 0 then r₀ else 0) ∧
        (∏ i ∈ s, if x i = 1 then r₁ else if x i = 0 then r₀ else 0) ≤
          (max r₁ r₀) ^ s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, pow_succ', pow_succ']
        have hprod_nonneg :
            0 ≤ ∏ i ∈ s, if x i = 1 then r₁ else if x i = 0 then r₀ else 0 :=
          Finset.prod_nonneg fun i _ ↦ by
            rcases hx i with h0 | h1
            · simp [h0, hr₀_pos.le]
            · simp [h1, hr₁_pos.le]
        have ha_bounds :
            min r₁ r₀ ≤ (if x a = 1 then r₁ else if x a = 0 then r₀ else 0) ∧
            (if x a = 1 then r₁ else if x a = 0 then r₀ else 0) ≤ max r₁ r₀ := by
          rcases hx a with h0 | h1
          · simp [h0]
          · simp [h1]
        exact ⟨mul_le_mul ha_bounds.1 ih.1 (pow_nonneg (lt_min hr₁_pos hr₀_pos).le _)
            (le_trans (lt_min hr₁_pos hr₀_pos).le ha_bounds.1),
          mul_le_mul ha_bounds.2 ih.2 hprod_nonneg (le_max_of_le_left hr₁_pos.le)⟩
    obtain ⟨hprod_ge, hprod_le⟩ := hprod_finset Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hprod_ge hprod_le
    dsimp only [L]
    rw [bernLikelihoodRatio_def]
    exact ⟨ENNReal.ofReal_le_ofReal hprod_ge, ENNReal.ofReal_le_ofReal hprod_le⟩
  have hL_pos_P₀ : ∀ᵐ x ∂bernSampleMeasure n p₀, 0 < L x ∧ L x < ⊤ :=
    (bernSampleMeasure_ae_zero_or_one n p₀).mono fun x hx ↦
      ⟨(ENNReal.ofReal_pos.mpr hm_pos).trans_le (hL_bounds x hx).1,
        (hL_bounds x hx).2.trans_lt ENNReal.ofReal_lt_top⟩
  have hL_pos_P₁ : ∀ᵐ x ∂bernSampleMeasure n p₁, 0 < L x ∧ L x < ⊤ :=
    (bernSampleMeasure_ae_zero_or_one n p₁).mono fun x hx ↦
      ⟨(ENNReal.ofReal_pos.mpr hm_pos).trans_le (hL_bounds x hx).1,
        (hL_bounds x hx).2.trans_lt ENNReal.ofReal_lt_top⟩
  have hL_well : HasWellDefinedExpectation (bernSampleMeasure n p₁)
      (fun x ↦ extendLogUtility (L x)) := by
    rw [hasWellDefinedExpectation_iff]; left
    have hle : (fun x ↦ erealPosPart (extendLogUtility (L x))) ≤ᵐ[bernSampleMeasure n p₁]
        fun _ ↦ ENNReal.ofReal (max (Real.log M) 0) :=
      (bernSampleMeasure_ae_zero_or_one n p₁).mono fun x hx ↦ by
        dsimp only
        have hpos : 0 < L x := (ENNReal.ofReal_pos.mpr hm_pos).trans_le (hL_bounds x hx).1
        have htop : L x < ⊤ := (hL_bounds x hx).2.trans_lt ENNReal.ofReal_lt_top
        have hp_toReal := ENNReal.toReal_pos hpos.ne' htop.ne
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal htop.ne, extendLogUtility_ofReal hp_toReal, erealPosPart_coe]
        refine ENNReal.ofReal_le_ofReal ?_
        have hto : (L x).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM_pos.le (hL_bounds x hx).2
        exact (Real.log_le_log hp_toReal hto).trans (le_max_left _ _)
    exact (lintegral_mono_ae hle).trans_lt (by
      rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
  rw [isGROEVariable_def]
  refine ⟨hL_null, fun E hE ↦ ?_⟩
  have hE₀ := (isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hE p₀ rfl)
  have hac : bernSampleMeasure n p₁ ≪ bernSampleMeasure n p₀ :=
    hPQ ▸ withDensity_absolutelyContinuous _ _
  have hE_top : ∀ᵐ x ∂bernSampleMeasure n p₁, E x < ⊤ :=
    hac (ae_lt_top hE₀.1 (hE₀.2.trans_lt ENNReal.one_lt_top).ne)
  have hL_top : ∀ᵐ x ∂bernSampleMeasure n p₁, L x < ⊤ := hL_pos_P₁.mono fun _ h ↦ h.2
  have hzero : ∀ᵐ x ∂bernSampleMeasure n p₁, L x = 0 → E x = 0 :=
    hL_pos_P₁.mono fun _ h hz ↦ absurd hz h.1.ne'
  have hrat_meas : Measurable fun x ↦ eRatio (E x) (L x) := by
    rw [show (fun x ↦ eRatio (E x) (L x)) =
        fun x ↦ if E x = ⊤ ∧ L x = ⊤ then 1 else E x / L x from
      funext fun x ↦ eRatio_def (E x) (L x)]
    exact Measurable.ite ((hE₀.1 (measurableSet_singleton ⊤)).inter
      (hL_meas (measurableSet_singleton ⊤))) measurable_const (hE₀.1.div hL_meas)
  have hRatio : ∫⁻ x, eRatio (E x) (L x) ∂bernSampleMeasure n p₁ ≤ 1 := by
    rw [hPQ, lintegral_withDensity_eq_lintegral_mul _ hL_meas hrat_meas]
    have hmul_ae : (fun x ↦ L x * eRatio (E x) (L x)) =ᵐ[bernSampleMeasure n p₀] E :=
      hL_pos_P₀.mono fun x hx ↦ by
        dsimp only; rw [eRatio_of_ne_top hx.2.ne]; exact ENNReal.mul_div_cancel hx.1.ne' hx.2.ne
    exact (lintegral_congr_ae hmul_ae).trans_le hE₀.2
  have hE_pos : ∫⁻ x, erealPosPart (extendLogUtility (E x)) ∂bernSampleMeasure n p₁ < ⊤ := by
    have hle : (fun x ↦ erealPosPart (extendLogUtility (E x))) ≤ᵐ[bernSampleMeasure n p₁]
        fun x ↦ eRatio (E x) (L x) + ENNReal.ofReal (max (Real.log M) 0) := by
      filter_upwards [bernSampleMeasure_ae_zero_or_one n p₁, hE_top] with x hx hEt
      by_cases hEx1 : E x ≤ 1
      · rcases eq_or_ne (E x) 0 with h0 | h0
        · rw [h0, extendLogUtility_zero, erealPosPart_bot]; exact zero_le
        · have hEp := ENNReal.toReal_pos h0 hEt.ne
          have hEx_le : (E x).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top hEx1
          have hlog : Real.log (E x).toReal ≤ 0 := Real.log_nonpos hEp.le hEx_le
          rw [← ENNReal.ofReal_toReal hEt.ne, extendLogUtility_ofReal hEp, erealPosPart_coe,
            ENNReal.ofReal_eq_zero.mpr hlog]
          exact zero_le
      · have hEpos := zero_lt_one.trans (lt_of_not_ge hEx1)
        have hEp := ENNReal.toReal_pos hEpos.ne' hEt.ne
        have hLpos := (ENNReal.ofReal_pos.mpr hm_pos).trans_le (hL_bounds x hx).1
        have hLtop := (hL_bounds x hx).2.trans_lt ENNReal.ofReal_lt_top
        have hLp := ENNReal.toReal_pos hLpos.ne' hLtop.ne
        have hL_leM : (L x).toReal ≤ M :=
          ENNReal.toReal_le_of_le_ofReal hM_pos.le (hL_bounds x hx).2
        have hlog : Real.log (E x).toReal ≤
            (E x).toReal / (L x).toReal + max (Real.log M) 0 := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hEp hLp)
          rw [Real.log_div hEp.ne' hLp.ne'] at h1
          have hlogM := Real.log_le_log hLp hL_leM
          linarith [le_max_left (Real.log M) 0]
        calc
          erealPosPart (extendLogUtility (E x)) = ENNReal.ofReal (Real.log (E x).toReal) := by
              conv_lhs =>
                rw [← ENNReal.ofReal_toReal hEt.ne, extendLogUtility_ofReal hEp, erealPosPart_coe]
          _ ≤ ENNReal.ofReal ((E x).toReal / (L x).toReal) +
                ENNReal.ofReal (max (Real.log M) 0) :=
              (ENNReal.ofReal_le_ofReal hlog).trans ENNReal.ofReal_add_le
          _ = eRatio (E x) (L x) + ENNReal.ofReal (max (Real.log M) 0) := by
              rw [eRatio_of_ne_top hLtop.ne, ENNReal.ofReal_div_of_pos hLp,
                ENNReal.ofReal_toReal hEt.ne, ENNReal.ofReal_toReal hLtop.ne]
    calc
      ∫⁻ x, erealPosPart (extendLogUtility (E x)) ∂bernSampleMeasure n p₁
        ≤ ∫⁻ x, (eRatio (E x) (L x) +
            ENNReal.ofReal (max (Real.log M) 0)) ∂bernSampleMeasure n p₁ :=
            lintegral_mono_ae hle
      _ = (∫⁻ x, eRatio (E x) (L x) ∂bernSampleMeasure n p₁) +
            ∫⁻ _, ENNReal.ofReal (max (Real.log M) 0) ∂bernSampleMeasure n p₁ :=
            lintegral_add_left hrat_meas _
      _ < ⊤ := by
            rw [lintegral_const, measure_univ, mul_one]
            exact ENNReal.add_lt_top.mpr ⟨hRatio.trans_lt ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  exact erealExpectation_extendLogUtility_le_of_eRatio hE₀.1 hL_meas hE_top hL_top hzero
    hRatio hE_pos hL_well

end BernoulliExample

/-! ### 2. Gaussian vs. Cauchy Counterexample (`ex:cauchy`) -/

section CauchyExample

/-- Two-point statistical model `{N(0, 1), Cauchy(0, 1)}` on `ℝ` (`main.tex:150`), indexed by
`θ : Bool` with `false ↦ N(0, 1)` and `true ↦ Cauchy(0, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def cauchyExMeasure (θ : Bool) : Measure ℝ :=
  if θ then cauchyMeasure 0 1 else gaussianReal 0 1

lemma cauchyExMeasure_def (θ : Bool) :
    cauchyExMeasure θ = if θ then cauchyMeasure 0 1 else gaussianReal 0 1 := by
  unfold cauchyExMeasure; rfl

@[simp]
lemma cauchyExMeasure_true : cauchyExMeasure true = cauchyMeasure 0 1 := by
  rw [cauchyExMeasure_def, ite_eq_left_iff.mpr (by simp)]

@[simp]
lemma cauchyExMeasure_false : cauchyExMeasure false = gaussianReal 0 1 := by
  rw [cauchyExMeasure_def, ite_eq_right_iff.mpr (by simp)]

instance instIsProbabilityMeasureCauchyExMeasure (θ : Bool) :
    IsProbabilityMeasure (cauchyExMeasure θ) := by
  cases θ <;> [rw [cauchyExMeasure_false]; rw [cauchyExMeasure_true]] <;> infer_instance

/-- Sufficiency of `|X|` for `{N(0, 1), Cauchy(0, 1)}` (`main.tex:152`). -/
theorem isSufficientStatistic_abs_cauchyEx :
    IsSufficientStatistic cauchyExMeasure Set.univ (abs : ℝ → ℝ) := by
  rw [isSufficientStatistic_iff]
  refine ⟨continuous_abs.measurable, ?_⟩
  let g : Bool → ℝ → ℝ≥0∞ := fun θ x ↦
    if θ then cauchyPDF 0 1 |x| else gaussianPDF 0 1 |x|
  have hg_meas : ∀ θ ∈ (Set.univ : Set Bool),
      Measurable[MeasurableSpace.comap (abs : ℝ → ℝ) inferInstance] (g θ) := fun θ _ ↦ by
    let g₀ : ℝ → ℝ≥0∞ := fun r ↦ if θ then cauchyPDF 0 1 r else gaussianPDF 0 1 r
    have hg₀ : Measurable g₀ := by cases θ <;> dsimp [g₀] <;> fun_prop
    exact fun s hs ↦ ⟨g₀ ⁻¹' s, hg₀ hs, rfl⟩
  refine isSufficientSigmaField_of_factorization continuous_abs.measurable.comap_le
    (volume : Measure ℝ) (fun _ _ ↦ inferInstance) (h := fun _ ↦ 1) measurable_const
    hg_meas fun θ _ ↦ ?_
  cases θ
  · rw [cauchyExMeasure_false, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    congr 1; ext x; simp [g, one_mul, gaussianPDF_def, gaussianPDFReal_def]
  · rw [cauchyExMeasure_true, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    congr 1; ext x; simp [g, one_mul, cauchyPDF_def, cauchyPDFReal_def]

private lemma cauchyExMeasure_map_neg (θ : Bool) :
    (cauchyExMeasure θ).map Neg.neg = cauchyExMeasure θ := by
  cases θ
  · simpa [cauchyExMeasure_false] using (gaussianReal_map_neg (μ := 0) (v := 1))
  · rw [cauchyExMeasure_true, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
    have hmp : MeasurePreserving e volume volume := ⟨e.measurable, Measure.map_neg_eq_self volume⟩
    ext s hs; change ((volume.withDensity (cauchyPDF 0 1)).map e) s = _
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs]
    calc ∫⁻ x in e ⁻¹' s, cauchyPDF 0 1 x ∂volume
        = ∫⁻ x in e ⁻¹' s, cauchyPDF 0 1 (e x) ∂volume :=
          setLIntegral_congr_fun (e.measurable hs) fun x _ ↦ by
            simp [e, cauchyPDF_def, cauchyPDFReal_def]
      _ = ∫⁻ x in s, cauchyPDF 0 1 x ∂volume :=
          hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (cauchyPDF 0 1) s

/-- Explicit symmetrization formula `E_θ[h(X) | |X|] = (h(X) + h(-X)) / 2` for symmetric models
(`main.tex:152`). -/
theorem nonnegCondExp_abs_cauchyEx_ae_eq {h : ℝ → ℝ≥0∞} (hh : Measurable h) (θ : Bool) :
    (fun x ↦ (h x + h (-x)) / 2) =ᵐ[cauchyExMeasure θ]
      nonnegCondExp (MeasurableSpace.comap (abs : ℝ → ℝ) inferInstance) (cauchyExMeasure θ) h := by
  have hm : MeasurableSpace.comap (abs : ℝ → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace ℝ) := continuous_abs.measurable.comap_le
  let g : ℝ → ℝ≥0∞ := fun x ↦ (h x + h (-x)) / 2
  have hg_meas : Measurable[MeasurableSpace.comap (abs : ℝ → ℝ) inferInstance] g := by
    let g₀ : ℝ → ℝ≥0∞ := fun r ↦ (h r + h (-r)) / 2
    have hcomp : g = g₀ ∘ abs := by
      ext x; dsimp [g, g₀]; rcases abs_choice x with hx | hx <;> simp [hx, add_comm]
    rw [hcomp]
    exact fun s hs ↦ ⟨g₀ ⁻¹' s, ((hh.add (hh.comp measurable_neg)).div_const 2) hs, rfl⟩
  refine nonnegCondExp_ae_eq_of_lintegral_eq (P := cauchyExMeasure θ) hm hg_meas
    (measurable_nonnegCondExp (MeasurableSpace.comap (abs : ℝ → ℝ) inferInstance) _ _)
    fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm hh hs]; obtain ⟨B, hB, rfl⟩ := hs
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hmp : MeasurePreserving e (cauchyExMeasure θ) (cauchyExMeasure θ) :=
    ⟨e.measurable, by rw [show (⇑e : ℝ → ℝ) = Neg.neg from rfl]; exact cauchyExMeasure_map_neg θ⟩
  have hpre : e ⁻¹' (abs ⁻¹' B) = abs ⁻¹' B := by ext x; simp [e, abs_neg]
  have hneg_int : ∫⁻ x in abs ⁻¹' B, h (-x) ∂cauchyExMeasure θ =
      ∫⁻ x in abs ⁻¹' B, h x ∂cauchyExMeasure θ := by
    calc ∫⁻ x in abs ⁻¹' B, h (-x) ∂cauchyExMeasure θ
        = ∫⁻ x in e ⁻¹' (abs ⁻¹' B), h (e x) ∂cauchyExMeasure θ := by rw [hpre]; rfl
      _ = ∫⁻ x in abs ⁻¹' B, h x ∂cauchyExMeasure θ :=
          hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding h (abs ⁻¹' B)
  have hmul2 : (2 : ℝ≥0∞) * ∫⁻ x in abs ⁻¹' B, g x ∂cauchyExMeasure θ =
      (2 : ℝ≥0∞) * ∫⁻ x in abs ⁻¹' B, h x ∂cauchyExMeasure θ := by
    calc (2 : ℝ≥0∞) * ∫⁻ x in abs ⁻¹' B, g x ∂cauchyExMeasure θ
        = ∫⁻ x in abs ⁻¹' B, (2 : ℝ≥0∞) * g x ∂cauchyExMeasure θ :=
          (lintegral_const_mul _ (hg_meas.mono hm le_rfl)).symm
      _ = ∫⁻ x in abs ⁻¹' B, (h x + h (-x)) ∂cauchyExMeasure θ :=
          setLIntegral_congr_fun (hm _ ⟨B, hB, rfl⟩) fun x _ ↦
            ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      _ = ∫⁻ x in abs ⁻¹' B, h x ∂cauchyExMeasure θ +
            ∫⁻ x in abs ⁻¹' B, h (-x) ∂cauchyExMeasure θ := lintegral_add_left hh _
      _ = (2 : ℝ≥0∞) * ∫⁻ x in abs ⁻¹' B, h x ∂cauchyExMeasure θ := by rw [hneg_int, two_mul]
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hmul2

/-- Naive Gaussian e-variable `E(x) = exp(x - 1/2)` (`main.tex:152`). -/
@[nolint defsWithUnderscore]
noncomputable def cauchyNaiveEVar (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (x - 1 / 2))

lemma cauchyNaiveEVar_def (x : ℝ) :
    cauchyNaiveEVar x = ENNReal.ofReal (Real.exp (x - 1 / 2)) := by
  unfold cauchyNaiveEVar; rfl

@[fun_prop]
lemma measurable_cauchyNaiveEVar : Measurable cauchyNaiveEVar := by
  simp_rw [funext cauchyNaiveEVar_def]; fun_prop

/-- Rao-Blackwellized e-variable `G(x) = (exp(x - 1/2) + exp(-x - 1/2)) / 2` (`main.tex:152`). -/
@[nolint defsWithUnderscore]
noncomputable def cauchyRBEVar (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2)

lemma cauchyRBEVar_def (x : ℝ) :
    cauchyRBEVar x = ENNReal.ofReal ((Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2) := by
  unfold cauchyRBEVar; rfl

@[fun_prop]
lemma measurable_cauchyRBEVar : Measurable cauchyRBEVar := by
  simp_rw [funext cauchyRBEVar_def]; fun_prop

/-- `E(x) = exp(x - 1/2)` is an e-variable under `N(0, 1)` (`main.tex:152`). -/
theorem isExtendedEVariable_cauchyNaiveEVar :
    IsExtendedEVariable cauchyNaiveEVar (gaussianReal 0 1) := by
  rw [isExtendedEVariable_iff]; refine ⟨measurable_cauchyNaiveEVar, ?_⟩
  have hcomp : (fun x : ℝ ↦ Real.exp (x - 1 / 2)) =
      fun x : ℝ ↦ Real.exp (-1 / 2) * Real.exp (1 * x) := funext fun x ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (x - 1 / 2)) (gaussianReal 0 1) := by
    rw [hcomp]; exact (integrable_exp_mul_gaussianReal 1).const_mul _
  have hval : ∫ x, Real.exp (x - 1 / 2) ∂gaussianReal 0 1 = 1 := by
    rw [hcomp, integral_const_mul]
    have hmgf : ∫ x : ℝ, Real.exp (1 * x) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
      simpa [ProbabilityTheory.mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
    rw [hmgf, ← Real.exp_add]; norm_num
  rw [funext cauchyNaiveEVar_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    hval, ENNReal.ofReal_one]

/-- Conditional expectation identity `G = E_θ[E | |X|]` for `θ ∈ {N(0, 1), Cauchy(0, 1)}`
(`main.tex:152`). -/
theorem cauchyRBEVar_ae_eq_nonnegCondExp (θ : Bool) :
    cauchyRBEVar =ᵐ[cauchyExMeasure θ]
      nonnegCondExp (MeasurableSpace.comap (abs : ℝ → ℝ) inferInstance)
        (cauchyExMeasure θ) cauchyNaiveEVar := by
  have hpt : cauchyRBEVar = fun x ↦ (cauchyNaiveEVar x + cauchyNaiveEVar (-x)) / 2 := by
    ext x; rw [cauchyRBEVar_def, cauchyNaiveEVar_def, cauchyNaiveEVar_def,
      ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ENNReal.ofReal_ofNat]
  rw [hpt]; exact nonnegCondExp_abs_cauchyEx_ae_eq measurable_cauchyNaiveEVar θ

/-- `G` is also an e-variable under `N(0, 1)` (`main.tex:152`). -/
theorem isExtendedEVariable_cauchyRBEVar :
    IsExtendedEVariable cauchyRBEVar (gaussianReal 0 1) := by
  rw [isExtendedEVariable_iff]; refine ⟨measurable_cauchyRBEVar, ?_⟩
  have hae := cauchyRBEVar_ae_eq_nonnegCondExp false
  rw [cauchyExMeasure_false] at hae
  rw [lintegral_congr_ae hae,
    lintegral_nonnegCondExp continuous_abs.measurable.comap_le measurable_cauchyNaiveEVar]
  exact isExtendedEVariable_cauchyNaiveEVar.lintegral_le_one

private lemma lintegral_comp_neg_cauchy {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (-x) ∂cauchyMeasure 0 1 = ∫⁻ x, f x ∂cauchyMeasure 0 1 := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hmap : Measure.map e (cauchyMeasure 0 1) = cauchyMeasure 0 1 := by
    rw [show (⇑e : ℝ → ℝ) = Neg.neg from rfl]
    simpa [cauchyExMeasure_true] using cauchyExMeasure_map_neg true
  exact MeasurePreserving.lintegral_comp ⟨e.measurable, hmap⟩ hf

private lemma lintegral_ofReal_sub_half_cauchy_eq_top :
    ∫⁻ x, ENNReal.ofReal (x - 1 / 2) ∂cauchyMeasure 0 1 = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ x, ENNReal.ofReal (x - 1 / 2) ∂cauchyMeasure 0 1 < ⊤ := lt_top_iff_ne_top.mpr hne
  have hlt_neg : ∫⁻ x, ENNReal.ofReal (-x - 1 / 2) ∂cauchyMeasure 0 1 < ⊤ := by
    rwa [lintegral_comp_neg_cauchy
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (x - 1 / 2))]
  have hle : ∀ x : ℝ, ‖x‖ₑ ≤ ENNReal.ofReal (x - 1 / 2) + ENNReal.ofReal (-x - 1 / 2) + 1 := by
    intro x; rw [Real.eNorm_eq_ofReal_abs]
    have habs : |x| ≤ max (x - 1 / 2) 0 + max (-x - 1 / 2) 0 + 1 := by
      rcases le_total x 0 with hx | hx
      · rw [abs_of_nonpos hx]; linarith [le_max_left (-x - 1 / 2) 0, le_max_right (x - 1 / 2) 0]
      · rw [abs_of_nonneg hx]; linarith [le_max_left (x - 1 / 2) 0, le_max_right (-x - 1 / 2) 0]
    have hmax : ∀ a : ℝ, ENNReal.ofReal (max a 0) = ENNReal.ofReal a := fun a ↦ by
      rcases le_total a 0 with h | h <;> simp [h]
    calc ENNReal.ofReal |x|
        ≤ ENNReal.ofReal (max (x - 1 / 2) 0 + max (-x - 1 / 2) 0 + 1) :=
          ENNReal.ofReal_le_ofReal habs
      _ ≤ ENNReal.ofReal (max (x - 1 / 2) 0) + ENNReal.ofReal (max (-x - 1 / 2) 0) +
            ENNReal.ofReal 1 :=
          ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
      _ = ENNReal.ofReal (x - 1 / 2) + ENNReal.ofReal (-x - 1 / 2) + 1 := by simp [hmax]
  have hint_id : Integrable id (cauchyMeasure 0 1) := by
    refine ⟨aestronglyMeasurable_id, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono hle).trans_lt ?_
    have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (x - 1 / 2) := by fun_prop
    rw [lintegral_add_right _ measurable_const, lintegral_add_left hm1, lintegral_const,
      measure_univ, one_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hlt, hlt_neg⟩, ENNReal.one_lt_top⟩
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero hint_id

private lemma false_of_lintegral_sub_half_le_add_const {g : ℝ → ℝ≥0∞} {C : ℝ}
    (hg : ∫⁻ x, g x ∂cauchyMeasure 0 1 < ⊤)
    (hle : ∀ x : ℝ, ENNReal.ofReal (x - 1 / 2) ≤ g x + ENNReal.ofReal C) : False := by
  have hfin : ∫⁻ x, ENNReal.ofReal (x - 1 / 2) ∂cauchyMeasure 0 1 < ⊤ := by
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hg, ENNReal.ofReal_lt_top⟩
  exact hfin.ne lintegral_ofReal_sub_half_cauchy_eq_top

/-- Nonexistence of `E_{Cauchy}[log E]` since `E_{Cauchy}[(log E)^+] = E_{Cauchy}[(log E)^-] = ∞`
(`main.tex:152`). -/
theorem not_hasWellDefinedExpectation_extendLogUtility_cauchyNaiveEVar :
    ¬ HasWellDefinedExpectation (cauchyMeasure 0 1)
      (fun x ↦ extendLogUtility (cauchyNaiveEVar x)) := by
  have heq : ∀ x : ℝ, extendLogUtility (cauchyNaiveEVar x) = ((x - 1 / 2 : ℝ) : EReal) := fun x ↦ by
    rw [cauchyNaiveEVar_def, extendLogUtility_ofReal (Real.exp_pos _), Real.log_exp]
  have hpos_top : ∫⁻ x, erealPosPart (extendLogUtility (cauchyNaiveEVar x)) ∂cauchyMeasure 0 1 =
      ⊤ := by simp_rw [heq, erealPosPart_coe]; exact lintegral_ofReal_sub_half_cauchy_eq_top
  have hneg_top : ∫⁻ x, erealNegPart (extendLogUtility (cauchyNaiveEVar x)) ∂cauchyMeasure 0 1 =
      ⊤ := by
    simp_rw [heq, erealNegPart_coe]
    have hge : (fun x : ℝ ↦ ENNReal.ofReal (x - 1 / 2)) ≤
        fun x : ℝ ↦ ENNReal.ofReal (x + 1 / 2) := fun x ↦ ENNReal.ofReal_le_ofReal (by linarith)
    rw [show (fun x : ℝ ↦ ENNReal.ofReal (-(x - 1 / 2))) = fun x : ℝ ↦ ENNReal.ofReal (-x + 1 / 2)
      from funext fun x ↦ by ring_nf, lintegral_comp_neg_cauchy
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (x + 1 / 2))]
    exact top_le_iff.mp (lintegral_ofReal_sub_half_cauchy_eq_top.symm.trans_le (lintegral_mono hge))
  rw [hasWellDefinedExpectation_iff, hpos_top, hneg_top]; simp

private lemma cauchyRBReal_ge_exp_neg_half (x : ℝ) :
    Real.exp (-1 / 2) ≤ (Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2 := by
  have h2 : 2 ≤ Real.exp x + Real.exp (-x) := by
    linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
  have hexp : (Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2 =
      Real.exp (-1 / 2) * ((Real.exp x + Real.exp (-x)) / 2) := by
    rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add]; ring
  rw [hexp]; nlinarith [Real.exp_pos (-1 / 2)]

/-- Well-definedness of `E_{Cauchy}[log G]` because `log G ≥ -1/2` (`main.tex:152`). -/
theorem hasWellDefinedExpectation_extendLogUtility_cauchyRBEVar :
    HasWellDefinedExpectation (cauchyMeasure 0 1)
      (fun x ↦ extendLogUtility (cauchyRBEVar x)) := by
  refine hasWellDefinedExpectation_of_bddBelow (C := -1 / 2) fun x ↦ ?_
  have hge := cauchyRBReal_ge_exp_neg_half x
  rw [cauchyRBEVar_def, extendLogUtility_ofReal ((Real.exp_pos (-1 / 2)).trans_le hge),
    EReal.coe_le_coe_iff]
  calc (-1 / 2 : ℝ) = Real.log (Real.exp (-1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log ((Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2) :=
        Real.log_le_log (Real.exp_pos _) hge

/-- Divergence `E_{Cauchy}[log G] = ∞` (`main.tex:152`). -/
theorem erealExpectation_extendLogUtility_cauchyRBEVar_eq_top :
    erealExpectation (cauchyMeasure 0 1) (fun x ↦ extendLogUtility (cauchyRBEVar x)) = ⊤ := by
  have hpos_top : ∫⁻ x, erealPosPart (extendLogUtility (cauchyRBEVar x)) ∂cauchyMeasure 0 1 =
      ⊤ := by
    by_contra hne
    refine false_of_lintegral_sub_half_le_add_const (C := Real.log 2)
      (lt_top_iff_ne_top.mpr hne) fun x ↦ ?_
    have hpos := (Real.exp_pos (-1 / 2)).trans_le (cauchyRBReal_ge_exp_neg_half x)
    have hlb : x - 1 / 2 - Real.log 2 ≤
        Real.log ((Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2) := by
      calc x - 1 / 2 - Real.log 2 = Real.log (Real.exp (x - 1 / 2) / 2) := by
            rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log ((Real.exp (x - 1 / 2) + Real.exp (-x - 1 / 2)) / 2) :=
            Real.log_le_log (half_pos (Real.exp_pos _)) (by linarith [Real.exp_pos (-x - 1 / 2)])
    rw [cauchyRBEVar_def, extendLogUtility_ofReal hpos, erealPosPart_coe]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  have hneg_lt : ∫⁻ x, erealNegPart (extendLogUtility (cauchyRBEVar x)) ∂cauchyMeasure 0 1 < ⊤ := by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (1 / 2)) fun x ↦ ?_).trans_lt ?_
    · have hge := cauchyRBReal_ge_exp_neg_half x
      rw [cauchyRBEVar_def, extendLogUtility_ofReal ((Real.exp_pos (-1 / 2)).trans_le hge),
        erealNegPart_coe]
      exact ENNReal.ofReal_le_ofReal (by
        have := Real.log_le_log (Real.exp_pos (-1 / 2)) hge; rw [Real.log_exp] at this; linarith)
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  rw [erealExpectation_def, hpos_top, EReal.coe_ennreal_top,
    EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hneg_lt.ne)]

/-- Explicit ratio `E / G = 2 / (1 + exp(-2 x))` (`main.tex:169`). -/
theorem eRatio_cauchyNaiveEVar_cauchyRBEVar (x : ℝ) :
    eRatio (cauchyNaiveEVar x) (cauchyRBEVar x) = ENNReal.ofReal (2 / (1 + Real.exp (-2 * x))) := by
  rw [cauchyNaiveEVar_def, cauchyRBEVar_def, eRatio_of_ne_top ENNReal.ofReal_ne_top]
  have hpos := (Real.exp_pos (-1 / 2)).trans_le (cauchyRBReal_ge_exp_neg_half x)
  have h1pos : 0 < 1 + Real.exp (-2 * x) := by positivity
  rw [← ENNReal.ofReal_div_of_pos hpos]; congr 1; rw [div_eq_div_iff hpos.ne' h1pos.ne']
  have h1 : Real.exp (x - 1 / 2) * Real.exp (-2 * x) = Real.exp (-x - 1 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add, mul_one, h1]; ring

/-- Pointwise upper bounds `log(E / G) ≤ log 2` and `log(E / G) ≤ log 2 + 2 x`
(`main.tex:169-171`). -/
theorem extendLogUtility_eRatio_cauchy_le (x : ℝ) :
    extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x)) ≤ (Real.log 2 : EReal) ∧
      extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x)) ≤
        ((Real.log 2 + 2 * x : ℝ) : EReal) := by
  have hpos : 0 < 2 / (1 + Real.exp (-2 * x)) := by positivity
  rw [eRatio_cauchyNaiveEVar_cauchyRBEVar x, extendLogUtility_ofReal hpos,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  refine ⟨Real.log_le_log hpos
      (div_le_self (by norm_num) (by linarith [Real.exp_pos (-2 * x)])), ?_⟩
  calc Real.log (2 / (1 + Real.exp (-2 * x))) ≤ Real.log (2 / Real.exp (-2 * x)) :=
        Real.log_le_log hpos
          (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (by linarith))
    _ = Real.log 2 + 2 * x := by
        rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Under `Cauchy(0, 1)`, `E_{Cauchy}[log(E / G)] = -∞` is well-defined and equal to `⊥`, whereas
`E_{Cauchy}[log E]` is undefined (`main.tex:169-172`). -/
theorem erealExpectation_extendLogUtility_eRatio_cauchy_eq_bot :
    HasWellDefinedExpectation (cauchyMeasure 0 1)
      (fun x ↦ extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x))) ∧
    erealExpectation (cauchyMeasure 0 1)
      (fun x ↦ extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x))) = ⊥ := by
  have hpos_lt : ∫⁻ x, erealPosPart
      (extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x))) ∂cauchyMeasure 0 1 < ⊤ := by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (Real.log 2)) fun x ↦ ?_).trans_lt ?_
    · rw [erealPosPart_def]
      exact (EReal.toENNReal_le_toENNReal (extendLogUtility_eRatio_cauchy_le x).1).trans (by simp)
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have hneg_top : ∫⁻ x, erealNegPart
      (extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x))) ∂cauchyMeasure 0 1 = ⊤ := by
    by_contra hne
    have hle1 : ∀ x : ℝ, ENNReal.ofReal (-(Real.log 2 + 2 * x)) ≤
        erealNegPart (extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x))) := fun x ↦ by
      rw [erealNegPart_def]
      have hneg : ((-(Real.log 2 + 2 * x) : ℝ) : EReal) ≤
          -extendLogUtility (eRatio (cauchyNaiveEVar x) (cauchyRBEVar x)) := by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr (extendLogUtility_eRatio_cauchy_le x).2
      rcases le_total (-(Real.log 2 + 2 * x)) 0 with hr | hr
      · rw [ENNReal.ofReal_of_nonpos hr]; exact zero_le
      · rw [← (EReal.toENNReal_coe (x := ENNReal.ofReal _)), EReal.coe_ennreal_ofReal,
          max_eq_left hr]
        exact EReal.toENNReal_le_toENNReal hneg
    have hlt_neg2x : ∫⁻ x, ENNReal.ofReal (2 * (-x) - Real.log 2) ∂cauchyMeasure 0 1 < ⊤ :=
      (lintegral_mono fun x ↦ by
        simpa only [show 2 * (-x) - Real.log 2 = -(Real.log 2 + 2 * x) by ring]
          using hle1 x).trans_lt (lt_top_iff_ne_top.mpr hne)
    have hlt_2x : ∫⁻ x, ENNReal.ofReal (2 * x - Real.log 2) ∂cauchyMeasure 0 1 < ⊤ := by
      rwa [lintegral_comp_neg_cauchy
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (2 * x - Real.log 2))] at hlt_neg2x
    refine false_of_lintegral_sub_half_le_add_const (C := Real.log 2) hlt_2x fun x ↦ ?_
    rcases le_total x 0 with hx | hx
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
    · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  refine ⟨hasWellDefinedExpectation_iff.mpr (Or.inl hpos_lt), ?_⟩
  rw [erealExpectation_def, hneg_top, EReal.coe_ennreal_top, EReal.sub_top]

end CauchyExample

end Papers.arxiv_2512_16759
