/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita Geleta, Daniel Mas Montserrat,
   Alexander G. Ioannidis, "A Tsallis-Entropy Lens on Genetic Variation", arXiv:2511.03063 (v2),
   https://arxiv.org/abs/2511.03063, DOI: https://doi.org/10.1109/ICASSP55912.2026.11461540.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2511_03063.TsallisFStat

/-!
# Reduction at $q = 1$ to Mutual Information, Jensen–Shannon Divergence, and Shannon Differentiation

Constructs the canonical joint allele–population distribution $\rho_\ell$ on `Fin 2 × ι` with
$\rho_\ell(a, k) = w_k \cdot \mathrm{Bern}(p_k)(a)$ for population weights $w \in \Delta(\iota)$ and
subpopulation allele frequencies $p_k \in [0, 1]$, proves that its allele marginal is
$\mathrm{Bern}(\bar{p})$ and its population marginal is $w$, and establishes the exact $q = 1$
identities of Section 3.3:
- $S_1^{\mathrm{total}}(\ell) = H(X_\ell)$,
- $S_1^{\mathrm{within}}(\ell) = H(X_\ell \mid Y)$,
- $\Delta_1(\ell) = I(X_\ell; Y) = \sum_{k \in \iota} w_k D_{\mathrm{KL}}(\mathrm{Bern}(p_k)
  \parallel \mathrm{Bern}(\bar{p}))$ (mutual information / weighted Jensen–Shannon divergence),
- $F_1(\ell) = I(X_\ell; Y) / H(X_\ell)$ (Shannon differentiation).

## Main declarations

- `allelePopDist`, `isProbDist_allelePopDist`, `allelePopMeasure`,
  `isProbabilityMeasure_allelePopMeasure`.
- `allelePopMeasure_fst_eq_toMeasure`, `allelePopMeasure_snd_eq_toMeasure`.
- `totalTsallisEntropy_one_eq_shannonEntropyReal`,
  `withinTsallisEntropy_one_eq_condEntropyReal`,
  `absTsallisDiff_one_eq_mutualInfo`, `absTsallisDiff_one_eq_weighted_klDiv`,
  `tsallisFStat_one_eq_shannonDifferentiation`.

## Source correspondence

In `IEEE-conference-template-062824.tex` (`arXiv:2511.03063v2`):
- Section 3.1 ($X_\ell \mid Y = k \sim \mathrm{Bern}(p_{k\ell})$ and marginal
  $X_\ell \sim \mathrm{Bern}(\bar{p}_\ell)$):
  `allelePopDist`, `isProbDist_allelePopDist`, `allelePopMeasure`,
  `isProbabilityMeasure_allelePopMeasure`, `allelePopMeasure_fst_eq_toMeasure`,
  `allelePopMeasure_snd_eq_toMeasure`.
- Section 3.3, *Reductions to Canonical Measures ($q = 1$)*:
  `totalTsallisEntropy_one_eq_shannonEntropyReal`,
  `withinTsallisEntropy_one_eq_condEntropyReal`,
  `absTsallisDiff_one_eq_mutualInfo`, `absTsallisDiff_one_eq_weighted_klDiv`,
  `tsallisFStat_one_eq_shannonDifferentiation`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_03063

section JointAllelePopulation

variable {ι : Type*}

/-- Joint allele–population probability mass vector $\rho(a, k) = w_k \cdot \mathrm{Bern}(p_k)(a)$
on `Fin 2 × ι` for population weights $w : \iota \to \mathbb{R}$ and allele frequencies
$p : \iota \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def allelePopDist (w p : ι → ℝ) (z : Fin 2 × ι) : ℝ :=
  w z.2 * binaryPrior (p z.2) z.1

/-- Definitional unfolding of `allelePopDist`. -/
lemma allelePopDist_def (w p : ι → ℝ) (z : Fin 2 × ι) :
    allelePopDist w p z = w z.2 * binaryPrior (p z.2) z.1 := by rfl

/-- Evaluation of `allelePopDist` on a pair `(a, k)`. -/
@[simp, grind =] lemma allelePopDist_apply (w p : ι → ℝ) (a : Fin 2) (k : ι) :
    allelePopDist w p (a, k) = w k * binaryPrior (p k) a := by rfl

/-- `allelePopDist w p` is a probability distribution on `Fin 2 × ι` whenever $w \in \Delta(\iota)$
and $p_k \in [0, 1]$ for all $k$. -/
theorem isProbDist_allelePopDist [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (allelePopDist w p) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ mul_nonneg (hw.nonneg z.2)
    ((isProbDist_binaryPrior (hp z.2).1 (hp z.2).2).nonneg z.1), ?_⟩
  rw [Fintype.sum_prod_type_right]
  simp_rw [allelePopDist_apply, ← Finset.mul_sum, sum_binaryPrior, mul_one]
  exact hw.sum_eq_one

/-- Joint allele–population probability measure on `Fin 2 × ι` associated with `(w, p)`. -/
@[nolint defsWithUnderscore]
def allelePopMeasure [Fintype ι] [MeasurableSpace ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) : Measure (Fin 2 × ι) :=
  (isProbDist_allelePopDist hw hp).toPMF.toMeasure

/-- `allelePopMeasure` is a probability measure on `Fin 2 × ι`. -/
theorem isProbabilityMeasure_allelePopMeasure [Fintype ι] [MeasurableSpace ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (allelePopMeasure hw hp) := by
  rw [allelePopMeasure]
  infer_instance

private lemma sum_weight_mul_binaryPrior [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (a : Fin 2) :
    ∑ k : ι, w k * binaryPrior (p k) a = binaryPrior (pooledFreq w p) a := by
  fin_cases a
  · change ∑ k : ι, w k * binaryPrior (p k) 0 = binaryPrior (pooledFreq w p) 0
    simp only [binaryPrior_zero, pooledFreq_def]
  · change ∑ k : ι, w k * binaryPrior (p k) 1 = binaryPrior (pooledFreq w p) 1
    simp only [binaryPrior_one, pooledFreq_def]
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hw.sum_eq_one]

private lemma allelePopMeasure_real_singleton [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin 2) (k : ι) :
    (allelePopMeasure hw hp).real {(a, k)} = w k * binaryPrior (p k) a := by
  rw [allelePopMeasure, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, k)),
    (isProbDist_allelePopDist hw hp).toReal_toPMF_apply, allelePopDist_apply]

/-- The allele marginal `(allelePopMeasure hw hp).fst` equals the pooled Bernoulli measure
`(isProbDist_binaryPrior hbar.1 hbar.2).toPMF.toMeasure`. -/
theorem allelePopMeasure_fst_eq_toMeasure [Fintype ι] [MeasurableSpace ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    (allelePopMeasure hw hp).fst =
      (isProbDist_binaryPrior (pooledFreq_mem_Icc hw hp).1
        (pooledFreq_mem_Icc hw hp).2).toPMF.toMeasure := by
  have hbar := pooledFreq_mem_Icc hw hp
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.fst_apply (measurableSet_singleton a), allelePopMeasure,
    PMF.toMeasure_apply _ _, tsum_fintype, Fintype.sum_prod_type]
  · have hrow : ∀ x : Fin 2, ∑ y : ι,
        (Prod.fst ⁻¹' ({a} : Set (Fin 2))).indicator
          (⇑(isProbDist_allelePopDist hw hp).toPMF) (x, y) =
        if a = x then ENNReal.ofReal (binaryPrior (pooledFreq w p) x) else 0 := by
      intro x
      by_cases hax : a = x
      · subst hax
        have hmem : ∀ y : ι, (a, y) ∈ Prod.fst ⁻¹' ({a} : Set (Fin 2)) := fun _ ↦ rfl
        simp only [Set.indicator_of_mem (hmem _), ↓reduceIte,
          (isProbDist_allelePopDist hw hp).toPMF_apply, allelePopDist_apply]
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hw.nonneg y)
          ((isProbDist_binaryPrior (hp y).1 (hp y).2).nonneg a), sum_weight_mul_binaryPrior hw a]
      · have hnmem : ∀ y : ι, (x, y) ∉ Prod.fst ⁻¹' ({a} : Set (Fin 2)) :=
          fun _ h ↦ hax h.symm
        simp [Set.indicator_of_notMem (hnmem _), hax]
    simp_rw [hrow]
    rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [hxa.symm])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      (isProbDist_binaryPrior hbar.1 hbar.2).toPMF_apply]
    simp
  · exact (measurableSet_singleton a).preimage measurable_fst

/-- The population marginal `(allelePopMeasure hw hp).snd` equals `hw.toPMF.toMeasure`. -/
theorem allelePopMeasure_snd_eq_toMeasure [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    (allelePopMeasure hw hp).snd = hw.toPMF.toMeasure := by
  classical
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.snd_apply (measurableSet_singleton k), allelePopMeasure,
    PMF.toMeasure_apply _ _, tsum_fintype, Fintype.sum_prod_type_right]
  · have hcol : ∀ y : ι, ∑ x : Fin 2,
        (Prod.snd ⁻¹' ({k} : Set ι)).indicator
          (⇑(isProbDist_allelePopDist hw hp).toPMF) (x, y) =
        if k = y then ENNReal.ofReal (w y) else 0 := by
      intro y
      by_cases hky : k = y
      · subst hky
        have hmem : ∀ x : Fin 2, (x, k) ∈ Prod.snd ⁻¹' ({k} : Set ι) := fun _ ↦ rfl
        simp only [Set.indicator_of_mem (hmem _), ↓reduceIte,
          (isProbDist_allelePopDist hw hp).toPMF_apply, allelePopDist_apply]
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hw.nonneg k)
          ((isProbDist_binaryPrior (hp k).1 (hp k).2).nonneg x), ← Finset.mul_sum,
          sum_binaryPrior, mul_one]
      · have hnmem : ∀ x : Fin 2, (x, y) ∉ Prod.snd ⁻¹' ({k} : Set ι) :=
          fun _ h ↦ hky h.symm
        simp [Set.indicator_of_notMem (hnmem _), hky]
    simp_rw [hcol]
    rw [Finset.sum_eq_single k (fun y _ hyk ↦ by simp [hyk.symm])
        (fun h ↦ (h (Finset.mem_univ k)).elim),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      hw.toPMF_apply]
    simp
  · exact (measurableSet_singleton k).preimage measurable_snd

/-! ### 1. Section 3.3: Reduction at $q = 1$ to mutual information and Shannon differentiation -/

/-- At $q = 1$, $S_1^{\mathrm{total}} = H(X_\ell)$, the Shannon entropy of the marginal allele
distribution. -/
theorem totalTsallisEntropy_one_eq_shannonEntropyReal [Fintype ι] [MeasurableSpace ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    totalTsallisEntropy 1 w p = shannonEntropyReal (allelePopMeasure hw hp).fst := by
  have hbar := pooledFreq_mem_Icc hw hp
  rw [totalTsallisEntropy_def, binaryTsallisEntropy_one, binaryShannonEntropy_def,
    (isProbDist_binaryPrior hbar.1 hbar.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    ← shannonEntropyReal_toMeasure, allelePopMeasure_fst_eq_toMeasure]

/-- At $q = 1$, $S_1^{\mathrm{within}} = H(X_\ell \mid Y)$, the conditional Shannon entropy of the
allele given the population label. -/
theorem withinTsallisEntropy_one_eq_condEntropyReal [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    withinTsallisEntropy 1 w p = condEntropyReal (allelePopMeasure hw hp) := by
  have _ : IsProbabilityMeasure (allelePopMeasure hw hp) :=
    isProbabilityMeasure_allelePopMeasure hw hp
  rw [withinTsallisEntropy_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binaryTsallisEntropy_one, binaryShannonEntropy_def, finiteShannonEntropy_def, mul_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [allelePopMeasure_real_singleton, allelePopMeasure_snd_eq_toMeasure, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), hw.toReal_toPMF_apply]
  by_cases hwk : w k = 0
  · simp [hwk]
  · by_cases hpa : binaryPrior (p k) a = 0
    · simp [hpa]
    · have hdiv : w k / (w k * binaryPrior (p k) a) = (binaryPrior (p k) a)⁻¹ := by
        rw [div_mul_eq_div_div, div_self hwk, one_div]
      rw [hdiv, Real.log_inv]
      ring

/-- **Reduction of $\Delta_1$ to mutual information $I(X_\ell; Y)$ (Section 3.3)**:
$\Delta_1 = H(X_\ell) - H(X_\ell \mid Y) = I(X_\ell; Y)$. -/
theorem absTsallisDiff_one_eq_mutualInfo [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    absTsallisDiff 1 w p = (mutualInfo (allelePopMeasure hw hp)).toReal := by
  have _ : IsProbabilityMeasure (allelePopMeasure hw hp) :=
    isProbabilityMeasure_allelePopMeasure hw hp
  rw [absTsallisDiff_def, totalTsallisEntropy_one_eq_shannonEntropyReal hw hp,
    withinTsallisEntropy_one_eq_condEntropyReal hw hp,
    toReal_mutualInfo_eq, shannonEntropyReal_eq_snd_add_condEntropyReal]
  ring

/-- **Reduction of $\Delta_1$ to weighted Jensen–Shannon divergence (Section 3.3)**:
$\Delta_1 = \sum_{k \in \iota} w_k D_{\mathrm{KL}}(\mathrm{Bern}(p_k) \parallel
\mathrm{Bern}(\bar{p}))$. -/
theorem absTsallisDiff_one_eq_weighted_klDiv [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    absTsallisDiff 1 w p =
      ∑ k : ι, w k * discreteKLDiv (binaryPrior (p k)) (binaryPrior (pooledFreq w p)) := by
  rw [absTsallisDiff_def, totalTsallisEntropy_def, withinTsallisEntropy_def]
  simp only [binaryTsallisEntropy_one, binaryShannonEntropy_def, finiteShannonEntropy_def,
    discreteKLDiv_eq_sum, Finset.mul_sum]
  have htot : -∑ a : Fin 2, binaryPrior (pooledFreq w p) a *
      Real.log (binaryPrior (pooledFreq w p) a) =
      ∑ k : ι, ∑ a : Fin 2, w k * (binaryPrior (p k) a *
        (-Real.log (binaryPrior (pooledFreq w p) a))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfactor : ∑ k : ι, w k * (binaryPrior (p k) a *
        (-Real.log (binaryPrior (pooledFreq w p) a))) =
        (∑ k : ι, w k * binaryPrior (p k) a) *
          (-Real.log (binaryPrior (pooledFreq w p) a)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor, sum_weight_mul_binaryPrior hw a]
    ring
  rw [htot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_neg, Finset.mul_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hwk : w k = 0
  · simp [hwk]
  · by_cases hpa : binaryPrior (p k) a = 0
    · simp [hpa]
    · have hbar_ne : binaryPrior (pooledFreq w p) a ≠ 0 := by
        intro hzero
        have hsum0 : ∑ j : ι, w j * binaryPrior (p j) a = 0 := by
          rw [sum_weight_mul_binaryPrior hw a, hzero]
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j)
          ((isProbDist_binaryPrior (hp j).1 (hp j).2).nonneg a)).mp hsum0 k (Finset.mem_univ k)
        rcases mul_eq_zero.mp hk0 with h1 | h2
        · exact hwk h1
        · exact hpa h2
      rw [Real.log_div hpa hbar_ne]
      ring

/-- **Reduction of $F_1$ to Shannon differentiation $I(X_\ell; Y) / H(X_\ell)$ (Section 3.3)**. -/
theorem tsallisFStat_one_eq_shannonDifferentiation [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    tsallisFStat 1 w p =
      (mutualInfo (allelePopMeasure hw hp)).toReal /
        shannonEntropyReal (allelePopMeasure hw hp).fst := by
  rw [tsallisFStat_def, absTsallisDiff_one_eq_mutualInfo hw hp,
    totalTsallisEntropy_one_eq_shannonEntropyReal hw hp]

end JointAllelePopulation

end Papers.arxiv_2511_03063
