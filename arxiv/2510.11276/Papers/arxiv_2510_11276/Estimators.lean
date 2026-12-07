module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Empirical Estimators, Fisher's Combined Test, AIC/BIC, and Precipitation Statistics

Formalization of finite-sample statistical estimators, bootstrap hypothesis testing, Fisher's
combined p-value, AIC/BIC model selection, and precipitation ensemble statistics for Juan De
Gregorio, David Sánchez, and Raúl Toral, *"Information-theoretic analysis of temporal dependence in
discrete stochastic processes: Application to precipitation predictability"* (`arXiv:2510.11276v2`),
formalized under standard Lean axioms.

## Main declarations

- `subblock`, `blockCount`, `empBlockProb`, `empTransProb`: overlapping length-$r$ subblocks,
  empirical block counts, block probabilities, and $u$th-order transition probabilities.
- `maxReliableBlockLen`, `maxReliableOrder`: undersampling thresholds
  $r_{\mathrm{max}} = \lfloor \ln N / \ln L \rfloor$ and $u_{\mathrm{max}} = r_{\mathrm{max}} - 2$.
- `empBlockEntropy`, `empPredictabilityGain`: empirical block entropy $\hat{H}_r$ and
  predictability gain $\hat{\mathcal{G}}_u$.
- `bootstrapPValue`, `numTestsFrom`, `familyWiseErrorRate`: bootstrap p-value $\hat{q}_u^{(\eta)}$,
  test count $M^{(\eta)} = u_{\mathrm{max}} - \eta + 1$, and Type I error $1 - (1 - \alpha)^M$.
- `chiSquaredPDF`, `chiSquaredLowerTail`, `fisherCombinedPValue`, `empCombinedPValue`,
  `pgMemoryEstimator`: chi-squared density $f_{2M}$, lower tail $I_M(x)$ (Erlang integral,
  incomplete gamma, recurrence, finite sum), Fisher's combined p-value, and $\hat{m}^{\mathrm{PG}}$.
- `hasLaw_neg_two_mul_log_uniform`, `hasLaw_neg_two_mul_sum_log_uniform`,
  `measureReal_fisherStatistic_ge_eq`: distributional proof that $-2 \ln Q \sim \chi^2_2$ and
  $-2 \sum_{i=1}^M \ln Q_i \sim \chi^2_{2M}$ for i.i.d. uniform $[0, 1]$ variables
  (`TauCeti.Probability.uniformMeasure 0 1`, `ProbabilityTheory.cond volume` on `Ioo 0 1`/`Icc 0 1`,
  and `MeasureTheory.pdf.IsUniform`), yielding the exact null tail probability.
- `markovLogLikelihood`, `aicScore`, `bicScore`, `aicMemoryEstimator`, `bicMemoryEstimator`,
  `bicMemoryEstimator_le_aicMemoryEstimator`: Markov log-likelihood, AIC/BIC scores and minimizers,
  and $\hat{m}^{\mathrm{BIC}} \le \hat{m}^{\mathrm{AIC}}$ for $L \ge 2$ and $N \ge 8$.
- `rainOccurrence`, `ensembleTotalLength`, `hasSufficientPrecipitationData`,
  `ensembleBlockCount`, `ensembleEmpBlockProb`, `ensembleEmpTransProb`, `bootstrapMean`,
  `bootstrapStd`: $0.1\,\mathrm{mm}$ binary dry/wet discretization, multi-year station-month
  ensemble estimators, and bootstrap mean $\bar{\mathcal{G}}_u$ and sample standard deviation $s_u$.

## Source correspondence

From `main_v1.tex` (`arXiv:2510.11276v2`): Sections III–IV.B,
Eqs. (17)–(31), and Appendix C (`\label{app:fisher}`), Eqs. (C1)–(C10).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Finset
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_11276

/-! ### Empirical block counts, probabilities, and predictability gain -/

section EmpiricalEstimators

variable {α : Type*}

/-- Overlapping subblock of length `r` extracted from `S : Fin N → α` starting at index `t`. -/
def subblock {N : ℕ} (S : Fin N → α) (r : ℕ) (t : Fin (N + 1 - r)) : Fin r → α :=
  fun i ↦ S ⟨t.1 + i.1, by omega⟩
/-- Definitional expansion of `subblock`. -/
lemma subblock_def {N : ℕ} (S : Fin N → α) (r : ℕ) (t : Fin (N + 1 - r)) :
    subblock S r t = fun i ↦ S ⟨t.1 + i.1, by omega⟩ := rfl
/-- Pointwise evaluation of `subblock`. -/
@[simp, grind =]
lemma subblock_apply {N : ℕ} (S : Fin N → α) (r : ℕ) (t : Fin (N + 1 - r)) (i : Fin r) :
    subblock S r t i = S ⟨t.1 + i.1, by omega⟩ := rfl

/-- Number of occurrences of the length-`r` word `w` as a contiguous subblock of `S`. -/
def blockCount {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) : ℕ :=
  #{t : Fin (N + 1 - r) | subblock S r t = w}
/-- Definitional expansion of `blockCount`. -/
lemma blockCount_def {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) :
    blockCount S r w = #{t : Fin (N + 1 - r) | subblock S r t = w} := rfl

/-- The count of any word `w` is at most the number of overlapping subblocks `N + 1 - r`. -/
theorem blockCount_le {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) :
    blockCount S r w ≤ N + 1 - r :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (N + 1 - r))

/-- The sum of empirical block counts over all length-`r` words equals `N + 1 - r`. -/
theorem sum_blockCount_eq {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (r : ℕ) :
    ∑ w : Fin r → α, blockCount S r w = N + 1 - r := by
  simp_rw [blockCount_def]
  rw [← Finset.card_eq_sum_card_fiberwise (f := subblock S r)
    (fun t _ ↦ Finset.mem_univ (subblock S r t)), Finset.card_fin]

/-- Empirical probability of observing the length-`r` block `w` in `S`. -/
def empBlockProb {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) : ℝ :=
  (blockCount S r w : ℝ) / ((N + 1 - r : ℕ) : ℝ)
/-- Definitional expansion of `empBlockProb`. -/
lemma empBlockProb_def {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) :
    empBlockProb S r w = (blockCount S r w : ℝ) / ((N + 1 - r : ℕ) : ℝ) := rfl

/-- Empirical block probabilities are nonnegative. -/
theorem empBlockProb_nonneg {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) :
    0 ≤ empBlockProb S r w := by rw [empBlockProb_def]; positivity

/-- Empirical block probabilities are bounded above by `1`. -/
theorem empBlockProb_le_one {N : ℕ} [DecidableEq α] (S : Fin N → α) (r : ℕ) (w : Fin r → α) :
    empBlockProb S r w ≤ 1 := by
  rw [empBlockProb_def]
  rcases eq_or_ne (N + 1 - r) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast blockCount_le S r w

/-- Empirical block probabilities over all length-`r` words sum to `1` whenever `r ≤ N`. -/
theorem sum_empBlockProb_eq_one {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) {r : ℕ} (hr : r ≤ N) : ∑ w : Fin r → α, empBlockProb S r w = 1 := by
  simp_rw [empBlockProb_def]; rw [← Finset.sum_div]
  have hsum : ∑ w : Fin r → α, (blockCount S r w : ℝ) = ((N + 1 - r : ℕ) : ℝ) := by
    exact_mod_cast sum_blockCount_eq S r
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Empirical $u$th-order conditional transition probability $\hat{p}(y \mid w)$ estimated from
length-`(u + 1)` subblock counts in `S`. -/
def empTransProb {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (u : ℕ) (w : Fin u → α) (y : α) : ℝ :=
  (blockCount S (u + 1) (Fin.snoc w y) : ℝ) /
    (∑ l : α, (blockCount S (u + 1) (Fin.snoc w l) : ℝ))
/-- Definitional expansion of `empTransProb`. -/
lemma empTransProb_def {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (u : ℕ) (w : Fin u → α) (y : α) :
    empTransProb S u w y = (blockCount S (u + 1) (Fin.snoc w y) : ℝ) /
      (∑ l : α, (blockCount S (u + 1) (Fin.snoc w l) : ℝ)) := rfl

/-- Empirical conditional transition probabilities are nonnegative. -/
theorem empTransProb_nonneg {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (u : ℕ) (w : Fin u → α) (y : α) :
    0 ≤ empTransProb S u w y := by rw [empTransProb_def]; positivity

/-- Empirical conditional transition probabilities are bounded above by `1`. -/
theorem empTransProb_le_one {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (u : ℕ) (w : Fin u → α) (y : α) : empTransProb S u w y ≤ 1 := by
  rw [empTransProb_def]
  set d : ℝ := ∑ l : α, (blockCount S (u + 1) (Fin.snoc w l) : ℝ)
  rcases le_or_gt d 0 with hd | hd
  · simp [le_antisymm hd (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  · rw [div_le_one hd]
    exact Finset.single_le_sum (f := fun l : α ↦ (blockCount S (u + 1) (Fin.snoc w l) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ y)

/-- Empirical conditional transition probabilities given prefix `w` sum to `1` whenever `w` has at
least one observed successor in `S`. -/
theorem sum_empTransProb_eq_one {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (u : ℕ) (w : Fin u → α)
    (hpos : 0 < ∑ l : α, (blockCount S (u + 1) (Fin.snoc w l) : ℝ)) :
    ∑ y : α, empTransProb S u w y = 1 := by
  simp_rw [empTransProb_def]; rw [← Finset.sum_div, div_self hpos.ne']

/-- Maximum reliable block length $r_{\mathrm{max}} = \lfloor \ln N / \ln L \rfloor$ avoiding
undersampling when $L^r \le N$. -/
def maxReliableBlockLen (N L : ℕ) : ℕ := Nat.floor (Real.log N / Real.log L)
/-- Definitional expansion of `maxReliableBlockLen`. -/
lemma maxReliableBlockLen_def (N L : ℕ) :
    maxReliableBlockLen N L = Nat.floor (Real.log N / Real.log L) := rfl

/-- For `1 ≤ N` and `2 ≤ L`, a block length `k` satisfies `L ^ k ≤ N` if and only if
`k ≤ maxReliableBlockLen N L`. -/
theorem pow_le_iff_le_maxReliableBlockLen {N L k : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    L ^ k ≤ N ↔ k ≤ maxReliableBlockLen N L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hdiv : 0 ≤ Real.log N / Real.log L :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) hlogL.le
  rw [maxReliableBlockLen_def, Nat.le_floor_iff hdiv, le_div_iff₀ hlogL,
    ← Real.log_pow, Real.log_le_log_iff (pow_pos (zero_lt_one.trans hL1) k) hNpos]
  exact_mod_cast Iff.rfl

/-- For `1 ≤ N` and `2 ≤ L`, the total alphabet block count `L ^ maxReliableBlockLen N L` does not
exceed the sample length `N`. -/
theorem pow_maxReliableBlockLen_le {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    L ^ maxReliableBlockLen N L ≤ N := (pow_le_iff_le_maxReliableBlockLen hN hL).mpr le_rfl

/-- Maximum reliable Markov order $u_{\mathrm{max}} = r_{\mathrm{max}} - 2$ for empirical
predictability gain estimation. -/
def maxReliableOrder (N L : ℕ) : ℕ := maxReliableBlockLen N L - 2
/-- Definitional expansion of `maxReliableOrder`. -/
lemma maxReliableOrder_def (N L : ℕ) : maxReliableOrder N L = maxReliableBlockLen N L - 2 := rfl

/-- Benchmark values of `maxReliableOrder` for binary sequences (`L = 2`) of lengths `100`, `200`,
and `300`. -/
theorem maxReliableOrder_binary_benchmarks :
    maxReliableOrder 100 2 = 4 ∧ maxReliableOrder 200 2 = 5 ∧ maxReliableOrder 300 2 = 6 := by
  have hbound : ∀ N k : ℕ, 1 ≤ N → 2 ^ k ≤ N → N < 2 ^ (k + 1) →
      maxReliableBlockLen N 2 = k := fun N k hN hle hlt ↦ le_antisymm
    (by rw [← Nat.lt_succ_iff, ← not_le, ← pow_le_iff_le_maxReliableBlockLen hN le_rfl]; omega)
    ((pow_le_iff_le_maxReliableBlockLen hN le_rfl).mp hle)
  simp [maxReliableOrder_def, hbound 100 6 (by norm_num) (by norm_num) (by norm_num),
    hbound 200 7 (by norm_num) (by norm_num) (by norm_num),
    hbound 300 8 (by norm_num) (by norm_num) (by norm_num)]

/-- Empirical plug-in block Shannon entropy $\hat{H}_r[S]$ of block length `r`. -/
def empBlockEntropy {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (r : ℕ) : ℝ :=
  -∑ w : Fin r → α, empBlockProb S r w * Real.log (empBlockProb S r w)
/-- Definitional expansion of `empBlockEntropy`. -/
lemma empBlockEntropy_def {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (r : ℕ) :
    empBlockEntropy S r =
      -∑ w : Fin r → α, empBlockProb S r w * Real.log (empBlockProb S r w) := rfl

/-- Empirical block entropy at block length `0` vanishes (`\hat{H}_0[S] = 0`). -/
@[simp]
theorem empBlockEntropy_zero {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) :
    empBlockEntropy S 0 = 0 := by
  rw [empBlockEntropy_def]
  have hprob : ∀ w : Fin 0 → α, empBlockProb S 0 w = 1 := fun w ↦ by
    rw [empBlockProb_def, blockCount_def]
    have hfilt : (Finset.univ.filter fun t : Fin (N + 1 - 0) ↦ subblock S 0 t = w) =
        Finset.univ := by ext t; simp [Subsingleton.elim (subblock S 0 t) w]
    rw [hfilt, Finset.card_fin, Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))]
  simp [hprob]

/-- Empirical block entropy is nonnegative. -/
theorem empBlockEntropy_nonneg {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (r : ℕ) :
    0 ≤ empBlockEntropy S r := by
  rw [empBlockEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun w _ ↦ ?_
  have h0 : 0 ≤ empBlockProb S r w := empBlockProb_nonneg S r w
  rcases eq_or_lt_of_le h0 with hp0 | hppos
  · simp [← hp0]
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos hppos.le (empBlockProb_le_one S r w))

/-- Empirical predictability gain $\hat{\mathcal{G}}_u = -(\hat{H}_{u+2} - 2\hat{H}_{u+1} +
\hat{H}_u)$ computed from a block-entropy estimator sequence `Hhat`. -/
def empPredictabilityGain (Hhat : ℕ → ℝ) (u : ℕ) : ℝ :=
  -(Hhat (u + 2) - 2 * Hhat (u + 1) + Hhat u)
/-- Definitional expansion of `empPredictabilityGain`. -/
lemma empPredictabilityGain_def (Hhat : ℕ → ℝ) (u : ℕ) :
    empPredictabilityGain Hhat u = -(Hhat (u + 2) - 2 * Hhat (u + 1) + Hhat u) := rfl

/-- At order `u = 0`, any block-entropy estimator satisfying `Hhat 0 = 0` yields
`\hat{\mathcal{G}}_0 = -(\hat{H}_2 - 2 \hat{H}_1)`. -/
theorem empPredictabilityGain_zero_of_zero {Hhat : ℕ → ℝ} (h0 : Hhat 0 = 0) :
    empPredictabilityGain Hhat 0 = -(Hhat 2 - 2 * Hhat 1) := by
  rw [empPredictabilityGain_def, h0]; ring

/-- Partial sums of `empPredictabilityGain` telescope into first discrete entropy differences. -/
theorem sum_empPredictabilityGain (Hhat : ℕ → ℝ) (k : ℕ) :
    ∑ u ∈ Finset.range k, empPredictabilityGain Hhat u =
      (Hhat 1 - Hhat 0) - (Hhat (k + 1) - Hhat k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, empPredictabilityGain_def]; ring

end EmpiricalEstimators

/-! ### Bootstrap p-value and multiple-testing Type I error inflation -/

section BootstrapAndFWER

/-- Empirical bootstrap p-value $\hat{q}_u^{(\eta)}$ counting the proportion of `K` bootstrap
replicates with statistic at least `gObs`. -/
def bootstrapPValue {K : ℕ} (gObs : ℝ) (gBoot : Fin K → ℝ) : ℝ :=
  (#{k : Fin K | gBoot k ≥ gObs} : ℝ) / (K : ℝ)
/-- Definitional expansion of `bootstrapPValue`. -/
lemma bootstrapPValue_def {K : ℕ} (gObs : ℝ) (gBoot : Fin K → ℝ) :
    bootstrapPValue gObs gBoot = (#{k : Fin K | gBoot k ≥ gObs} : ℝ) / (K : ℝ) := rfl

/-- Empirical bootstrap p-values are nonnegative. -/
theorem bootstrapPValue_nonneg {K : ℕ} (gObs : ℝ) (gBoot : Fin K → ℝ) :
    0 ≤ bootstrapPValue gObs gBoot := by rw [bootstrapPValue_def]; positivity

/-- Empirical bootstrap p-values are bounded above by `1`. -/
theorem bootstrapPValue_le_one {K : ℕ} (gObs : ℝ) (gBoot : Fin K → ℝ) :
    bootstrapPValue gObs gBoot ≤ 1 := by
  rw [bootstrapPValue_def]
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)

/-- Number of individual null hypotheses $M^{(\eta)} = u_{\mathrm{max}} - \eta + 1$ tested under
the global null hypothesis $\mathbf{N}^{(\eta)}$. -/
def numTestsFrom (uMax eta : ℕ) : ℕ := uMax + 1 - eta
/-- Definitional expansion of `numTestsFrom`. -/
lemma numTestsFrom_def (uMax eta : ℕ) : numTestsFrom uMax eta = uMax + 1 - eta := rfl

/-- When `eta ≤ uMax`, `numTestsFrom uMax eta` equals `uMax - eta + 1`. -/
lemma numTestsFrom_eq_sub_add_one {uMax eta : ℕ} (h : eta ≤ uMax) :
    numTestsFrom uMax eta = uMax - eta + 1 := by rw [numTestsFrom_def]; omega

/-- Family-wise Type I error probability $1 - (1 - \alpha)^M$ across `M` independent tests at
nominal level `α`. -/
def familyWiseErrorRate (α : ℝ) (M : ℕ) : ℝ := 1 - (1 - α) ^ M
/-- Definitional expansion of `familyWiseErrorRate`. -/
lemma familyWiseErrorRate_def (α : ℝ) (M : ℕ) : familyWiseErrorRate α M = 1 - (1 - α) ^ M := rfl

/-- For `M = 0` tests, the family-wise error rate is `0`. -/
@[simp]
theorem familyWiseErrorRate_zero (α : ℝ) : familyWiseErrorRate α 0 = 0 := by
  simp [familyWiseErrorRate_def]

/-- For `M = 1` test, the family-wise error rate equals `α`. -/
@[simp]
theorem familyWiseErrorRate_one (α : ℝ) : familyWiseErrorRate α 1 = α := by
  simp [familyWiseErrorRate_def]

/-- For `α ∈ [0, 1]`, the family-wise error rate is nonnegative. -/
theorem familyWiseErrorRate_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (M : ℕ) :
    0 ≤ familyWiseErrorRate α M := by
  rw [familyWiseErrorRate_def, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 h0)

/-- For `α ≤ 1`, the family-wise error rate is at most `1`. -/
theorem familyWiseErrorRate_le_one {α : ℝ} (h1 : α ≤ 1) (M : ℕ) :
    familyWiseErrorRate α M ≤ 1 := by
  rw [familyWiseErrorRate_def, sub_le_self_iff]; exact pow_nonneg (sub_nonneg.mpr h1) M

/-- For `α ∈ (0, 1)`, the family-wise error rate is strictly increasing in the number of tests. -/
theorem strictMono_familyWiseErrorRate {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    StrictMono (familyWiseErrorRate α) := fun _ _ hmn ↦ by
  rw [familyWiseErrorRate_def, familyWiseErrorRate_def]
  linarith [pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr h1) (sub_lt_self 1 h0) hmn]

/-- At significance level `α = 0.05` and `M = 5` independent tests, the family-wise error rate
exceeds `22%`. -/
theorem familyWiseErrorRate_example : familyWiseErrorRate (1 / 20) 5 > 22 / 100 := by
  norm_num [familyWiseErrorRate_def]

/-- For `M` independent events of common probability `α` under a probability measure `μ`, the
probability that at least one occurs is `familyWiseErrorRate α M`. -/
theorem measureReal_iUnion_eq_familyWiseErrorRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} {E : Fin M → Set Ω}
    (hmeas : ∀ i, MeasurableSet (E i)) (hindep : iIndepSet E μ)
    {α : ℝ} (hprob : ∀ i, μ.real (E i) = α) :
    μ.real (⋃ i, E i) = familyWiseErrorRate α M := by
  have hmeas_union : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hmeas
  have hcompl_eq : (⋃ i, E i)ᶜ = ⋂ i ∈ (Finset.univ : Finset (Fin M)), (E i)ᶜ := by ext ω; simp
  have hgen : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      (E i)ᶜ ∈ {s | MeasurableSet[MeasurableSpace.generateFrom {E i}] s} := fun i _ ↦
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl
  have hindep_prod := hindep.iIndepSets'.meas_biInter Finset.univ hgen
  rw [ae_dirac_eq, Filter.eventually_pure] at hindep_prod
  simp only [Kernel.const_apply] at hindep_prod
  have hcompl_real : μ.real (⋃ i, E i)ᶜ = (1 - α) ^ M := by
    rw [measureReal_def, hcompl_eq, hindep_prod, ENNReal.toReal_prod]
    trans ∏ _ : Fin M, (1 - α)
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hc : μ.real (E i)ᶜ = 1 - α := by
        rw [measureReal_compl (hmeas i), probReal_univ, hprob i]
      simpa [measureReal_def] using hc
    · simp
  have hmain : μ.real (⋃ i, E i)ᶜ = 1 - μ.real (⋃ i, E i) := by
    rw [measureReal_compl hmeas_union, probReal_univ]
  rw [familyWiseErrorRate_def]; linarith

end BootstrapAndFWER

/-! ### Fisher's combined p-value and Appendix C chi-squared derivation -/

section FisherMethod

/-- Real-valued probability density function of the chi-squared distribution with `df` degrees of
freedom. -/
def chiSquaredPDF (df t : ℝ) : ℝ := TauCeti.Probability.chiSquaredPDFReal df t
/-- Definitional expansion of `chiSquaredPDF`. -/
lemma chiSquaredPDF_def (df t : ℝ) :
    chiSquaredPDF df t = TauCeti.Probability.chiSquaredPDFReal df t := rfl

/-- Explicit formula for the chi-squared density with `2 * M` degrees of freedom (`1 ≤ M`) on
`t ≥ 0`. -/
theorem chiSquaredPDF_two_mul {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    chiSquaredPDF (2 * M) t =
      t ^ (M - 1) * Real.exp (-t / 2) / (2 ^ M * ((M - 1).factorial : ℝ)) := by
  rw [chiSquaredPDF_def, TauCeti.Probability.chiSquaredPDFReal_of_nonneg ht]
  have hhalf : (2 * (M : ℝ)) / 2 = (M : ℝ) := by ring
  have hsub : (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hM, Nat.cast_one]
  have hGamma : Real.Gamma (M : ℝ) = ((M - 1).factorial : ℝ) := by
    conv_lhs => rw [(Nat.sub_add_cancel hM).symm]
    push_cast; exact Real.Gamma_nat_eq_factorial (M - 1)
  rw [hhalf, hsub, Real.rpow_natCast, Real.rpow_natCast, hGamma]

/-- Lower-tail integral $I_M(x) = \int_0^{2x} f_{2M}(t)\,dt$ of the chi-squared distribution with
`2 * M` degrees of freedom. -/
def chiSquaredLowerTail (M : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * x), chiSquaredPDF (2 * M) t
/-- Definitional expansion of `chiSquaredLowerTail`. -/
lemma chiSquaredLowerTail_def (M : ℕ) (x : ℝ) :
    chiSquaredLowerTail M x = ∫ t in (0 : ℝ)..(2 * x), chiSquaredPDF (2 * M) t := rfl

/-- Substitution $t \mapsto 2s$ identifies $I_M(x)$ with the Erlang integral
$\frac{1}{(M-1)!} \int_0^x s^{M-1} e^{-s}\,ds$. -/
theorem chiSquaredLowerTail_eq_erlangIntegral {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    chiSquaredLowerTail M x =
      (((M - 1).factorial : ℝ))⁻¹ * ∫ s in (0 : ℝ)..x, s ^ (M - 1) * Real.exp (-s) := by
  rw [chiSquaredLowerTail_def]
  set f : ℝ → ℝ := fun t ↦ t ^ (M - 1) * Real.exp (-t / 2) / (2 ^ M * ((M - 1).factorial : ℝ))
  have hcongr : ∫ t in (0 : ℝ)..(2 * x), chiSquaredPDF (2 * M) t =
      ∫ t in (0 : ℝ)..(2 * x), f t := intervalIntegral.integral_congr fun t ht ↦
    chiSquaredPDF_two_mul hM (Set.uIcc_of_le (mul_nonneg two_pos.le hx) ▸ ht).1
  have hcomp := intervalIntegral.integral_comp_mul_left f two_ne_zero (a := 0) (b := x)
  rw [mul_zero] at hcomp
  have htwo_int : ∫ t in (0 : ℝ)..(2 * x), f t = 2 * ∫ s in (0 : ℝ)..x, f (2 * s) := by
    rw [hcomp, smul_eq_mul]; ring
  have hintegrand : (fun s : ℝ ↦ f (2 * s)) =
      fun s : ℝ ↦ (2 : ℝ)⁻¹ * (((M - 1).factorial : ℝ)⁻¹ * (s ^ (M - 1) * Real.exp (-s))) := by
    funext s; dsimp [f]
    have hpow2 : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel hM).symm]
      rw [pow_succ']
    have hexp : -(2 * s) / 2 = -s := by ring
    rw [mul_pow, hexp, hpow2]; field_simp [pow_ne_zero (M - 1) two_ne_zero]
  rw [hcongr, htwo_int, hintegrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Bridge identifying `chiSquaredLowerTail M x` with `TauCeti.regularizedGamma M x` for `1 ≤ M`
and `0 ≤ x`. -/
theorem chiSquaredLowerTail_eq_regularizedGamma {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    chiSquaredLowerTail M x = TauCeti.regularizedGamma M x := by
  rw [chiSquaredLowerTail_eq_erlangIntegral hM hx, TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hsub : (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hM, Nat.cast_one]
  have hGamma : Real.Gamma (M : ℝ) = ((M - 1).factorial : ℝ) := by
    conv_lhs => rw [(Nat.sub_add_cancel hM).symm]
    push_cast; exact Real.Gamma_nat_eq_factorial (M - 1)
  have hint : ∫ s in (0 : ℝ)..x, s ^ (M - 1) * Real.exp (-s) =
      ∫ s in (0 : ℝ)..x, s ^ ((M : ℝ) - 1) * Real.exp (-s) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [hsub, Real.rpow_natCast]
  rw [hint, hGamma, div_eq_inv_mul]

/-- Base case `M = 1`: $I_1(x) = 1 - e^{-x}$ for $x \ge 0$. -/
theorem chiSquaredLowerTail_one {x : ℝ} (hx : 0 ≤ x) :
    chiSquaredLowerTail 1 x = 1 - Real.exp (-x) := by
  rw [chiSquaredLowerTail_eq_regularizedGamma le_rfl hx, Nat.cast_one,
    TauCeti.regularizedGamma_one hx]

/-- Integration-by-parts recurrence for `chiSquaredLowerTail`:
$I_{M+1}(x) = -\frac{x^M}{M!} e^{-x} + I_M(x)$ for $M \ge 1$ and $x \ge 0$. -/
theorem chiSquaredLowerTail_succ {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    chiSquaredLowerTail (M + 1) x =
      -(x ^ M / (M.factorial : ℝ)) * Real.exp (-x) + chiSquaredLowerTail M x := by
  rw [chiSquaredLowerTail_eq_regularizedGamma (by omega) hx,
    chiSquaredLowerTail_eq_regularizedGamma hM hx, Nat.cast_succ,
    TauCeti.regularizedGamma_add_one (Nat.cast_pos.mpr hM) hx,
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  ring

/-- Closed-form finite-sum expansion of $I_M(x)$ for $M \ge 1$ and $x \ge 0$:
$I_M(x) = 1 - e^{-x} \sum_{j=0}^{M-1} \frac{x^j}{j!}$. -/
theorem chiSquaredLowerTail_eq_sum {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    chiSquaredLowerTail M x =
      1 - Real.exp (-x) * ∑ j ∈ Finset.range M, x ^ j / (j.factorial : ℝ) := by
  rw [chiSquaredLowerTail_eq_regularizedGamma hM hx, TauCeti.regularizedGamma_natCast (by omega) hx]

/-- Fisher's combined p-value $\hat{q} = z \sum_{j=0}^{M-1} \frac{(-\ln z)^j}{j!}$ where
$z = \prod_{i=1}^M q_i$ (defined as `1` when `M = 0`). -/
def fisherCombinedPValue {M : ℕ} (pvals : Fin M → ℝ) : ℝ :=
  if M = 0 then 1
  else let z := ∏ i, pvals i; z * ∑ j ∈ Finset.range M, (-Real.log z) ^ j / (j.factorial : ℝ)
/-- Definitional expansion of `fisherCombinedPValue`. -/
lemma fisherCombinedPValue_def {M : ℕ} (pvals : Fin M → ℝ) :
    fisherCombinedPValue pvals = if M = 0 then 1
      else let z := ∏ i, pvals i; z * ∑ j ∈ Finset.range M, (-Real.log z) ^ j / (j.factorial : ℝ) :=
  rfl

/-- For `1 ≤ M` and product $z = \prod_i q_i \in (0, 1]$, Fisher's combined p-value equals
$1 - I_M(-\ln z)$. -/
theorem fisherCombinedPValue_eq_one_sub_chiSquaredLowerTail {M : ℕ} (hM : 1 ≤ M)
    {pvals : Fin M → ℝ} (hz0 : 0 < ∏ i, pvals i) (hz1 : ∏ i, pvals i ≤ 1) :
    fisherCombinedPValue pvals = 1 - chiSquaredLowerTail M (-Real.log (∏ i, pvals i)) := by
  rw [fisherCombinedPValue_def, ite_eq_right (by omega : M ≠ 0)]
  set z : ℝ := ∏ i, pvals i
  have hx : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz0.le hz1)
  rw [chiSquaredLowerTail_eq_sum hM hx, neg_neg, Real.exp_log hz0]; ring

/-- When all individual p-values lie in `[0, 1]`, Fisher's combined p-value is nonnegative. -/
theorem fisherCombinedPValue_nonneg {M : ℕ} {pvals : Fin M → ℝ}
    (hp : ∀ i, pvals i ∈ Set.Icc 0 1) : 0 ≤ fisherCombinedPValue pvals := by
  rw [fisherCombinedPValue_def]
  split_ifs with hM
  · exact zero_le_one
  · set z : ℝ := ∏ i, pvals i
    have hz0 : 0 ≤ z := Finset.prod_nonneg fun i _ ↦ (hp i).1
    have hz1 : z ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (hp i).1) (fun i _ ↦ (hp i).2)
    have hx : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz0 hz1)
    exact mul_nonneg hz0 (Finset.sum_nonneg fun j _ ↦ by positivity)

/-- When all individual p-values lie in `[0, 1]`, Fisher's combined p-value is at most `1`. -/
theorem fisherCombinedPValue_le_one {M : ℕ} {pvals : Fin M → ℝ}
    (hp : ∀ i, pvals i ∈ Set.Icc 0 1) : fisherCombinedPValue pvals ≤ 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [fisherCombinedPValue_def]
  · set z : ℝ := ∏ i, pvals i
    have hz0 : 0 ≤ z := Finset.prod_nonneg fun i _ ↦ (hp i).1
    have hz1 : z ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (hp i).1) (fun i _ ↦ (hp i).2)
    rcases eq_or_lt_of_le hz0 with hz_eq | hz_pos
    · have hz' : (∏ i, pvals i) = 0 := hz_eq.symm
      rw [fisherCombinedPValue_def, ite_eq_right hM]; dsimp only; rw [hz']; simp
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
      rw [fisherCombinedPValue_eq_one_sub_chiSquaredLowerTail hM1 hz_pos hz1,
        chiSquaredLowerTail_eq_regularizedGamma hM1 (neg_nonneg.mpr (Real.log_nonpos hz0 hz1)),
        sub_le_self_iff]
      exact TauCeti.regularizedGamma_nonneg _ _

/-- If at least one individual p-value vanishes, Fisher's combined p-value vanishes. -/
theorem fisherCombinedPValue_zero_of_exists_zero {M : ℕ} (hM : 1 ≤ M)
    {pvals : Fin M → ℝ} (h0 : ∃ i, pvals i = 0) : fisherCombinedPValue pvals = 0 := by
  obtain ⟨i, hi⟩ := h0
  have hz : (∏ j, pvals j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [fisherCombinedPValue_def, ite_eq_right (by omega : M ≠ 0)]; dsimp only; rw [hz]; simp

/-- If every individual p-value equals `1`, Fisher's combined p-value equals `1`. -/
theorem fisherCombinedPValue_ones (M : ℕ) :
    fisherCombinedPValue (fun _ : Fin M ↦ (1 : ℝ)) = 1 := by
  rw [fisherCombinedPValue_def]
  split_ifs with hM
  · rfl
  · simp only [Finset.prod_const_one, Real.log_one, neg_zero, one_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; simp [hj0]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hM)) h0

/-! #### Distributional theorem for $-2 \sum_{i=1}^M \ln Q_i \sim \chi^2_{2M}$ -/

/-- The Lebesgue-conditioned uniform probability measure on `(0, 1)` coincides with
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem cond_volume_Ioo_zero_one_eq_uniformMeasure :
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo 0 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, inv_one, one_smul, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- The Lebesgue-conditioned uniform probability measure on `[0, 1]` coincides with
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem cond_volume_Icc_zero_one_eq_uniformMeasure :
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, inv_one, one_smul, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward by `x ↦ -2 * Real.log x` yields the
chi-squared law with `2` degrees of freedom. -/
theorem map_neg_two_mul_log_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ -2 * Real.log x) =
      TauCeti.Probability.chiSquaredMeasure 2 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  apply Measure.eq_of_cdf; ext t
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    TauCeti.Probability.chiSquaredMeasure_two,
    ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2) t, Measure.real,
    TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    have hinter : ((fun x : ℝ ↦ -2 * Real.log x) ⁻¹' Set.Iic t) ∩ Set.Ioc 0 1 =
        Set.Icc (Real.exp (-t / 2)) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
      refine ⟨fun ⟨hxle, hx0, hx1⟩ ↦ ⟨?_, hx1⟩, fun ⟨hexpx, hx1⟩ ↦ ?_⟩
      · rw [← Real.le_log_iff_exp_le hx0]; linarith
      · have hx0 : 0 < x := (Real.exp_pos (-t / 2)).trans_le hexpx
        exact ⟨by linarith [(Real.le_log_iff_exp_le hx0).mpr hexpx], hx0, hx1⟩
    have hexp_eq : -(1 / 2 * t) = -t / 2 := by ring
    rw [hinter, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))), hexp_eq]
  · rw [ite_eq_right ht]
    have ht_neg : t < 0 := lt_of_not_ge ht
    have hinter : ((fun x : ℝ ↦ -2 * Real.log x) ⁻¹' Set.Iic t) ∩ Set.Ioc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hxle hx0 hx1; linarith [Real.log_nonpos hx0.le hx1]
    rw [hinter]; simp

/-- If `Q` has the standard uniform distribution on `[0, 1]` under `μ`, then `-2 * Real.log (Q ω)`
has the chi-squared distribution with `2` degrees of freedom. -/
theorem hasLaw_neg_two_mul_log_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Ω → ℝ} (hQ : HasLaw Q (TauCeti.Probability.uniformMeasure 0 1) μ) :
    HasLaw (fun ω ↦ -2 * Real.log (Q ω)) (TauCeti.Probability.chiSquaredMeasure 2) μ := by
  rw [← map_neg_two_mul_log_uniformMeasure]
  exact (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ -2 * Real.log x).aemeasurable).comp hQ

/-- Equivalent form of `hasLaw_neg_two_mul_log_uniform` for `MeasureTheory.pdf.IsUniform` on
`Set.Ioo 0 1`. -/
theorem hasLaw_neg_two_mul_log_isUniform_Ioo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Ω → ℝ} (hQ : MeasureTheory.pdf.IsUniform Q (Set.Ioo (0 : ℝ) 1) μ) :
    HasLaw (fun ω ↦ -2 * Real.log (Q ω)) (TauCeti.Probability.chiSquaredMeasure 2) μ :=
  hasLaw_neg_two_mul_log_uniform (cond_volume_Ioo_zero_one_eq_uniformMeasure ▸ hQ)

/-- Equivalent form of `hasLaw_neg_two_mul_log_uniform` for `MeasureTheory.pdf.IsUniform` on
`Set.Icc 0 1`. -/
theorem hasLaw_neg_two_mul_log_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Ω → ℝ} (hQ : MeasureTheory.pdf.IsUniform Q (Set.Icc (0 : ℝ) 1) μ) :
    HasLaw (fun ω ↦ -2 * Real.log (Q ω)) (TauCeti.Probability.chiSquaredMeasure 2) μ :=
  hasLaw_neg_two_mul_log_uniform (cond_volume_Icc_zero_one_eq_uniformMeasure ▸ hQ)

/-- If `Q : Fin M → Ω → ℝ` are independent standard uniform `[0, 1]` random variables, then
`-2 * ∑ i, Real.log (Q i ω)` follows the chi-squared distribution with `2 * M` degrees of
freedom. -/
theorem hasLaw_neg_two_mul_sum_log_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {Q : Fin M → Ω → ℝ} (hindep : iIndepFun Q μ)
    (hQ : ∀ i, HasLaw (Q i) (TauCeti.Probability.uniformMeasure 0 1) μ) :
    HasLaw (fun ω ↦ -2 * ∑ i, Real.log (Q i ω))
      (TauCeti.Probability.chiSquaredMeasure (2 * M)) μ := by
  have hindep_chi : iIndepFun (fun i ω ↦ -2 * Real.log (Q i ω)) μ :=
    hindep.comp (fun _ ↦ fun x : ℝ ↦ -2 * Real.log x) (fun _ ↦ by fun_prop)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep_chi
    fun i ↦ hasLaw_neg_two_mul_log_uniform (hQ i)
  have hfn : (fun ω ↦ ∑ i : Fin M, -2 * Real.log (Q i ω)) =
      fun ω ↦ -2 * ∑ i : Fin M, Real.log (Q i ω) := funext fun ω ↦
    (Finset.mul_sum Finset.univ (fun i ↦ Real.log (Q i ω)) (-2)).symm
  have hdf : (∑ _ : Fin M, (2 : ℝ)) = 2 * M := by simp [mul_comm]
  rwa [hfn, hdf] at hsum

/-- Exact null tail probability of Fisher's statistic: for `M ≥ 1` i.i.d. uniform `[0, 1]`
p-values and observed product `z ∈ (0, 1]`, the probability that
`-2 * ∑ i, Real.log (Q i ω) ≥ -2 * Real.log z` equals
`z * ∑ j ∈ Finset.range M, (-Real.log z) ^ j / j!`. -/
theorem measureReal_fisherStatistic_ge_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {Q : Fin M → Ω → ℝ} (hindep : iIndepFun Q μ)
    (hQ : ∀ i, HasLaw (Q i) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    μ.real {ω | -2 * ∑ i, Real.log (Q i ω) ≥ -2 * Real.log z} =
      z * ∑ j ∈ Finset.range M, (-Real.log z) ^ j / (j.factorial : ℝ) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hk : (0 : ℝ) < 2 * M := by positivity
  have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk
  have hY := hasLaw_neg_two_mul_sum_log_uniform hindep hQ
  set Y : Ω → ℝ := fun ω ↦ -2 * ∑ i, Real.log (Q i ω)
  set y : ℝ := -2 * Real.log z
  have hmap_eq : μ.real (Y ⁻¹' Set.Ici y) = (μ.map Y).real (Set.Ici y) :=
    (map_measureReal_apply_of_aemeasurable hY.aemeasurable measurableSet_Ici).symm
  have hIio : (TauCeti.Probability.chiSquaredMeasure (2 * M)).real (Set.Iio y) =
      (TauCeti.Probability.chiSquaredMeasure (2 * M)).real (Set.Iic y) := by
    rw [← Set.Iio_union_right, measureReal_union
      (Set.disjoint_singleton_right.mpr (lt_irrefl y)) (measurableSet_singleton y)]
    simp [Measure.real]
  change μ.real (Y ⁻¹' Set.Ici y) = _
  rw [hmap_eq, hY.map_eq, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    hIio, ← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_chiSquaredMeasure_eq hk y]
  have hy_half : y / 2 = -Real.log z := by dsimp [y]; ring
  have hM_half : (2 * (M : ℝ)) / 2 = (M : ℝ) := by ring
  rw [hy_half, hM_half,
    TauCeti.regularizedGamma_natCast (by omega) (neg_nonneg.mpr (Real.log_nonpos hz0.le hz1)),
    neg_neg, Real.exp_log hz0]
  ring

/-- Non-vacuity witness on `(Fin M → ℝ, Measure.pi (fun _ ↦ uniformMeasure 0 1))` realizing
the i.i.d. uniform `[0, 1]` Fisher null distribution for any `1 ≤ M`. -/
theorem fisherStatistic_canonicalWitness {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    let μ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1
    let Q : Fin M → (Fin M → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ iIndepFun Q μ ∧
      (∀ i, HasLaw (Q i) (TauCeti.Probability.uniformMeasure 0 1) μ) ∧
      μ.real {ω | -2 * ∑ i, Real.log (Q i ω) ≥ -2 * Real.log z} =
        z * ∑ j ∈ Finset.range M, (-Real.log z) ^ j / (j.factorial : ℝ) := by
  intro μ Q
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hindep : iIndepFun Q μ := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hQ : ∀ i, HasLaw (Q i) (TauCeti.Probability.uniformMeasure 0 1) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq⟩
  exact ⟨inferInstance, hindep, hQ, measureReal_fisherStatistic_ge_eq hM hindep hQ hz0 hz1⟩

/-- Combined Fisher p-value $\hat{q}^{(\eta)}$ across orders
$u \in \{\eta, \ldots, u_{\mathrm{max}}\}$ from an empirical bootstrap p-value table `qBoot η u`. -/
def empCombinedPValue (uMax : ℕ) (qBoot : ℕ → ℕ → ℝ) (eta : ℕ) : ℝ :=
  fisherCombinedPValue (fun i : Fin (uMax + 1 - eta) ↦ qBoot eta (eta + i.1))
/-- Definitional expansion of `empCombinedPValue`. -/
lemma empCombinedPValue_def (uMax : ℕ) (qBoot : ℕ → ℕ → ℝ) (eta : ℕ) :
    empCombinedPValue uMax qBoot eta =
      fisherCombinedPValue (fun i : Fin (uMax + 1 - eta) ↦ qBoot eta (eta + i.1)) := rfl

/-- When `eta ≤ uMax`, the product in `empCombinedPValue` equals the product over
`Finset.Icc eta uMax`. -/
theorem empCombinedPValue_prod_eq_Icc {uMax eta : ℕ} (h : eta ≤ uMax) (qBoot : ℕ → ℕ → ℝ) :
    (∏ i : Fin (uMax + 1 - eta), qBoot eta (eta + i.1)) =
      ∏ u ∈ Finset.Icc eta uMax, qBoot eta u := by
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ qBoot eta (eta + j))]
  refine Finset.prod_bij (fun j _ ↦ eta + j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ hj ↦ by omega)
    (fun u hu ↦ ⟨u - eta, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hu; omega),
      by rw [Finset.mem_Icc] at hu; omega⟩)
    (fun _ _ ↦ rfl)

/-- Predictability-gain (PG) memory estimator $\hat{m}^{\mathrm{PG}}$ returning the smallest
candidate order `η ≤ uMax` with combined p-value `qComb η > alpha`, or `none` if all candidate
orders are rejected. -/
def pgMemoryEstimator (uMax : ℕ) (qComb : ℕ → ℝ) (alpha : ℝ) : Option ℕ :=
  ((Finset.range (uMax + 1)).filter fun η ↦ qComb η > alpha).min
/-- Definitional expansion of `pgMemoryEstimator`. -/
lemma pgMemoryEstimator_def (uMax : ℕ) (qComb : ℕ → ℝ) (alpha : ℝ) :
    pgMemoryEstimator uMax qComb alpha =
      ((Finset.range (uMax + 1)).filter fun η ↦ qComb η > alpha).min := rfl

/-- `pgMemoryEstimator` returns `none` if and only if every candidate order `η ≤ uMax` has
combined p-value at most `alpha`. -/
theorem pgMemoryEstimator_eq_none_iff (uMax : ℕ) (qComb : ℕ → ℝ) (alpha : ℝ) :
    pgMemoryEstimator uMax qComb alpha = none ↔ ∀ η ≤ uMax, qComb η ≤ alpha := by
  rw [pgMemoryEstimator_def]
  change ((Finset.range (uMax + 1)).filter fun η ↦ qComb η > alpha).min = (⊤ : WithTop ℕ) ↔
    ∀ η ≤ uMax, qComb η ≤ alpha
  rw [Finset.min_eq_top, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff, not_lt]

/-- `pgMemoryEstimator` returns `some η` if and only if `η ≤ uMax`, `qComb η > alpha`, and every
smaller order `η' < η` satisfies `qComb η' ≤ alpha`. -/
theorem pgMemoryEstimator_eq_some_iff (uMax : ℕ) (qComb : ℕ → ℝ) (alpha : ℝ) (η : ℕ) :
    pgMemoryEstimator uMax qComb alpha = some η ↔
      η ≤ uMax ∧ qComb η > alpha ∧ ∀ η' < η, qComb η' ≤ alpha := by
  set s := (Finset.range (uMax + 1)).filter fun η ↦ qComb η > alpha
  rcases s.eq_empty_or_nonempty with hs | hs
  · have hs_none : pgMemoryEstimator uMax qComb alpha = none := by
      rw [pgMemoryEstimator_def]; change s.min = (⊤ : WithTop ℕ); rw [Finset.min_eq_top]; exact hs
    rw [hs_none]
    refine ⟨by simp, ?_⟩
    rintro ⟨hη, hq, _⟩
    have hmem : η ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hη), hq⟩
    rw [hs] at hmem; exact absurd hmem (Finset.notMem_empty _)
  · have hs_coe : pgMemoryEstimator uMax qComb alpha = some (s.min' hs) := by
      rw [pgMemoryEstimator_def, ← Finset.coe_min' hs]; rfl
    rw [hs_coe, Option.some.injEq]
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem s hs)
    have hmin_le : s.min' hs ≤ uMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmin_mem.1)
    have hmin_q : qComb (s.min' hs) > alpha := hmin_mem.2
    constructor
    · rintro rfl
      refine ⟨hmin_le, hmin_q, fun η' hη' ↦ ?_⟩
      by_contra! hgt
      have hmem' : η' ∈ s := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hη'.le.trans hmin_le)), hgt⟩
      exact (not_le_of_gt hη') (Finset.min'_le s η' hmem')
    · rintro ⟨hη, hq, hmin⟩
      refine le_antisymm (Finset.min'_le s η
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hη), hq⟩)) ?_
      by_contra! hlt; exact (not_lt_of_ge (hmin (s.min' hs) hlt)) hmin_q

/-- Specification of `pgMemoryEstimator` when it detects a memory order `some η`. -/
theorem pgMemoryEstimator_spec {uMax : ℕ} {qComb : ℕ → ℝ} {alpha : ℝ} {η : ℕ}
    (h : pgMemoryEstimator uMax qComb alpha = some η) :
    η ≤ uMax ∧ qComb η > alpha ∧ ∀ η' < η, qComb η' ≤ alpha :=
  (pgMemoryEstimator_eq_some_iff uMax qComb alpha η).mp h

end FisherMethod

/-! ### AIC and BIC memory estimators -/

section AICAndBIC

variable {α : Type*}

/-- Empirical Markov log-likelihood $\hat{l}(\eta)$ of order `η` for a finite sequence `S`. -/
def markovLogLikelihood {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) : ℝ :=
  ∑ w : Fin η → α, ∑ y : α,
    (blockCount S (η + 1) (Fin.snoc w y) : ℝ) * Real.log (empTransProb S η w y)
/-- Definitional expansion of `markovLogLikelihood`. -/
lemma markovLogLikelihood_def {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) :
    markovLogLikelihood S η = ∑ w : Fin η → α, ∑ y : α,
      (blockCount S (η + 1) (Fin.snoc w y) : ℝ) * Real.log (empTransProb S η w y) := rfl

/-- The empirical Markov log-likelihood is always nonpositive. -/
theorem markovLogLikelihood_nonpos {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (η : ℕ) : markovLogLikelihood S η ≤ 0 := by
  rw [markovLogLikelihood_def]
  refine Finset.sum_nonpos fun w _ ↦ Finset.sum_nonpos fun y _ ↦ ?_
  have hc : (0 : ℝ) ≤ blockCount S (η + 1) (Fin.snoc w y) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le (empTransProb_nonneg S η w y) with hp0 | hppos
  · simp [← hp0]
  · exact mul_nonpos_of_nonneg_of_nonpos hc (Real.log_nonpos hppos.le (empTransProb_le_one S η w y))

/-- Reindexing `markovLogLikelihood` over full `(η + 1)`-tuples `Fin (η + 1) → α`. -/
theorem markovLogLikelihood_eq_sum_succ {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (η : ℕ) :
    markovLogLikelihood S η = ∑ v : Fin (η + 1) → α,
      (blockCount S (η + 1) v : ℝ) * Real.log (empTransProb S η (Fin.init v) (v (Fin.last η))) := by
  rw [markovLogLikelihood_def, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun p : (Fin η → α) × α ↦ Fin.snoc p.1 p.2
      invFun := fun v : Fin (η + 1) → α ↦ (Fin.init v, v (Fin.last η))
      left_inv := fun ⟨w, y⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun v ↦ Fin.snoc_init_self v }
    _ _ (fun ⟨w, y⟩ ↦ by simp [Fin.init_snoc])

/-- Akaike Information Criterion score $A(\eta) = -2\hat{l}(\eta) + 2 L^\eta (L - 1)$ for
order `η`. -/
def aicScore {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) : ℝ :=
  -2 * markovLogLikelihood S η + 2 * ((Fintype.card α : ℝ) ^ η * ((Fintype.card α : ℝ) - 1))
/-- Definitional expansion of `aicScore`. -/
lemma aicScore_def {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) :
    aicScore S η = -2 * markovLogLikelihood S η +
      2 * ((Fintype.card α : ℝ) ^ η * ((Fintype.card α : ℝ) - 1)) := rfl

/-- For a nonempty alphabet, the AIC score is nonnegative. -/
theorem aicScore_nonneg {N : ℕ} [Fintype α] [Nonempty α] [DecidableEq α]
    (S : Fin N → α) (η : ℕ) : 0 ≤ aicScore S η := by
  rw [aicScore_def]
  have hl : 0 ≤ -2 * markovLogLikelihood S η := by linarith [markovLogLikelihood_nonpos S η]
  have hL : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := α))
  positivity

/-- Bayesian Information Criterion score $B(\eta) = -2\hat{l}(\eta) + L^\eta (L - 1) \ln N$ for
order `η`. -/
def bicScore {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) : ℝ :=
  -2 * markovLogLikelihood S η +
    (Fintype.card α : ℝ) ^ η * ((Fintype.card α : ℝ) - 1) * Real.log N
/-- Definitional expansion of `bicScore`. -/
lemma bicScore_def {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) :
    bicScore S η = -2 * markovLogLikelihood S η +
      (Fintype.card α : ℝ) ^ η * ((Fintype.card α : ℝ) - 1) * Real.log N := rfl

/-- For `1 ≤ N` and a nonempty alphabet, the BIC score is nonnegative. -/
theorem bicScore_nonneg {N : ℕ} (hN : 1 ≤ N) [Fintype α] [Nonempty α] [DecidableEq α]
    (S : Fin N → α) (η : ℕ) : 0 ≤ bicScore S η := by
  rw [bicScore_def]
  have hl : 0 ≤ -2 * markovLogLikelihood S η := by linarith [markovLogLikelihood_nonpos S η]
  have hL : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := α))
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  positivity

/-- Exact penalty difference between BIC and AIC scores:
$B(\eta) - A(\eta) = L^\eta (L - 1) (\ln N - 2)$. -/
theorem bicScore_sub_aicScore {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (η : ℕ) :
    bicScore S η - aicScore S η =
      (Fintype.card α : ℝ) ^ η * ((Fintype.card α : ℝ) - 1) * (Real.log N - 2) := by
  rw [bicScore_def, aicScore_def]; ring

/-- Nonemptiness of the set of minimizers of `f : ℕ → ℝ` over `{0, ..., uMax}`. -/
lemma nonempty_minimizers_range (f : ℕ → ℝ) (uMax : ℕ) :
    ((Finset.range (uMax + 1)).filter fun η ↦ ∀ η' ≤ uMax, f η ≤ f η').Nonempty := by
  obtain ⟨η, hη, hmin⟩ := Finset.exists_min_image (Finset.range (uMax + 1)) f
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ uMax)⟩
  exact ⟨η, Finset.mem_filter.mpr
    ⟨hη, fun η' hη' ↦ hmin η' (Finset.mem_range.mpr (Nat.lt_succ_of_le hη'))⟩⟩

/-- AIC memory estimator
$\hat{m}^{\mathrm{AIC}} = \arg\min_{0 \le \eta \le u_{\mathrm{max}}} A(\eta)$. -/
def aicMemoryEstimator {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (uMax : ℕ) : ℕ :=
  ((Finset.range (uMax + 1)).filter fun η ↦ ∀ η' ≤ uMax, aicScore S η ≤ aicScore S η').min'
    (nonempty_minimizers_range (aicScore S) uMax)
/-- Definitional expansion of `aicMemoryEstimator`. -/
lemma aicMemoryEstimator_def {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (uMax : ℕ) :
    aicMemoryEstimator S uMax =
      ((Finset.range (uMax + 1)).filter fun η ↦ ∀ η' ≤ uMax, aicScore S η ≤ aicScore S η').min'
        (nonempty_minimizers_range (aicScore S) uMax) := rfl

/-- The AIC memory estimator lies in `[0, uMax]`. -/
theorem aicMemoryEstimator_le {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (uMax : ℕ) :
    aicMemoryEstimator S uMax ≤ uMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_minimizers_range (aicScore S) uMax))).1)

/-- The AIC memory estimator achieves the minimum AIC score over `0 ≤ η ≤ uMax`. -/
theorem aicScore_aicMemoryEstimator_le {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) {uMax η : ℕ} (hη : η ≤ uMax) :
    aicScore S (aicMemoryEstimator S uMax) ≤ aicScore S η :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_minimizers_range (aicScore S) uMax))).2 η hη

/-- BIC memory estimator
$\hat{m}^{\mathrm{BIC}} = \arg\min_{0 \le \eta \le u_{\mathrm{max}}} B(\eta)$. -/
def bicMemoryEstimator {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (uMax : ℕ) : ℕ :=
  ((Finset.range (uMax + 1)).filter fun η ↦ ∀ η' ≤ uMax, bicScore S η ≤ bicScore S η').min'
    (nonempty_minimizers_range (bicScore S) uMax)
/-- Definitional expansion of `bicMemoryEstimator`. -/
lemma bicMemoryEstimator_def {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (uMax : ℕ) :
    bicMemoryEstimator S uMax =
      ((Finset.range (uMax + 1)).filter fun η ↦ ∀ η' ≤ uMax, bicScore S η ≤ bicScore S η').min'
        (nonempty_minimizers_range (bicScore S) uMax) := rfl

/-- The BIC memory estimator lies in `[0, uMax]`. -/
theorem bicMemoryEstimator_le {N : ℕ} [Fintype α] [DecidableEq α] (S : Fin N → α) (uMax : ℕ) :
    bicMemoryEstimator S uMax ≤ uMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_minimizers_range (bicScore S) uMax))).1)

/-- The BIC memory estimator achieves the minimum BIC score over `0 ≤ η ≤ uMax`. -/
theorem bicScore_bicMemoryEstimator_le {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) {uMax η : ℕ} (hη : η ≤ uMax) :
    bicScore S (bicMemoryEstimator S uMax) ≤ bicScore S η :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_minimizers_range (bicScore S) uMax))).2 η hη

/-- For any nontrivial alphabet (`2 ≤ Fintype.card α`) and sample size `8 ≤ N` (where `ln N > 2`),
BIC penalizes higher orders strictly more strongly than AIC, so
`bicMemoryEstimator S uMax ≤ aicMemoryEstimator S uMax`. -/
theorem bicMemoryEstimator_le_aicMemoryEstimator {N : ℕ} [Fintype α] [DecidableEq α]
    (S : Fin N → α) (uMax : ℕ) (hL : 2 ≤ Fintype.card α) (hN : 8 ≤ N) :
    bicMemoryEstimator S uMax ≤ aicMemoryEstimator S uMax := by
  by_contra! hlt
  set ηA : ℕ := aicMemoryEstimator S uMax
  set ηB : ℕ := bicMemoryEstimator S uMax
  have haic := aicScore_aicMemoryEstimator_le S (bicMemoryEstimator_le S uMax)
  have hbic := bicScore_bicMemoryEstimator_le S (aicMemoryEstimator_le S uMax)
  have hexp2 : Real.exp 2 < 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog2 : 2 < Real.log N := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le (by exact_mod_cast hN))
  have hL1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 1 < Fintype.card α)
  have hdiff_lt : bicScore S ηA - aicScore S ηA < bicScore S ηB - aicScore S ηB := by
    rw [bicScore_sub_aicScore, bicScore_sub_aicScore]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hL1 hlt) (sub_pos.mpr hL1)) (sub_pos.mpr hlog2)
  linarith

end AICAndBIC

/-! ### Precipitation binary thresholding and ensemble bootstrap statistics -/

section PrecipitationEnsemble

variable {α : Type*}

/-- Binary daily precipitation occurrence indicator: dry (`0`) if total precipitation is strictly
less than `0.1` mm, and wet (`1`) otherwise. -/
def rainOccurrence (precipMm : ℝ) : Fin 2 := if precipMm < 1 / 10 then 0 else 1
/-- Definitional expansion of `rainOccurrence`. -/
lemma rainOccurrence_def (precipMm : ℝ) :
    rainOccurrence precipMm = if precipMm < 1 / 10 then 0 else 1 := rfl

/-- A day is classified as dry (`0`) if and only if precipitation is strictly below `0.1` mm. -/
@[simp, grind =]
theorem rainOccurrence_eq_zero_iff (precipMm : ℝ) :
    rainOccurrence precipMm = 0 ↔ precipMm < 1 / 10 := by
  rw [rainOccurrence_def]; split_ifs with h <;> simpa using h

/-- A day is classified as wet (`1`) if and only if precipitation is at least `0.1` mm. -/
@[simp, grind =]
theorem rainOccurrence_eq_one_iff (precipMm : ℝ) :
    rainOccurrence precipMm = 1 ↔ 1 / 10 ≤ precipMm := by
  rw [rainOccurrence_def]; split_ifs with h
  · simpa using not_le.mpr h
  · simpa using not_lt.mp h

/-- Total number of observed days across an ensemble `{S_1, ..., S_V}` of sequences of lengths
`N_1, ..., N_V`. -/
def ensembleTotalLength {V : ℕ} (N : Fin V → ℕ) : ℕ := ∑ v : Fin V, N v
/-- Definitional expansion of `ensembleTotalLength`. -/
lemma ensembleTotalLength_def {V : ℕ} (N : Fin V → ℕ) :
    ensembleTotalLength N = ∑ v : Fin V, N v := rfl

/-- Quality filter requiring at least `300` total available days for a station-month ensemble. -/
def hasSufficientPrecipitationData {V : ℕ} (N : Fin V → ℕ) : Prop := 300 ≤ ensembleTotalLength N
/-- Definitional expansion of `hasSufficientPrecipitationData`. -/
lemma hasSufficientPrecipitationData_def {V : ℕ} (N : Fin V → ℕ) :
    hasSufficientPrecipitationData N ↔ 300 ≤ ensembleTotalLength N := Iff.rfl

/-- Total count of length-`r` contiguous subblocks `w` across an ensemble `{S_1, ..., S_V}`. -/
def ensembleBlockCount {V : ℕ} {N : Fin V → ℕ} [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (r : ℕ) (w : Fin r → α) : ℕ := ∑ v : Fin V, blockCount (S v) r w
/-- Definitional expansion of `ensembleBlockCount`. -/
lemma ensembleBlockCount_def {V : ℕ} {N : Fin V → ℕ} [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (r : ℕ) (w : Fin r → α) :
    ensembleBlockCount S r w = ∑ v : Fin V, blockCount (S v) r w := rfl

/-- Summing `ensembleBlockCount` over all length-`r` words yields the total number of overlapping
length-`r` subblocks across the ensemble. -/
theorem sum_ensembleBlockCount_eq {V : ℕ} {N : Fin V → ℕ} [Fintype α] [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (r : ℕ) :
    ∑ w : Fin r → α, ensembleBlockCount S r w = ∑ v : Fin V, (N v + 1 - r) := by
  simp_rw [ensembleBlockCount_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ sum_blockCount_eq (S v) r

/-- Empirical block probability of `w` pooled across the sequence ensemble `{S_1, ..., S_V}`. -/
def ensembleEmpBlockProb {V : ℕ} {N : Fin V → ℕ} [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (r : ℕ) (w : Fin r → α) : ℝ :=
  (ensembleBlockCount S r w : ℝ) / ((∑ v : Fin V, (N v + 1 - r) : ℕ) : ℝ)
/-- Definitional expansion of `ensembleEmpBlockProb`. -/
lemma ensembleEmpBlockProb_def {V : ℕ} {N : Fin V → ℕ} [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (r : ℕ) (w : Fin r → α) :
    ensembleEmpBlockProb S r w =
      (ensembleBlockCount S r w : ℝ) / ((∑ v : Fin V, (N v + 1 - r) : ℕ) : ℝ) := rfl

/-- Pooled ensemble empirical block probabilities are nonnegative. -/
theorem ensembleEmpBlockProb_nonneg {V : ℕ} {N : Fin V → ℕ} [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (r : ℕ) (w : Fin r → α) :
    0 ≤ ensembleEmpBlockProb S r w := by rw [ensembleEmpBlockProb_def]; positivity

/-- Pooled ensemble empirical block probabilities sum to `1` whenever at least one sequence in the
ensemble has length at least `r`. -/
theorem sum_ensembleEmpBlockProb_eq_one {V : ℕ} {N : Fin V → ℕ} [Fintype α] [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) {r : ℕ} (hv : ∃ v : Fin V, r ≤ N v) :
    ∑ w : Fin r → α, ensembleEmpBlockProb S r w = 1 := by
  simp_rw [ensembleEmpBlockProb_def]; rw [← Finset.sum_div]
  have hsum : ∑ w : Fin r → α, (ensembleBlockCount S r w : ℝ) =
      ((∑ v : Fin V, (N v + 1 - r) : ℕ) : ℝ) := by exact_mod_cast sum_ensembleBlockCount_eq S r
  obtain ⟨v₀, hv₀⟩ := hv
  have hpos_nat : 0 < ∑ v : Fin V, (N v + 1 - r) := lt_of_lt_of_le (by omega)
    (Finset.single_le_sum (f := fun v : Fin V ↦ N v + 1 - r)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀))
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hpos_nat.ne')]

/-- Pooled empirical $u$th-order transition probability $\hat{p}(y \mid w)$ across the sequence
ensemble `{S_1, ..., S_V}`. -/
def ensembleEmpTransProb {V : ℕ} {N : Fin V → ℕ} [Fintype α] [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (u : ℕ) (w : Fin u → α) (y : α) : ℝ :=
  (ensembleBlockCount S (u + 1) (Fin.snoc w y) : ℝ) /
    (∑ l : α, (ensembleBlockCount S (u + 1) (Fin.snoc w l) : ℝ))
/-- Definitional expansion of `ensembleEmpTransProb`. -/
lemma ensembleEmpTransProb_def {V : ℕ} {N : Fin V → ℕ} [Fintype α] [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (u : ℕ) (w : Fin u → α) (y : α) :
    ensembleEmpTransProb S u w y =
      (ensembleBlockCount S (u + 1) (Fin.snoc w y) : ℝ) /
        (∑ l : α, (ensembleBlockCount S (u + 1) (Fin.snoc w l) : ℝ)) := rfl

/-- Pooled ensemble empirical transition probabilities are nonnegative. -/
theorem ensembleEmpTransProb_nonneg {V : ℕ} {N : Fin V → ℕ} [Fintype α] [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (u : ℕ) (w : Fin u → α) (y : α) :
    0 ≤ ensembleEmpTransProb S u w y := by rw [ensembleEmpTransProb_def]; positivity

/-- Pooled ensemble empirical transition probabilities sum to `1` when the denominator is
positive. -/
theorem sum_ensembleEmpTransProb_eq_one {V : ℕ} {N : Fin V → ℕ} [Fintype α] [DecidableEq α]
    (S : ∀ v, Fin (N v) → α) (u : ℕ) (w : Fin u → α)
    (hpos : 0 < ∑ l : α, (ensembleBlockCount S (u + 1) (Fin.snoc w l) : ℝ)) :
    ∑ y : α, ensembleEmpTransProb S u w y = 1 := by
  simp_rw [ensembleEmpTransProb_def]; rw [← Finset.sum_div, div_self hpos.ne']

/-- Sample mean $\bar{\mathcal{G}}_u = \frac{1}{K} \sum_{k=1}^K g_k$ across `K` bootstrap
replicates. -/
def bootstrapMean {K : ℕ} (g : Fin K → ℝ) : ℝ := (∑ k : Fin K, g k) / (K : ℝ)
/-- Definitional expansion of `bootstrapMean`. -/
lemma bootstrapMean_def {K : ℕ} (g : Fin K → ℝ) :
    bootstrapMean g = (∑ k : Fin K, g k) / (K : ℝ) := rfl

/-- The bootstrap mean of a constant replicate family `c` (`1 ≤ K`) equals `c`. -/
theorem bootstrapMean_const {K : ℕ} (hK : 1 ≤ K) (c : ℝ) :
    bootstrapMean (fun _ : Fin K ↦ c) = c := by
  rw [bootstrapMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (by omega))

/-- Unbiased sample standard deviation
$s_u = \sqrt{\frac{1}{K - 1} \sum_{k=1}^K (g_k - \bar{\mathcal{G}}_u)^2}$ across `K` bootstrap
replicates. -/
def bootstrapStd {K : ℕ} (g : Fin K → ℝ) : ℝ :=
  Real.sqrt ((∑ k : Fin K, (g k - bootstrapMean g) ^ 2) / ((K - 1 : ℕ) : ℝ))
/-- Definitional expansion of `bootstrapStd`. -/
lemma bootstrapStd_def {K : ℕ} (g : Fin K → ℝ) :
    bootstrapStd g =
      Real.sqrt ((∑ k : Fin K, (g k - bootstrapMean g) ^ 2) / ((K - 1 : ℕ) : ℝ)) := rfl

/-- The bootstrap sample standard deviation is nonnegative. -/
theorem bootstrapStd_nonneg {K : ℕ} (g : Fin K → ℝ) : 0 ≤ bootstrapStd g := Real.sqrt_nonneg _

/-- Squaring `bootstrapStd` recovers the unbiased sample variance. -/
theorem sq_bootstrapStd {K : ℕ} (g : Fin K → ℝ) :
    bootstrapStd g ^ 2 = (∑ k : Fin K, (g k - bootstrapMean g) ^ 2) / ((K - 1 : ℕ) : ℝ) := by
  rw [bootstrapStd_def]
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

/-- For `2 ≤ K`, squaring `bootstrapStd` expresses the denominator as `(K : ℝ) - 1`. -/
theorem sq_bootstrapStd_of_two_le {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ) :
    bootstrapStd g ^ 2 = (∑ k : Fin K, (g k - bootstrapMean g) ^ 2) / ((K : ℝ) - 1) := by
  rw [sq_bootstrapStd, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]

/-- The bootstrap sample standard deviation of a constant replicate family vanishes. -/
theorem bootstrapStd_const {K : ℕ} (c : ℝ) : bootstrapStd (fun _ : Fin K ↦ c) = 0 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [bootstrapStd_def]
  · simp [bootstrapStd_def, bootstrapMean_const (Nat.pos_of_ne_zero hK) c]

end PrecipitationEnsemble

end Papers.arxiv_2510_11276
