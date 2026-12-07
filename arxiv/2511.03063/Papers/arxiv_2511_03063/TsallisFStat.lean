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

public import Papers.arxiv_2511_03063.BinaryEntropy

/-!
# Tsallis $q$-Entropy F-Statistic, Jensen–Tsallis Bounds, and Reduction to $F_{\mathrm{ST}}$

Multi-population biallelic genetic differentiation for subpopulations indexed by a finite type
$\iota$ with probability weights $w \in \Delta(\iota)$ and subpopulation allele frequencies
$p_k \in [0, 1]$: pooled frequency $\bar{p} = \sum_k w_k p_k$, weighted variance
$\mathrm{Var}_w(p) = \sum_k w_k (p_k - \bar{p})^2$, Wright's heterozygosity partition and
fixation index $F_{\mathrm{ST}}$, per-locus total and within-subpopulation Tsallis entropies
$S_q^{\mathrm{total}}$ and $S_q^{\mathrm{within}}$, absolute $q$-differentiation
$\Delta_q = S_q^{\mathrm{total}} - S_q^{\mathrm{within}}$, relative $q$-statistic
$F_q = \Delta_q / S_q^{\mathrm{total}}$, and multi-locus micro-averaged $F_q$.

## Main declarations

- `pooledFreq`, `pooledFreq_mem_Icc`, `weightedAlleleVar`, `weightedAlleleVar_nonneg`.
- `totalHeterozygosity`, `withinHeterozygosity`, `wrightFst`,
  `totalHeterozygosity_sub_withinHeterozygosity`, `wrightFst_eq_var_div`.
- `totalTsallisEntropy`, `withinTsallisEntropy`, `absTsallisDiff`, `tsallisFStat`,
  `microAvgTsallisFStat`.
- `absTsallisDiff_nonneg`, `absTsallisDiff_le_totalTsallisEntropy`,
  `tsallisFStat_nonneg`, `tsallisFStat_le_one`,
  `microAvgTsallisFStat_nonneg`, `microAvgTsallisFStat_le_one`.
- `absTsallisDiff_eq_zero_iff`, `tsallisFStat_eq_zero_iff`, `tsallisFStat_eq_one_iff`.
- `absTsallisDiff_two_eq`, `tsallisFStat_two_eq_wrightFst`.

## Source correspondence

In `IEEE-conference-template-062824.tex` (`arXiv:2511.03063v2`):
- Eq. (2) (Wright's fixation index $F_{\mathrm{ST}}$ and weighted variance):
  `pooledFreq`, `weightedAlleleVar`, `totalHeterozygosity`, `withinHeterozygosity`,
  `wrightFst`, `totalHeterozygosity_sub_withinHeterozygosity`, `wrightFst_eq_var_div`.
- Section 3.1 ($S_q^{\mathrm{total}}(\ell)$ and $S_q^{\mathrm{within}}(\ell)$):
  `totalTsallisEntropy`, `withinTsallisEntropy`, `tendsto_totalTsallisEntropy_one`,
  `tendsto_withinTsallisEntropy_one`.
- Eqs. (5) & (6) (Section 3.2):
  `absTsallisDiff`, `tsallisFStat`, `microAvgTsallisFStat`, `tendsto_absTsallisDiff_one`,
  `tendsto_tsallisFStat_one`.
- Section 3.3, *Non-Negativity and Bounds* ($\Delta_q(\ell) \ge 0$ and $0 \le F_q(\ell) \le 1$):
  `withinTsallisEntropy_nonneg`, `totalTsallisEntropy_nonneg`, `absTsallisDiff_nonneg`,
  `absTsallisDiff_le_totalTsallisEntropy`, `tsallisFStat_nonneg`, `tsallisFStat_le_one`,
  `microAvgTsallisFStat_nonneg`, `microAvgTsallisFStat_le_one`,
  `absTsallisDiff_eq_zero_iff`, `tsallisFStat_eq_zero_iff`, `tsallisFStat_eq_one_iff`.
- Section 3.3, *Reductions to Canonical Measures ($q = 2$)*:
  `totalTsallisEntropy_two_eq`, `withinTsallisEntropy_two_eq`, `absTsallisDiff_two_eq`,
  `tsallisFStat_two_eq_wrightFst`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_03063

section PooledAndVariance

variable {ι : Type*}

/-- Marginal (pooled) allele frequency $\bar{p} = \sum_{k \in \iota} w_k p_k$. -/
@[nolint defsWithUnderscore]
def pooledFreq [Fintype ι] (w p : ι → ℝ) : ℝ := ∑ k : ι, w k * p k

/-- Definitional unfolding of `pooledFreq`. -/
lemma pooledFreq_def [Fintype ι] (w p : ι → ℝ) : pooledFreq w p = ∑ k : ι, w k * p k := by rfl

/-- Pooled frequency of a constant allele frequency $c$ under normalized weights is $c$. -/
theorem pooledFreq_const [Fintype ι] {w : ι → ℝ} (hw : ∑ k : ι, w k = 1) (c : ℝ) :
    pooledFreq w (fun _ ↦ c) = c := by
  rw [pooledFreq_def, ← Finset.sum_mul, hw, one_mul]

/-- Pooled allele frequency is non-negative when weights and frequencies are non-negative. -/
theorem pooledFreq_nonneg [Fintype ι] {w p : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hp : ∀ k, 0 ≤ p k) :
    0 ≤ pooledFreq w p :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hp k)

/-- Pooled allele frequency is at most $1$ when $w \in \Delta(\iota)$ and $p_k \le 1$. -/
theorem pooledFreq_le_one [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w) (hp : ∀ k, p k ≤ 1) :
    pooledFreq w p ≤ 1 := by
  calc
    pooledFreq w p = ∑ k : ι, w k * p k := pooledFreq_def w p
    _ ≤ ∑ k : ι, w k * 1 :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hp k) (hw.nonneg k)
    _ = 1 := by simp [hw.sum_eq_one]

/-- Pooled allele frequency lies in $[0, 1]$ whenever $w \in \Delta(\iota)$ and
$p_k \in [0, 1]$ for all $k$. -/
theorem pooledFreq_mem_Icc [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    pooledFreq w p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pooledFreq_nonneg hw.nonneg fun k ↦ (hp k).1, pooledFreq_le_one hw fun k ↦ (hp k).2⟩

/-- Under strictly positive weights $w \in \Delta(\iota)$, $\bar{p} = 0$ iff every $p_k = 0$. -/
theorem pooledFreq_eq_zero_iff [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hwpos : ∀ k, 0 < w k) (hp : ∀ k, 0 ≤ p k) :
    pooledFreq w p = 0 ↔ ∀ k, p k = 0 := by
  rw [pooledFreq_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hw.nonneg k) (hp k)]
  refine forall_congr' fun k ↦ ?_
  simp [(hwpos k).ne']

/-- Under strictly positive weights $w \in \Delta(\iota)$, $\bar{p} = 1$ iff every $p_k = 1$. -/
theorem pooledFreq_eq_one_iff [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hwpos : ∀ k, 0 < w k) (hp : ∀ k, p k ≤ 1) :
    pooledFreq w p = 1 ↔ ∀ k, p k = 1 := by
  have hdiff : 1 - pooledFreq w p = pooledFreq w (fun k ↦ 1 - p k) := by
    rw [pooledFreq_def, pooledFreq_def]
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hw.sum_eq_one]
  constructor
  · intro h1 k
    have hz : pooledFreq w (fun j ↦ 1 - p j) = 0 := by linarith
    have hk := (pooledFreq_eq_zero_iff hw hwpos fun j ↦ sub_nonneg.mpr (hp j)).mp hz k
    linarith
  · intro hall
    have hz : pooledFreq w (fun j ↦ 1 - p j) = 0 :=
      (pooledFreq_eq_zero_iff hw hwpos fun j ↦ sub_nonneg.mpr (hp j)).mpr fun j ↦ by
        rw [hall j, sub_self]
    linarith

/-- Weighted allele-frequency variance across subpopulations:
$\mathrm{Var}_w(p) = \sum_{k \in \iota} w_k (p_k - \bar{p})^2$. -/
@[nolint defsWithUnderscore]
def weightedAlleleVar [Fintype ι] (w p : ι → ℝ) : ℝ :=
  ∑ k : ι, w k * (p k - pooledFreq w p) ^ 2

/-- Definitional unfolding of `weightedAlleleVar`. -/
lemma weightedAlleleVar_def [Fintype ι] (w p : ι → ℝ) :
    weightedAlleleVar w p = ∑ k : ι, w k * (p k - pooledFreq w p) ^ 2 := by rfl

/-- Second-moment expansion $\mathrm{Var}_w(p) = \sum_k w_k p_k^2 - \bar{p}^2$ when
$\sum_k w_k = 1$. -/
theorem weightedAlleleVar_eq_sum_sq_sub [Fintype ι] {w : ι → ℝ} (hw : ∑ k : ι, w k = 1)
    (p : ι → ℝ) :
    weightedAlleleVar w p = (∑ k : ι, w k * p k ^ 2) - (pooledFreq w p) ^ 2 := by
  rw [weightedAlleleVar_def]
  have hexp : ∑ k : ι, w k * (p k - pooledFreq w p) ^ 2 =
      (∑ k : ι, w k * p k ^ 2) - 2 * pooledFreq w p * (∑ k : ι, w k * p k) +
        (pooledFreq w p) ^ 2 * (∑ k : ι, w k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, ← pooledFreq_def w p, hw]
  ring

/-- Weighted allele-frequency variance is non-negative for non-negative weights. -/
theorem weightedAlleleVar_nonneg [Fintype ι] {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (p : ι → ℝ) :
    0 ≤ weightedAlleleVar w p :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Under strictly positive weights, $\mathrm{Var}_w(p) = 0$ if and only if every subpopulation
has allele frequency equal to the pooled frequency $\bar{p}$. -/
theorem weightedAlleleVar_eq_zero_iff [Fintype ι] {w : ι → ℝ} (hwpos : ∀ k, 0 < w k)
    (p : ι → ℝ) :
    weightedAlleleVar w p = 0 ↔ ∀ k, p k = pooledFreq w p := by
  rw [weightedAlleleVar_def,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hwpos k).le (sq_nonneg _)]
  refine forall_congr' fun k ↦ ?_
  simp [(hwpos k).ne', sub_eq_zero]

/-! ### 1. Wright's heterozygosity partition and $F_{\mathrm{ST}}$ (Eq. 2) -/

/-- Total population expected heterozygosity $H_T = H_e(\bar{p}) = 2\bar{p}(1 - \bar{p})$. -/
@[nolint defsWithUnderscore]
def totalHeterozygosity [Fintype ι] (w p : ι → ℝ) : ℝ :=
  binaryHeterozygosity (pooledFreq w p)

/-- Definitional unfolding of `totalHeterozygosity`. -/
lemma totalHeterozygosity_def [Fintype ι] (w p : ι → ℝ) :
    totalHeterozygosity w p = binaryHeterozygosity (pooledFreq w p) := by rfl

/-- Mean within-subpopulation expected heterozygosity
$H_S = \sum_{k \in \iota} w_k H_e(p_k)$. -/
@[nolint defsWithUnderscore]
def withinHeterozygosity [Fintype ι] (w p : ι → ℝ) : ℝ :=
  ∑ k : ι, w k * binaryHeterozygosity (p k)

/-- Definitional unfolding of `withinHeterozygosity`. -/
lemma withinHeterozygosity_def [Fintype ι] (w p : ι → ℝ) :
    withinHeterozygosity w p = ∑ k : ι, w k * binaryHeterozygosity (p k) := by rfl

/-- Wright's biallelic fixation index $F_{\mathrm{ST}} = (H_T - H_S) / H_T$. -/
@[nolint defsWithUnderscore]
def wrightFst [Fintype ι] (w p : ι → ℝ) : ℝ :=
  (totalHeterozygosity w p - withinHeterozygosity w p) / totalHeterozygosity w p

/-- Definitional unfolding of `wrightFst`. -/
lemma wrightFst_def [Fintype ι] (w p : ι → ℝ) :
    wrightFst w p =
      (totalHeterozygosity w p - withinHeterozygosity w p) / totalHeterozygosity w p := by rfl

/-- Heterozygosity partition identity $H_T - H_S = 2\,\mathrm{Var}_w(p)$ from Eq. (2). -/
theorem totalHeterozygosity_sub_withinHeterozygosity [Fintype ι] {w : ι → ℝ}
    (hw : ∑ k : ι, w k = 1) (p : ι → ℝ) :
    totalHeterozygosity w p - withinHeterozygosity w p = 2 * weightedAlleleVar w p := by
  rw [totalHeterozygosity_def, withinHeterozygosity_def, weightedAlleleVar_eq_sum_sq_sub hw p,
    binaryHeterozygosity_def, pooledFreq_def]
  have hsum : ∑ k : ι, w k * binaryHeterozygosity (p k) =
      2 * (∑ k : ι, w k * p k) - 2 * (∑ k : ι, w k * p k ^ 2) := by
    simp only [binaryHeterozygosity_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- Wright's fixation index expressed via weighted variance:
$F_{\mathrm{ST}} = \mathrm{Var}_w(p) / (\bar{p}(1 - \bar{p}))$ when $H_T \ne 0$. -/
theorem wrightFst_eq_var_div [Fintype ι] {w : ι → ℝ} (hw : ∑ k : ι, w k = 1) (p : ι → ℝ) :
    wrightFst w p = weightedAlleleVar w p / (pooledFreq w p * (1 - pooledFreq w p)) := by
  rw [wrightFst_def, totalHeterozygosity_sub_withinHeterozygosity hw p,
    totalHeterozygosity_def, binaryHeterozygosity_def]
  have hden : 2 * pooledFreq w p * (1 - pooledFreq w p) =
      2 * (pooledFreq w p * (1 - pooledFreq w p)) := by ring
  rw [hden, mul_div_mul_left _ _ two_ne_zero]

end PooledAndVariance

/-! ### 2. Per-locus and multi-locus Tsallis $q$-entropy F-statistics -/

section TsallisFStatistic

variable {ι L : Type*}

/-- Per-locus total Tsallis $q$-entropy $S_q^{\mathrm{total}} = S_q(\mathrm{Bern}(\bar{p}))$. -/
@[nolint defsWithUnderscore]
def totalTsallisEntropy [Fintype ι] (q : ℝ) (w p : ι → ℝ) : ℝ :=
  binaryTsallisEntropy q (pooledFreq w p)

/-- Definitional unfolding of `totalTsallisEntropy`. -/
lemma totalTsallisEntropy_def [Fintype ι] (q : ℝ) (w p : ι → ℝ) :
    totalTsallisEntropy q w p = binaryTsallisEntropy q (pooledFreq w p) := by rfl

/-- Per-locus within-subpopulation Tsallis $q$-entropy
$S_q^{\mathrm{within}} = \sum_{k \in \iota} w_k S_q(\mathrm{Bern}(p_k))$. -/
@[nolint defsWithUnderscore]
def withinTsallisEntropy [Fintype ι] (q : ℝ) (w p : ι → ℝ) : ℝ :=
  ∑ k : ι, w k * binaryTsallisEntropy q (p k)

/-- Definitional unfolding of `withinTsallisEntropy`. -/
lemma withinTsallisEntropy_def [Fintype ι] (q : ℝ) (w p : ι → ℝ) :
    withinTsallisEntropy q w p = ∑ k : ι, w k * binaryTsallisEntropy q (p k) := by rfl

/-- Per-locus absolute $q$-differentiation (Jensen–Tsallis gap)
$\Delta_q = S_q^{\mathrm{total}} - S_q^{\mathrm{within}}$ (Eq. 5). -/
@[nolint defsWithUnderscore]
def absTsallisDiff [Fintype ι] (q : ℝ) (w p : ι → ℝ) : ℝ :=
  totalTsallisEntropy q w p - withinTsallisEntropy q w p

/-- Definitional unfolding of `absTsallisDiff`. -/
lemma absTsallisDiff_def [Fintype ι] (q : ℝ) (w p : ι → ℝ) :
    absTsallisDiff q w p = totalTsallisEntropy q w p - withinTsallisEntropy q w p := by rfl

/-- Per-locus relative Tsallis $q$-statistic
$F_q = \Delta_q / S_q^{\mathrm{total}}$ (Eq. 6). -/
@[nolint defsWithUnderscore]
def tsallisFStat [Fintype ι] (q : ℝ) (w p : ι → ℝ) : ℝ :=
  absTsallisDiff q w p / totalTsallisEntropy q w p

/-- Definitional unfolding of `tsallisFStat`. -/
lemma tsallisFStat_def [Fintype ι] (q : ℝ) (w p : ι → ℝ) :
    tsallisFStat q w p = absTsallisDiff q w p / totalTsallisEntropy q w p := by rfl

/-- Multi-locus micro-averaged Tsallis $q$-statistic across loci $\ell \in L$:
$F_q = \sum_{\ell \in L} \Delta_q(\ell) / \sum_{\ell \in L} S_q^{\mathrm{total}}(\ell)$. -/
@[nolint defsWithUnderscore]
def microAvgTsallisFStat [Fintype ι] [Fintype L] (q : ℝ) (w : ι → ℝ) (p : ι → L → ℝ) : ℝ :=
  (∑ ℓ : L, absTsallisDiff q w (fun k ↦ p k ℓ)) /
    (∑ ℓ : L, totalTsallisEntropy q w (fun k ↦ p k ℓ))

/-- Definitional unfolding of `microAvgTsallisFStat`. -/
lemma microAvgTsallisFStat_def [Fintype ι] [Fintype L] (q : ℝ) (w : ι → ℝ) (p : ι → L → ℝ) :
    microAvgTsallisFStat q w p =
      (∑ ℓ : L, absTsallisDiff q w (fun k ↦ p k ℓ)) /
        (∑ ℓ : L, totalTsallisEntropy q w (fun k ↦ p k ℓ)) := by rfl

/-- Continuity of $q \mapsto S_q^{\mathrm{total}}$ at $q = 1$. -/
theorem tendsto_totalTsallisEntropy_one [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ ↦ totalTsallisEntropy q w p) (𝓝 1)
      (𝓝 (totalTsallisEntropy 1 w p)) := by
  have hbar := pooledFreq_mem_Icc hw hp
  simpa only [totalTsallisEntropy_def, binaryTsallisEntropy_one] using
    tendsto_binaryTsallisEntropy_one hbar.1 hbar.2

/-- Continuity of $q \mapsto S_q^{\mathrm{within}}$ at $q = 1$. -/
theorem tendsto_withinTsallisEntropy_one [Fintype ι] {w p : ι → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ ↦ withinTsallisEntropy q w p) (𝓝 1)
      (𝓝 (withinTsallisEntropy 1 w p)) := by
  classical
  simp only [withinTsallisEntropy_def, binaryTsallisEntropy_one]
  suffices h : ∀ s : Finset ι,
      Tendsto (fun q : ℝ ↦ ∑ k ∈ s, w k * binaryTsallisEntropy q (p k)) (𝓝 1)
        (𝓝 (∑ k ∈ s, w k * binaryShannonEntropy (p k))) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (tendsto_const_nhds.mul (tendsto_binaryTsallisEntropy_one (hp a).1 (hp a).2)).add ih

/-- Continuity of $q \mapsto \Delta_q$ at $q = 1$. -/
theorem tendsto_absTsallisDiff_one [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ ↦ absTsallisDiff q w p) (𝓝 1) (𝓝 (absTsallisDiff 1 w p)) :=
  (tendsto_totalTsallisEntropy_one hw hp).sub (tendsto_withinTsallisEntropy_one hp)

/-- Continuity of $q \mapsto F_q$ at $q = 1$ whenever $S_1^{\mathrm{total}} \ne 0$. -/
theorem tendsto_tsallisFStat_one [Fintype ι] {w p : ι → ℝ} (hw : IsProbDist w)
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (hne : totalTsallisEntropy 1 w p ≠ 0) :
    Tendsto (fun q : ℝ ↦ tsallisFStat q w p) (𝓝 1) (𝓝 (tsallisFStat 1 w p)) :=
  (tendsto_absTsallisDiff_one hw hp).div (tendsto_totalTsallisEntropy_one hw hp) hne

/-! ### 3. Section 3.3: Non-negativity, $[0, 1]$ bounds, and equality rigidity -/

/-- Non-negativity of within-subpopulation Tsallis entropy $S_q^{\mathrm{within}} \ge 0$
for all $q > 0$, $w \in \Delta(\iota)$, and $p_k \in [0, 1]$. -/
theorem withinTsallisEntropy_nonneg [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ withinTsallisEntropy q w p :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hw.nonneg k) (binaryTsallisEntropy_nonneg hq (hp k).1 (hp k).2)

/-- Non-negativity of total Tsallis entropy $S_q^{\mathrm{total}} \ge 0$
for all $q > 0$, $w \in \Delta(\iota)$, and $p_k \in [0, 1]$. -/
theorem totalTsallisEntropy_nonneg [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ totalTsallisEntropy q w p := by
  have hbar := pooledFreq_mem_Icc hw hp
  exact binaryTsallisEntropy_nonneg hq hbar.1 hbar.2

/-- **Non-negativity of absolute $q$-differentiation (Section 3.3)**:
for all $q > 0$, $w \in \Delta(\iota)$, and $p_k \in [0, 1]$, $\Delta_q \ge 0$ by Jensen's
inequality applied to the concave function $S_q(\mathrm{Bern}(\cdot))$ on $[0, 1]$. -/
theorem absTsallisDiff_nonneg [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ absTsallisDiff q w p := by
  have hj := (concaveOn_binaryTsallisEntropy hq).le_map_sum
    (t := Finset.univ) (w := w) (p := p)
    (fun k _ ↦ hw.nonneg k) hw.sum_eq_one (fun k _ ↦ hp k)
  simp only [smul_eq_mul] at hj
  rw [absTsallisDiff_def, totalTsallisEntropy_def, withinTsallisEntropy_def, pooledFreq_def]
  linarith

/-- Upper bound $\Delta_q \le S_q^{\mathrm{total}}$ for all $q > 0$, $w \in \Delta(\iota)$, and
$p_k \in [0, 1]$. -/
theorem absTsallisDiff_le_totalTsallisEntropy [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    absTsallisDiff q w p ≤ totalTsallisEntropy q w p := by
  have hwithin := withinTsallisEntropy_nonneg hq hw hp
  rw [absTsallisDiff_def]
  linarith

/-- **Lower bound $0 \le F_q$ (Section 3.3)**: for all $q > 0$, $w \in \Delta(\iota)$, and
$p_k \in [0, 1]$, $0 \le F_q$. -/
theorem tsallisFStat_nonneg [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ tsallisFStat q w p :=
  div_nonneg (absTsallisDiff_nonneg hq hw hp) (totalTsallisEntropy_nonneg hq hw hp)

/-- **Upper bound $F_q \le 1$ (Section 3.3)**: for all $q > 0$, $w \in \Delta(\iota)$, and
$p_k \in [0, 1]$, $F_q \le 1$. -/
theorem tsallisFStat_le_one [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    tsallisFStat q w p ≤ 1 := by
  rw [tsallisFStat_def]
  exact div_le_one_of_le₀ (absTsallisDiff_le_totalTsallisEntropy hq hw hp)
    (totalTsallisEntropy_nonneg hq hw hp)

/-- Multi-locus micro-averaged $F_q$ is non-negative for all $q > 0$. -/
theorem microAvgTsallisFStat_nonneg [Fintype ι] [Fintype L] {q : ℝ} (hq : 0 < q)
    {w : ι → ℝ} {p : ι → L → ℝ} (hw : IsProbDist w)
    (hp : ∀ k ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ microAvgTsallisFStat q w p :=
  div_nonneg
    (Finset.sum_nonneg fun ℓ _ ↦ absTsallisDiff_nonneg hq hw fun k ↦ hp k ℓ)
    (Finset.sum_nonneg fun ℓ _ ↦ totalTsallisEntropy_nonneg hq hw fun k ↦ hp k ℓ)

/-- Multi-locus micro-averaged $F_q$ is at most $1$ for all $q > 0$. -/
theorem microAvgTsallisFStat_le_one [Fintype ι] [Fintype L] {q : ℝ} (hq : 0 < q)
    {w : ι → ℝ} {p : ι → L → ℝ} (hw : IsProbDist w)
    (hp : ∀ k ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    microAvgTsallisFStat q w p ≤ 1 :=
  div_le_one_of_le₀
    (Finset.sum_le_sum fun ℓ _ ↦ absTsallisDiff_le_totalTsallisEntropy hq hw fun k ↦ hp k ℓ)
    (Finset.sum_nonneg fun ℓ _ ↦ totalTsallisEntropy_nonneg hq hw fun k ↦ hp k ℓ)

/-- Under strictly positive weights $w_k > 0$ and order $q > 0$, $\Delta_q = 0$ if and only if
all subpopulations share identical allele frequency $p_k = \bar{p}$. -/
theorem absTsallisDiff_eq_zero_iff [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hwpos : ∀ k, 0 < w k) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    absTsallisDiff q w p = 0 ↔ ∀ k, p k = pooledFreq w p := by
  have heq := (strictConcaveOn_binaryTsallisEntropy hq).map_sum_eq_iff
    (t := Finset.univ) (w := w) (p := p)
    (fun k _ ↦ hwpos k) hw.sum_eq_one (fun k _ ↦ hp k)
  simp only [smul_eq_mul, Finset.mem_univ, forall_const] at heq
  rw [absTsallisDiff_def, sub_eq_zero, totalTsallisEntropy_def, withinTsallisEntropy_def,
    pooledFreq_def]
  exact heq

/-- Under strictly positive weights $w_k > 0$, order $q > 0$, and $S_q^{\mathrm{total}} > 0$,
$F_q = 0$ if and only if all subpopulations share identical allele frequency $p_k = \bar{p}$. -/
theorem tsallisFStat_eq_zero_iff [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hwpos : ∀ k, 0 < w k) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (htot : 0 < totalTsallisEntropy q w p) :
    tsallisFStat q w p = 0 ↔ ∀ k, p k = pooledFreq w p := by
  rw [tsallisFStat_def, div_eq_zero_iff, or_iff_left htot.ne']
  exact absTsallisDiff_eq_zero_iff hq hw hwpos hp

/-- Under strictly positive weights $w_k > 0$, order $q > 0$, and $S_q^{\mathrm{total}} > 0$,
$F_q = 1$ if and only if every subpopulation is fixed ($p_k = 0$ or $p_k = 1$). -/
theorem tsallisFStat_eq_one_iff [Fintype ι] {q : ℝ} (hq : 0 < q) {w p : ι → ℝ}
    (hw : IsProbDist w) (hwpos : ∀ k, 0 < w k) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (htot : 0 < totalTsallisEntropy q w p) :
    tsallisFStat q w p = 1 ↔ ∀ k, p k = 0 ∨ p k = 1 := by
  rw [tsallisFStat_def, div_eq_one_iff_eq htot.ne', absTsallisDiff_def, sub_eq_self,
    withinTsallisEntropy_def,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw.nonneg k) (binaryTsallisEntropy_nonneg hq (hp k).1 (hp k).2)]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun k ↦ ?_
  rw [mul_eq_zero, or_iff_right (hwpos k).ne',
    binaryTsallisEntropy_eq_zero_iff hq (hp k).1 (hp k).2]

/-! ### 4. Section 3.3: Reduction at $q = 2$ to heterozygosity and Wright's $F_{\mathrm{ST}}$ -/

/-- At $q = 2$, $S_2^{\mathrm{total}} = H_T$. -/
@[grind =] theorem totalTsallisEntropy_two_eq [Fintype ι] (w p : ι → ℝ) :
    totalTsallisEntropy 2 w p = totalHeterozygosity w p := by
  rw [totalTsallisEntropy_def, totalHeterozygosity_def, binaryTsallisEntropy_two]

/-- At $q = 2$, $S_2^{\mathrm{within}} = H_S$. -/
@[grind =] theorem withinTsallisEntropy_two_eq [Fintype ι] (w p : ι → ℝ) :
    withinTsallisEntropy 2 w p = withinHeterozygosity w p := by
  rw [withinTsallisEntropy_def, withinHeterozygosity_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [binaryTsallisEntropy_two]

/-- **Reduction of $\Delta_2$ to weighted variance (Section 3.3)**:
$\Delta_2 = H_T - H_S = 2\,\mathrm{Var}_w(p)$. -/
theorem absTsallisDiff_two_eq [Fintype ι] {w : ι → ℝ} (hw : ∑ k : ι, w k = 1) (p : ι → ℝ) :
    absTsallisDiff 2 w p = 2 * weightedAlleleVar w p := by
  rw [absTsallisDiff_def, totalTsallisEntropy_two_eq, withinTsallisEntropy_two_eq,
    totalHeterozygosity_sub_withinHeterozygosity hw p]

/-- **Reduction of $F_2$ to Wright's fixation index $F_{\mathrm{ST}}$ (Section 3.3)**:
$F_2 = (H_T - H_S) / H_T = F_{\mathrm{ST}}$. -/
theorem tsallisFStat_two_eq_wrightFst [Fintype ι] (w p : ι → ℝ) :
    tsallisFStat 2 w p = wrightFst w p := by
  rw [tsallisFStat_def, absTsallisDiff_def, totalTsallisEntropy_two_eq,
    withinTsallisEntropy_two_eq, wrightFst_def]

end TsallisFStatistic

end Papers.arxiv_2511_03063
