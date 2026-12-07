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

public import Papers.arxiv_2511_03063.ShannonMutualInfo

/-!
# One-vs-Rest $F_q$ (OVR) and Leave-One-Out Influence $\Delta F_q$ (LOO)

Formalizes the regional separation and attribution statistics of Sections 3.4 and 3.5:
- **One-vs-Rest $F_q$ (OVR)**: equal-weight ($w_A = w_B = 1/2$) comparison between a focal
  population $c \in \mathcal{R}$ and the pooled complement $\mathcal{R} \setminus \{c\}$,
  including $[0, 1]$ bounds, zero-differentiation characterization, the $q = 2$ quadratic
  identity $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$, and the $q = 1$ reduction
  $\Delta_1^{\mathrm{OVR}} = D_{\mathrm{JS}}(\mathrm{Bern}(p_A) \parallel \mathrm{Bern}(p_B))$.
- **Leave-One-Out influence $\Delta F_q$ (LOO)**: equal-weight regional statistic
  $F_q^{(\mathcal{R})}$ and leave-one-out influence
  $\Delta F_q(c) = F_q^{(\mathcal{R})} - F_q^{(\mathcal{R} \setminus \{c\})}$, proving $[-1, 1]$
  bounds, the homogenizer theorem ($\Delta F_q(c) \le 0$ when $c$ matches the complement mean),
  the structure-driver theorem ($\Delta F_q(c) > 0$ when $\mathcal{R} \setminus \{c\}$ is
  homogeneous and $c$ differs), and concrete non-degenerate multi-population instantiations.

## Main declarations

- `weightedRestPooledFreq`, `restPooledFreq`, `ovrWeights`, `weightedOvrPairFreq`, `ovrPairFreq`,
  `weightedOvrTotalTsallisEntropy`, `ovrTotalTsallisEntropy`, `weightedOvrWithinTsallisEntropy`,
  `ovrWithinTsallisEntropy`, `weightedOvrAbsTsallisDiff`, `ovrAbsTsallisDiff`,
  `weightedOvrTsallisFStat`, `ovrTsallisFStat`.
- `weightedOvrTsallisFStat_nonneg`, `weightedOvrTsallisFStat_le_one`,
  `weightedOvrTsallisFStat_eq_zero_iff`, `weightedOvrAbsTsallisDiff_two_eq`,
  `weightedOvrAbsTsallisDiff_one_eq_jensenShannonDiv`.
- `ovrTsallisFStat_nonneg`, `ovrTsallisFStat_le_one`, `ovrTsallisFStat_eq_zero_iff`,
  `ovrAbsTsallisDiff_two_eq`, `ovrAbsTsallisDiff_one_eq_jensenShannonDiv`.
- `regionalPooledFreq`, `regionalTotalTsallisEntropy`, `regionalWithinTsallisEntropy`,
  `regionalAbsTsallisDiff`, `regionalTsallisFStat`, `looTsallisInfluence`.
- `looTsallisInfluence_mem_Icc`, `looTsallisInfluence_of_eq_rest_mean`,
  `looTsallisInfluence_pos_of_homogeneous_rest`.
- `exists_regional_driver_and_homogenizer`.

## Source correspondence

In `IEEE-conference-template-062824.tex` (`arXiv:2511.03063v2`):
- Section 3.4 (*One-vs-Rest $F_q$ (OVR): Per-Population Separation Within a Region*):
  `weightedRestPooledFreq`, `restPooledFreq`, `ovrWeights`, `weightedOvrPairFreq`, `ovrPairFreq`,
  `weightedOvrTotalTsallisEntropy`, `ovrTotalTsallisEntropy`, `weightedOvrWithinTsallisEntropy`,
  `ovrWithinTsallisEntropy`, `weightedOvrAbsTsallisDiff`, `ovrAbsTsallisDiff`,
  `weightedOvrTsallisFStat`, `ovrTsallisFStat`, `weightedRestPooledFreq_const_eq_restPooledFreq`,
  `weightedOvrPooledFreq_eq`, `ovrPooledFreq_eq`, `weightedOvrAbsTsallisDiff_nonneg`,
  `ovrAbsTsallisDiff_nonneg`, `weightedOvrTsallisFStat_nonneg`, `ovrTsallisFStat_nonneg`,
  `weightedOvrTsallisFStat_le_one`, `ovrTsallisFStat_le_one`,
  `weightedOvrTsallisFStat_eq_zero_iff`, `ovrTsallisFStat_eq_zero_iff`,
  `weightedOvrAbsTsallisDiff_two_eq`, `ovrAbsTsallisDiff_two_eq`,
  `weightedOvrAbsTsallisDiff_one_eq_jensenShannonDiv`, `ovrAbsTsallisDiff_one_eq_jensenShannonDiv`.
- Section 3.5 (*Leave-One-Out influence $\Delta F_q$ (LOO): a Population's Contribution to
  Regional Structure*):
  `regionalPooledFreq`, `regionalTotalTsallisEntropy`, `regionalWithinTsallisEntropy`,
  `regionalAbsTsallisDiff`, `regionalTsallisFStat`, `looTsallisInfluence`,
  `regionalTsallisFStat_nonneg`, `regionalTsallisFStat_le_one`,
  `looTsallisInfluence_mem_Icc`, `looTsallisInfluence_of_eq_rest_mean`,
  `looTsallisInfluence_pos_of_homogeneous_rest`,
  `exists_regional_driver_and_homogenizer`.
-/

public section

noncomputable section

open scoped BigOperators NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_03063

section OneVsRest

variable {ι L : Type*} [DecidableEq ι]

/-- Haplotype-count-weighted pooled allele frequency of the rest group
$\mathcal{R} \setminus \{c\}$:
$p_{B} = (\sum_{k \in \mathcal{R} \setminus \{c\}} n_k p_k) /
(\sum_{k \in \mathcal{R} \setminus \{c\}} n_k)$,
where $n_k \ge 0$ is the haplotype count (or weight) of population $k$. -/
@[nolint defsWithUnderscore]
def weightedRestPooledFreq (R : Finset ι) (c : ι) (n p : ι → ℝ) : ℝ :=
  (∑ k ∈ R.erase c, n k * p k) / (∑ k ∈ R.erase c, n k)

/-- Definitional unfolding of `weightedRestPooledFreq`. -/
lemma weightedRestPooledFreq_def (R : Finset ι) (c : ι) (n p : ι → ℝ) :
    weightedRestPooledFreq R c n p =
      (∑ k ∈ R.erase c, n k * p k) / (∑ k ∈ R.erase c, n k) := by rfl

/-- When the weights $n_k \ge 0$ on $\mathcal{R} \setminus \{c\}$ have positive total and every
$p_k \in [0, 1]$, the haplotype-count-weighted rest pooled frequency lies in $[0, 1]$. -/
theorem weightedRestPooledFreq_mem_Icc {R : Finset ι} {c : ι} {n p : ι → ℝ}
    (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hp : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    weightedRestPooledFreq R c n p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedRestPooledFreq_def]
  refine ⟨div_nonneg
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hn_nn k hk) (hp k hk).1) hn_pos.le, ?_⟩
  rw [div_le_one hn_pos]
  calc
    ∑ k ∈ R.erase c, n k * p k ≤ ∑ k ∈ R.erase c, n k * 1 :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hp k hk).2 (hn_nn k hk)
    _ = ∑ k ∈ R.erase c, n k := by simp

/-- Equal-population-weighted pooled allele frequency of the rest group
$\mathcal{R} \setminus \{c\}$:
$p_{B} = \frac{1}{|\mathcal{R} \setminus \{c\}|} \sum_{k \in \mathcal{R} \setminus \{c\}} p_k$,
corresponding to equal haplotype counts per population (e.g. down-sampled bootstrap replicates in
Sections 3.4 and 4.1). -/
@[nolint defsWithUnderscore]
def restPooledFreq (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  (∑ k ∈ R.erase c, p k) / ((R.erase c).card : ℝ)

/-- Definitional unfolding of `restPooledFreq`. -/
lemma restPooledFreq_def (R : Finset ι) (c : ι) (p : ι → ℝ) :
    restPooledFreq R c p = (∑ k ∈ R.erase c, p k) / ((R.erase c).card : ℝ) := by rfl

/-- When all populations in $\mathcal{R} \setminus \{c\}$ share the same positive haplotype count
$m > 0$, `weightedRestPooledFreq` reduces to the equal-weight mean `restPooledFreq`. -/
theorem weightedRestPooledFreq_const_eq_restPooledFreq {R : Finset ι} {c : ι} {n : ι → ℝ}
    (p : ι → ℝ) {m : ℝ} (hm : 0 < m) (hn : ∀ k ∈ R.erase c, n k = m) :
    weightedRestPooledFreq R c n p = restPooledFreq R c p := by
  rw [weightedRestPooledFreq_def, restPooledFreq_def]
  have hnum : ∑ k ∈ R.erase c, n k * p k = m * ∑ k ∈ R.erase c, p k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hn k hk]
  have hden : ∑ k ∈ R.erase c, n k = m * ((R.erase c).card : ℝ) := by
    calc
      ∑ k ∈ R.erase c, n k = ∑ _k ∈ R.erase c, m := Finset.sum_congr rfl hn
      _ = m * ((R.erase c).card : ℝ) := by simp [mul_comm]
  rw [hnum, hden, mul_div_mul_left _ _ hm.ne']

/-- `restPooledFreq` is `weightedRestPooledFreq` with unit haplotype weights `fun _ ↦ 1`. -/
theorem restPooledFreq_eq_weightedRestPooledFreq_one (R : Finset ι) (c : ι) (p : ι → ℝ) :
    restPooledFreq R c p = weightedRestPooledFreq R c (fun _ ↦ 1) p :=
  (weightedRestPooledFreq_const_eq_restPooledFreq p one_pos fun _ _ ↦ rfl).symm

/-- When $\mathcal{R} \setminus \{c\}$ is nonempty and every $p_k \in [0, 1]$, the rest pooled
frequency lies in $[0, 1]$. -/
theorem restPooledFreq_mem_Icc {R : Finset ι} {c : ι} (hne : (R.erase c).Nonempty)
    {p : ι → ℝ} (hp : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    restPooledFreq R c p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [restPooledFreq_eq_weightedRestPooledFreq_one]
  exact weightedRestPooledFreq_mem_Icc (fun _ _ ↦ zero_le_one)
    (by simp [hne.card_pos]) hp

/-- Equal group weights $w_A = w_B = 1/2$ for One-vs-Rest comparison. -/
@[nolint defsWithUnderscore]
def ovrWeights : Fin 2 → ℝ := binaryPrior (1 / 2)

/-- Definitional unfolding of `ovrWeights`. -/
lemma ovrWeights_def : ovrWeights = binaryPrior (1 / 2) := by rfl

@[simp, grind =] lemma ovrWeights_zero : ovrWeights 0 = 1 / 2 := by
  rw [ovrWeights_def, binaryPrior_zero]

@[simp, grind =] lemma ovrWeights_one : ovrWeights 1 = 1 / 2 := by
  rw [ovrWeights_def, binaryPrior_one]; norm_num

lemma isProbDist_ovrWeights : IsProbDist ovrWeights :=
  isProbDist_binaryPrior (by norm_num) (by norm_num)

/-- Two-group frequency pair `![p c, weightedRestPooledFreq R c n p]` for haplotype-count-weighted
One-vs-Rest comparison. -/
@[nolint defsWithUnderscore]
def weightedOvrPairFreq (R : Finset ι) (c : ι) (n p : ι → ℝ) : Fin 2 → ℝ :=
  ![p c, weightedRestPooledFreq R c n p]

/-- Definitional unfolding of `weightedOvrPairFreq`. -/
lemma weightedOvrPairFreq_def (R : Finset ι) (c : ι) (n p : ι → ℝ) :
    weightedOvrPairFreq R c n p = ![p c, weightedRestPooledFreq R c n p] := by rfl

@[simp, grind =] lemma weightedOvrPairFreq_zero (R : Finset ι) (c : ι) (n p : ι → ℝ) :
    weightedOvrPairFreq R c n p 0 = p c := by rfl

@[simp, grind =] lemma weightedOvrPairFreq_one (R : Finset ι) (c : ι) (n p : ι → ℝ) :
    weightedOvrPairFreq R c n p 1 = weightedRestPooledFreq R c n p := by rfl

/-- Two-group frequency pair `![p c, restPooledFreq R c p]` for equal-weight One-vs-Rest
comparison. -/
@[nolint defsWithUnderscore]
def ovrPairFreq (R : Finset ι) (c : ι) (p : ι → ℝ) : Fin 2 → ℝ :=
  ![p c, restPooledFreq R c p]

/-- Definitional unfolding of `ovrPairFreq`. -/
lemma ovrPairFreq_def (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p = ![p c, restPooledFreq R c p] := by rfl

@[simp, grind =] lemma ovrPairFreq_zero (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p 0 = p c := by rfl

@[simp, grind =] lemma ovrPairFreq_one (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p 1 = restPooledFreq R c p := by rfl

lemma ovrPairFreq_eq_weighted (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p = weightedOvrPairFreq R c (fun _ ↦ 1) p := by
  ext i
  fin_cases i
  · rfl
  · simp [ovrPairFreq_one, weightedOvrPairFreq_one, restPooledFreq_eq_weightedRestPooledFreq_one]

/-- Haplotype-count-weighted OVR pooled allele frequency $\bar{p}^{\mathrm{OVR}} =
\frac{1}{2}(p_A + p_B)$. -/
theorem weightedOvrPooledFreq_eq (R : Finset ι) (c : ι) (n p : ι → ℝ) :
    pooledFreq ovrWeights (weightedOvrPairFreq R c n p) =
      (p c + weightedRestPooledFreq R c n p) / 2 := by
  rw [pooledFreq_def, Fin.sum_univ_two, ovrWeights_zero, ovrWeights_one,
    weightedOvrPairFreq_zero, weightedOvrPairFreq_one]
  ring

/-- Equal-weight OVR pooled allele frequency $\bar{p}^{\mathrm{OVR}} = \frac{1}{2}(p_A + p_B)$. -/
theorem ovrPooledFreq_eq (R : Finset ι) (c : ι) (p : ι → ℝ) :
    pooledFreq ovrWeights (ovrPairFreq R c p) = (p c + restPooledFreq R c p) / 2 := by
  rw [ovrPairFreq_eq_weighted, weightedOvrPooledFreq_eq,
    restPooledFreq_eq_weightedRestPooledFreq_one]

/-- Per-locus haplotype-count-weighted OVR total Tsallis $q$-entropy
$S_q(\mathrm{Bern}(\bar{p}^{\mathrm{OVR}}))$. -/
@[nolint defsWithUnderscore]
def weightedOvrTotalTsallisEntropy (q : ℝ) (R : Finset ι) (c : ι) (n p : ι → ℝ) : ℝ :=
  totalTsallisEntropy q ovrWeights (weightedOvrPairFreq R c n p)

/-- Per-locus haplotype-count-weighted OVR within-group Tsallis $q$-entropy
$\frac{1}{2} S_q(\mathrm{Bern}(p_A)) + \frac{1}{2} S_q(\mathrm{Bern}(p_B))$. -/
@[nolint defsWithUnderscore]
def weightedOvrWithinTsallisEntropy (q : ℝ) (R : Finset ι) (c : ι) (n p : ι → ℝ) : ℝ :=
  withinTsallisEntropy q ovrWeights (weightedOvrPairFreq R c n p)

/-- Per-locus haplotype-count-weighted OVR absolute $q$-differentiation
$\Delta_q^{\mathrm{OVR}}$. -/
@[nolint defsWithUnderscore]
def weightedOvrAbsTsallisDiff (q : ℝ) (R : Finset ι) (c : ι) (n p : ι → ℝ) : ℝ :=
  absTsallisDiff q ovrWeights (weightedOvrPairFreq R c n p)

/-- Genome-wide micro-averaged haplotype-count-weighted One-vs-Rest statistic $F_q^{\mathrm{OVR}}$
across loci $\ell \in L$. -/
@[nolint defsWithUnderscore]
def weightedOvrTsallisFStat [Fintype L] (q : ℝ) (R : Finset ι) (c : ι) (n : ι → ℝ)
    (p : ι → L → ℝ) : ℝ :=
  microAvgTsallisFStat q ovrWeights (fun i ℓ ↦ weightedOvrPairFreq R c n (fun k ↦ p k ℓ) i)

/-- Per-locus equal-weight OVR total Tsallis $q$-entropy
$S_q(\mathrm{Bern}(\bar{p}^{\mathrm{OVR}}))$. -/
@[nolint defsWithUnderscore]
def ovrTotalTsallisEntropy (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  totalTsallisEntropy q ovrWeights (ovrPairFreq R c p)

/-- Per-locus equal-weight OVR within-group Tsallis $q$-entropy
$\frac{1}{2} S_q(\mathrm{Bern}(p_A)) + \frac{1}{2} S_q(\mathrm{Bern}(p_B))$. -/
@[nolint defsWithUnderscore]
def ovrWithinTsallisEntropy (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  withinTsallisEntropy q ovrWeights (ovrPairFreq R c p)

/-- Per-locus equal-weight OVR absolute $q$-differentiation $\Delta_q^{\mathrm{OVR}}$. -/
@[nolint defsWithUnderscore]
def ovrAbsTsallisDiff (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  absTsallisDiff q ovrWeights (ovrPairFreq R c p)

/-- Genome-wide micro-averaged equal-weight One-vs-Rest statistic $F_q^{\mathrm{OVR}}$ across loci
$\ell \in L$. -/
@[nolint defsWithUnderscore]
def ovrTsallisFStat [Fintype L] (q : ℝ) (R : Finset ι) (c : ι) (p : ι → L → ℝ) : ℝ :=
  microAvgTsallisFStat q ovrWeights (fun i ℓ ↦ ovrPairFreq R c (fun k ↦ p k ℓ) i)

lemma ovrTotalTsallisEntropy_eq_weighted (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrTotalTsallisEntropy q R c p = weightedOvrTotalTsallisEntropy q R c (fun _ ↦ 1) p := by
  rw [ovrTotalTsallisEntropy, weightedOvrTotalTsallisEntropy, ovrPairFreq_eq_weighted]

lemma ovrAbsTsallisDiff_eq_weighted (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrAbsTsallisDiff q R c p = weightedOvrAbsTsallisDiff q R c (fun _ ↦ 1) p := by
  rw [ovrAbsTsallisDiff, weightedOvrAbsTsallisDiff, ovrPairFreq_eq_weighted]

lemma ovrTsallisFStat_eq_weighted [Fintype L] (q : ℝ) (R : Finset ι) (c : ι) (p : ι → L → ℝ) :
    ovrTsallisFStat q R c p = weightedOvrTsallisFStat q R c (fun _ ↦ 1) p := by
  simp only [ovrTsallisFStat, weightedOvrTsallisFStat, ovrPairFreq_eq_weighted]

private lemma weightedOvrPairFreq_mem_Icc {R : Finset ι} {c : ι} {n p : ι → ℝ}
    (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hpc : p c ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    weightedOvrPairFreq R c n p i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · exact hpc
  · exact weightedRestPooledFreq_mem_Icc hn_nn hn_pos hprest

/-- Per-locus haplotype-count-weighted OVR absolute $q$-differentiation is non-negative for all
$q > 0$. -/
theorem weightedOvrAbsTsallisDiff_nonneg {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    {n p : ι → ℝ} (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hpc : p c ∈ Set.Icc (0 : ℝ) 1) (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ weightedOvrAbsTsallisDiff q R c n p :=
  absTsallisDiff_nonneg hq isProbDist_ovrWeights
    (weightedOvrPairFreq_mem_Icc hn_nn hn_pos hpc hprest)

/-- Per-locus OVR absolute $q$-differentiation is non-negative for all $q > 0$. -/
theorem ovrAbsTsallisDiff_nonneg {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → ℝ} (hpc : p c ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ovrAbsTsallisDiff q R c p := by
  rw [ovrAbsTsallisDiff_eq_weighted]
  exact weightedOvrAbsTsallisDiff_nonneg hq (fun _ _ ↦ zero_le_one)
    (by simp [hne.card_pos]) hpc hprest

/-- Genome-wide haplotype-count-weighted OVR $F_q^{\mathrm{OVR}}$ is non-negative for all
$q > 0$. -/
theorem weightedOvrTsallisFStat_nonneg [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    {n : ι → ℝ} {p : ι → L → ℝ}
    (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ weightedOvrTsallisFStat q R c n p :=
  microAvgTsallisFStat_nonneg hq isProbDist_ovrWeights
    fun i ℓ ↦ weightedOvrPairFreq_mem_Icc hn_nn hn_pos (hpc ℓ) (fun k hk ↦ hprest k hk ℓ) i

/-- Genome-wide OVR $F_q^{\mathrm{OVR}}$ is non-negative for all $q > 0$. -/
theorem ovrTsallisFStat_nonneg [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → L → ℝ}
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ovrTsallisFStat q R c p := by
  rw [ovrTsallisFStat_eq_weighted]
  exact weightedOvrTsallisFStat_nonneg hq (fun _ _ ↦ zero_le_one)
    (by simp [hne.card_pos]) hpc hprest

/-- Genome-wide haplotype-count-weighted OVR $F_q^{\mathrm{OVR}}$ is at most $1$ for all $q > 0$. -/
theorem weightedOvrTsallisFStat_le_one [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    {n : ι → ℝ} {p : ι → L → ℝ}
    (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    weightedOvrTsallisFStat q R c n p ≤ 1 :=
  microAvgTsallisFStat_le_one hq isProbDist_ovrWeights
    fun i ℓ ↦ weightedOvrPairFreq_mem_Icc hn_nn hn_pos (hpc ℓ) (fun k hk ↦ hprest k hk ℓ) i

/-- Genome-wide OVR $F_q^{\mathrm{OVR}}$ is at most $1$ for all $q > 0$. -/
theorem ovrTsallisFStat_le_one [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → L → ℝ}
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    ovrTsallisFStat q R c p ≤ 1 := by
  rw [ovrTsallisFStat_eq_weighted]
  exact weightedOvrTsallisFStat_le_one hq (fun _ _ ↦ zero_le_one)
    (by simp [hne.card_pos]) hpc hprest

/-- For $q > 0$ and positive total OVR denominator, haplotype-count-weighted
$F_q^{\mathrm{OVR}}(c) = 0$ if and only if focal population $c$ has the same allele frequency as
the haplotype-count-weighted pooled rest at every locus $\ell$. -/
theorem weightedOvrTsallisFStat_eq_zero_iff [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι}
    {c : ι} {n : ι → ℝ} {p : ι → L → ℝ}
    (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1)
    (htot : 0 < ∑ ℓ : L, weightedOvrTotalTsallisEntropy q R c n (fun k ↦ p k ℓ)) :
    weightedOvrTsallisFStat q R c n p = 0 ↔
      ∀ ℓ : L, p c ℓ = weightedRestPooledFreq R c n (fun k ↦ p k ℓ) := by
  have hwpos : ∀ i : Fin 2, 0 < ovrWeights i := by
    intro i; fin_cases i <;> norm_num [ovrWeights_zero, ovrWeights_one]
  rw [weightedOvrTsallisFStat, microAvgTsallisFStat_def, div_eq_zero_iff]
  change (∑ ℓ : L, weightedOvrAbsTsallisDiff q R c n (fun k ↦ p k ℓ)) = 0 ∨
      (∑ ℓ : L, weightedOvrTotalTsallisEntropy q R c n (fun k ↦ p k ℓ)) = 0 ↔
    ∀ ℓ : L, p c ℓ = weightedRestPooledFreq R c n (fun k ↦ p k ℓ)
  rw [or_iff_left htot.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦
      weightedOvrAbsTsallisDiff_nonneg hq hn_nn hn_pos (hpc ℓ) (fun k hk ↦ hprest k hk ℓ)]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun ℓ ↦ ?_
  rw [weightedOvrAbsTsallisDiff, absTsallisDiff_eq_zero_iff hq isProbDist_ovrWeights hwpos
    (weightedOvrPairFreq_mem_Icc hn_nn hn_pos (hpc ℓ) (fun k hk ↦ hprest k hk ℓ)),
    weightedOvrPooledFreq_eq]
  constructor
  · intro hall
    have h0 := hall 0
    rw [weightedOvrPairFreq_zero] at h0
    linarith
  · intro heq i
    fin_cases i
    · simp [weightedOvrPairFreq_zero]; linarith
    · simp [weightedOvrPairFreq_one]; linarith

/-- For $q > 0$ and positive total OVR denominator, $F_q^{\mathrm{OVR}}(c) = 0$ if and only if
focal population $c$ has the same allele frequency as the pooled rest at every locus $\ell$. -/
theorem ovrTsallisFStat_eq_zero_iff [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → L → ℝ}
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1)
    (htot : 0 < ∑ ℓ : L, ovrTotalTsallisEntropy q R c (fun k ↦ p k ℓ)) :
    ovrTsallisFStat q R c p = 0 ↔
      ∀ ℓ : L, p c ℓ = restPooledFreq R c (fun k ↦ p k ℓ) := by
  simp_rw [ovrTsallisFStat_eq_weighted, ovrTotalTsallisEntropy_eq_weighted] at htot ⊢
  simp_rw [restPooledFreq_eq_weightedRestPooledFreq_one]
  exact weightedOvrTsallisFStat_eq_zero_iff hq (fun _ _ ↦ zero_le_one)
    (by simp [hne.card_pos]) hpc hprest htot

/-- At $q = 2$, haplotype-count-weighted $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$. -/
theorem weightedOvrAbsTsallisDiff_two_eq (R : Finset ι) (c : ι) (n p : ι → ℝ) :
    weightedOvrAbsTsallisDiff 2 R c n p =
      (1 / 2) * (p c - weightedRestPooledFreq R c n p) ^ 2 := by
  rw [weightedOvrAbsTsallisDiff, absTsallisDiff_two_eq isProbDist_ovrWeights.sum_eq_one,
    weightedAlleleVar_def, Fin.sum_univ_two, ovrWeights_zero, ovrWeights_one,
    weightedOvrPairFreq_zero, weightedOvrPairFreq_one, weightedOvrPooledFreq_eq]
  ring

/-- At $q = 2$, $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$. -/
theorem ovrAbsTsallisDiff_two_eq (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrAbsTsallisDiff 2 R c p = (1 / 2) * (p c - restPooledFreq R c p) ^ 2 := by
  rw [ovrAbsTsallisDiff_eq_weighted, weightedOvrAbsTsallisDiff_two_eq,
    restPooledFreq_eq_weightedRestPooledFreq_one]

/-- At $q = 1$, haplotype-count-weighted $\Delta_1^{\mathrm{OVR}}$ equals the Jensen–Shannon
divergence between $\mathrm{Bern}(p_A)$ and $\mathrm{Bern}(p_B)$. -/
theorem weightedOvrAbsTsallisDiff_one_eq_jensenShannonDiv {R : Finset ι} {c : ι} {n p : ι → ℝ}
    (hn_nn : ∀ k ∈ R.erase c, 0 ≤ n k) (hn_pos : 0 < ∑ k ∈ R.erase c, n k)
    (hpc : p c ∈ Set.Icc (0 : ℝ) 1) (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    weightedOvrAbsTsallisDiff 1 R c n p =
      (jensenShannonDiv
        (isProbDist_binaryPrior hpc.1 hpc.2).toPMF.toMeasure
        (isProbDist_binaryPrior
          (weightedRestPooledFreq_mem_Icc hn_nn hn_pos hprest).1
          (weightedRestPooledFreq_mem_Icc hn_nn hn_pos hprest).2).toPMF.toMeasure).toReal := by
  have hb := weightedRestPooledFreq_mem_Icc hn_nn hn_pos hprest
  have hbar := pooledFreq_mem_Icc isProbDist_ovrWeights
    (weightedOvrPairFreq_mem_Icc hn_nn hn_pos hpc hprest)
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hmix_eq :
      ((isProbDist_binaryPrior hpc.1 hpc.2).toPMF.mix hhalf
        (isProbDist_binaryPrior hb.1 hb.2).toPMF) =
      (isProbDist_binaryPrior hbar.1 hbar.2).toPMF := by
    ext a
    have h1 : (((isProbDist_binaryPrior hpc.1 hpc.2).toPMF.mix hhalf
        (isProbDist_binaryPrior hb.1 hb.2).toPMF) a).toReal =
        ((isProbDist_binaryPrior hbar.1 hbar.2).toPMF a).toReal := by
      rw [PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ a))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ a)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
        NNReal.coe_ofNat,
        (isProbDist_binaryPrior hpc.1 hpc.2).toReal_toPMF_apply,
        (isProbDist_binaryPrior hb.1 hb.2).toReal_toPMF_apply,
        (isProbDist_binaryPrior hbar.1 hbar.2).toReal_toPMF_apply, weightedOvrPooledFreq_eq]
      fin_cases a
      · change (2 : ℝ)⁻¹ * binaryPrior (p c) 0 +
            (2 : ℝ)⁻¹ * binaryPrior (weightedRestPooledFreq R c n p) 0 =
          binaryPrior ((p c + weightedRestPooledFreq R c n p) / 2) 0
        simp only [binaryPrior_zero]; ring
      · change (2 : ℝ)⁻¹ * binaryPrior (p c) 1 +
            (2 : ℝ)⁻¹ * binaryPrior (weightedRestPooledFreq R c n p) 1 =
          binaryPrior ((p c + weightedRestPooledFreq R c n p) / 2) 1
        simp only [binaryPrior_one]; ring
    have hne1 := PMF.apply_ne_top ((isProbDist_binaryPrior hpc.1 hpc.2).toPMF.mix hhalf
      (isProbDist_binaryPrior hb.1 hb.2).toPMF) a
    have hne2 := PMF.apply_ne_top (isProbDist_binaryPrior hbar.1 hbar.2).toPMF a
    rwa [ENNReal.toReal_eq_toReal_iff' hne1 hne2] at h1
  rw [← pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv, hmix_eq,
    ← (isProbDist_binaryPrior hbar.1 hbar.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    ← (isProbDist_binaryPrior hpc.1 hpc.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    ← (isProbDist_binaryPrior hb.1 hb.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    weightedOvrAbsTsallisDiff, absTsallisDiff_def, totalTsallisEntropy_def,
    withinTsallisEntropy_def, Fin.sum_univ_two, ovrWeights_zero, ovrWeights_one,
    weightedOvrPairFreq_zero, weightedOvrPairFreq_one,
    binaryTsallisEntropy_one, binaryTsallisEntropy_one, binaryTsallisEntropy_one,
    binaryShannonEntropy_def, binaryShannonEntropy_def, binaryShannonEntropy_def]
  ring

/-- At $q = 1$, $\Delta_1^{\mathrm{OVR}}$ equals the Jensen–Shannon divergence between
$\mathrm{Bern}(p_A)$ and $\mathrm{Bern}(p_B)$. -/
theorem ovrAbsTsallisDiff_one_eq_jensenShannonDiv {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → ℝ} (hpc : p c ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    ovrAbsTsallisDiff 1 R c p =
      (jensenShannonDiv
        (isProbDist_binaryPrior hpc.1 hpc.2).toPMF.toMeasure
        (isProbDist_binaryPrior (restPooledFreq_mem_Icc hne hprest).1
          (restPooledFreq_mem_Icc hne hprest).2).toPMF.toMeasure).toReal := by
  simp_rw [ovrAbsTsallisDiff_eq_weighted, restPooledFreq_eq_weightedRestPooledFreq_one]
  exact weightedOvrAbsTsallisDiff_one_eq_jensenShannonDiv (fun _ _ ↦ zero_le_one)
    (by simp [hne.card_pos]) hpc hprest

end OneVsRest

/-! ### 1. Section 3.5: Regional $F_q^{(\mathcal{R})}$ and Leave-One-Out Influence $\Delta F_q$ -/

section LeaveOneOut

variable {ι L : Type*}

/-- Equal-weighted regional pooled frequency
$\bar{p}^{(\mathcal{R})} = \frac{1}{|\mathcal{R}|} \sum_{k \in \mathcal{R}} p_k$. -/
@[nolint defsWithUnderscore]
def regionalPooledFreq (R : Finset ι) (p : ι → ℝ) : ℝ :=
  (∑ k ∈ R, p k) / (R.card : ℝ)

/-- Regional total Tsallis $q$-entropy $S_q(\mathrm{Bern}(\bar{p}^{(\mathcal{R})}))$. -/
@[nolint defsWithUnderscore]
def regionalTotalTsallisEntropy (q : ℝ) (R : Finset ι) (p : ι → ℝ) : ℝ :=
  binaryTsallisEntropy q (regionalPooledFreq R p)

/-- Regional mean within-population Tsallis $q$-entropy
$\frac{1}{|\mathcal{R}|} \sum_{k \in \mathcal{R}} S_q(\mathrm{Bern}(p_k))$. -/
@[nolint defsWithUnderscore]
def regionalWithinTsallisEntropy (q : ℝ) (R : Finset ι) (p : ι → ℝ) : ℝ :=
  (∑ k ∈ R, binaryTsallisEntropy q (p k)) / (R.card : ℝ)

/-- Regional absolute $q$-differentiation
$\Delta_q^{(\mathcal{R})} = S_q(\mathrm{Bern}(\bar{p}^{(\mathcal{R})})) -
\frac{1}{|\mathcal{R}|} \sum_{k \in \mathcal{R}} S_q(\mathrm{Bern}(p_k))$. -/
@[nolint defsWithUnderscore]
def regionalAbsTsallisDiff (q : ℝ) (R : Finset ι) (p : ι → ℝ) : ℝ :=
  regionalTotalTsallisEntropy q R p - regionalWithinTsallisEntropy q R p

/-- Equal-weighted regional Tsallis $q$-statistic $F_q^{(\mathcal{R})}$ (Eq. 10). -/
@[nolint defsWithUnderscore]
def regionalTsallisFStat [Fintype L] (q : ℝ) (R : Finset ι) (p : ι → L → ℝ) : ℝ :=
  (∑ ℓ : L, regionalAbsTsallisDiff q R (fun k ↦ p k ℓ)) /
    (∑ ℓ : L, regionalTotalTsallisEntropy q R (fun k ↦ p k ℓ))

/-- Leave-One-Out (LOO) influence of population $c \in \mathcal{R}$ on regional differentiation:
$\Delta F_q(c) = F_q^{(\mathcal{R})} - F_q^{(\mathcal{R} \setminus \{c\})}$ (Eq. 11). -/
@[nolint defsWithUnderscore]
def looTsallisInfluence [DecidableEq ι] [Fintype L] (q : ℝ) (R : Finset ι) (c : ι)
    (p : ι → L → ℝ) : ℝ :=
  regionalTsallisFStat q R p - regionalTsallisFStat q (R.erase c) p

private lemma isProbDist_uniformSubtype {R : Finset ι} (hne : R.Nonempty) :
    IsProbDist (fun _ : R ↦ ((R.card : ℝ))⁻¹) := by
  have hcard : (0 : ℝ) < R.card := Nat.cast_pos.mpr hne.card_pos
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']

private lemma regionalAbsTsallisDiff_eq_absTsallisDiff (q : ℝ) (R : Finset ι) (p : ι → ℝ) :
    regionalAbsTsallisDiff q R p =
      absTsallisDiff q (fun _ : R ↦ ((R.card : ℝ))⁻¹) (fun k : R ↦ p k.1) := by
  rw [regionalAbsTsallisDiff, regionalTotalTsallisEntropy, regionalWithinTsallisEntropy,
    regionalPooledFreq, absTsallisDiff_def, totalTsallisEntropy_def, withinTsallisEntropy_def,
    pooledFreq_def]
  have hsum1 : ∑ k : R, ((R.card : ℝ))⁻¹ * p k.1 = (∑ k ∈ R, p k) / (R.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_coe_sort R p, inv_mul_eq_div]
  have hsum2 : ∑ k : R, ((R.card : ℝ))⁻¹ * binaryTsallisEntropy q (p k.1) =
      (∑ k ∈ R, binaryTsallisEntropy q (p k)) / (R.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_coe_sort R (fun k ↦ binaryTsallisEntropy q (p k)),
      inv_mul_eq_div]
  rw [hsum1, hsum2]

/-- Regional $F_q^{(\mathcal{R})}$ equals `microAvgTsallisFStat` with uniform weights
$w_k = 1 / |\mathcal{R}|$. -/
theorem regionalTsallisFStat_eq_microAvg [Fintype L] (q : ℝ) (R : Finset ι) (p : ι → L → ℝ) :
    regionalTsallisFStat q R p =
      microAvgTsallisFStat q (fun _ : R ↦ ((R.card : ℝ))⁻¹) (fun k ℓ ↦ p k.1 ℓ) := by
  rw [regionalTsallisFStat, microAvgTsallisFStat_def]
  simp_rw [regionalAbsTsallisDiff_eq_absTsallisDiff]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [regionalTotalTsallisEntropy, regionalPooledFreq, totalTsallisEntropy_def, pooledFreq_def,
    ← Finset.mul_sum, Finset.sum_coe_sort R (fun k ↦ p k ℓ), inv_mul_eq_div]

/-- Regional $F_q^{(\mathcal{R})}$ is non-negative for all $q > 0$ on any nonempty region. -/
theorem regionalTsallisFStat_nonneg [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι}
    (hne : R.Nonempty) {p : ι → L → ℝ} (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ regionalTsallisFStat q R p := by
  rw [regionalTsallisFStat_eq_microAvg]
  exact microAvgTsallisFStat_nonneg hq (isProbDist_uniformSubtype hne)
    fun k ℓ ↦ hp k.1 k.2 ℓ

/-- Regional $F_q^{(\mathcal{R})}$ is at most $1$ for all $q > 0$ on any nonempty region. -/
theorem regionalTsallisFStat_le_one [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι}
    (hne : R.Nonempty) {p : ι → L → ℝ} (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    regionalTsallisFStat q R p ≤ 1 := by
  rw [regionalTsallisFStat_eq_microAvg]
  exact microAvgTsallisFStat_le_one hq (isProbDist_uniformSubtype hne)
    fun k ℓ ↦ hp k.1 k.2 ℓ

/-- **Bounds on LOO influence (Section 3.5)**: $-1 \le \Delta F_q(c) \le 1$ whenever $q > 0$ and
$|\mathcal{R}| \ge 2$. -/
theorem looTsallisInfluence_mem_Icc [DecidableEq ι] [Fintype L] {q : ℝ} (hq : 0 < q)
    {R : Finset ι} {c : ι} (hcard : 2 ≤ R.card) {p : ι → L → ℝ}
    (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    looTsallisInfluence q R c p ∈ Set.Icc (-1 : ℝ) 1 := by
  have hne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hne' : (R.erase c).Nonempty := by
    refine Finset.card_pos.mp ?_
    by_cases hc : c ∈ R
    · rw [Finset.card_erase_of_mem hc]; omega
    · rw [Finset.erase_eq_of_notMem hc]; omega
  have h1 := regionalTsallisFStat_nonneg hq hne hp
  have h2 := regionalTsallisFStat_le_one hq hne hp
  have h3 := regionalTsallisFStat_nonneg hq hne' fun k hk ℓ ↦ hp k (Finset.mem_of_mem_erase hk) ℓ
  have h4 := regionalTsallisFStat_le_one hq hne' fun k hk ℓ ↦ hp k (Finset.mem_of_mem_erase hk) ℓ
  rw [looTsallisInfluence, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- **Homogenizer theorem (Section 3.5)**: if focal population $c \in \mathcal{R}$ has allele
frequencies equal to the complement mean $p_{c\ell} = p_{\mathcal{R} \setminus \{c\}, \ell}$ at
every locus $\ell$, then adding $c$ preserves the pooled mean while diluting between-population
differentiation by $(|\mathcal{R}| - 1) / |\mathcal{R}|$, so
$\Delta F_q(c) = -\frac{1}{|\mathcal{R}|} F_q^{(\mathcal{R} \setminus \{c\})} \le 0$. -/
theorem looTsallisInfluence_of_eq_rest_mean [DecidableEq ι] [Fintype L] (q : ℝ) {R : Finset ι}
    {c : ι} (hc : c ∈ R) (hcard : 2 ≤ R.card) {p : ι → L → ℝ}
    (hmean : ∀ ℓ : L, p c ℓ = restPooledFreq R c (fun k ↦ p k ℓ)) :
    looTsallisInfluence q R c p =
      -(1 / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p := by
  have hK : (0 : ℝ) < R.card := Nat.cast_pos.mpr (by omega)
  have herase_card : (R.erase c).card = R.card - 1 := Finset.card_erase_of_mem hc
  have hK1_cast : ((R.erase c).card : ℝ) = (R.card : ℝ) - 1 := by
    rw [herase_card, Nat.cast_sub (by omega), Nat.cast_one]
  have hR1_ne : (R.card : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : R.card ≠ 1))
  have hpool : ∀ ℓ : L, regionalPooledFreq R (fun k ↦ p k ℓ) =
      regionalPooledFreq (R.erase c) (fun k ↦ p k ℓ) := by
    intro ℓ
    have hsum : ∑ k ∈ R, p k ℓ = p c ℓ + ∑ k ∈ R.erase c, p k ℓ :=
      (Finset.add_sum_erase R (fun k ↦ p k ℓ) hc).symm
    have hpc : p c ℓ = (∑ k ∈ R.erase c, p k ℓ) / ((R.erase c).card : ℝ) := hmean ℓ
    rw [regionalPooledFreq, regionalPooledFreq, hsum, hpc, hK1_cast]
    field_simp [hK.ne', hR1_ne]
    ring
  have habs : ∀ ℓ : L, regionalAbsTsallisDiff q R (fun k ↦ p k ℓ) =
      (((R.card : ℝ) - 1) / (R.card : ℝ)) *
        regionalAbsTsallisDiff q (R.erase c) (fun k ↦ p k ℓ) := by
    intro ℓ
    have hsumS : ∑ k ∈ R, binaryTsallisEntropy q (p k ℓ) =
        binaryTsallisEntropy q (p c ℓ) + ∑ k ∈ R.erase c, binaryTsallisEntropy q (p k ℓ) :=
      (Finset.add_sum_erase R (fun k ↦ binaryTsallisEntropy q (p k ℓ)) hc).symm
    have hrest_eq : (∑ k ∈ R.erase c, p k ℓ) / ((R.erase c).card : ℝ) =
        regionalPooledFreq (R.erase c) (fun k ↦ p k ℓ) := rfl
    rw [regionalAbsTsallisDiff, regionalTotalTsallisEntropy, regionalWithinTsallisEntropy,
      regionalAbsTsallisDiff, regionalTotalTsallisEntropy, regionalWithinTsallisEntropy,
      hpool ℓ, hsumS, hmean ℓ, restPooledFreq_def, hrest_eq, hK1_cast]
    field_simp [hK.ne', hR1_ne]
    ring
  have hreg : regionalTsallisFStat q R p =
      (((R.card : ℝ) - 1) / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p := by
    rw [regionalTsallisFStat, regionalTsallisFStat]
    simp_rw [habs, regionalTotalTsallisEntropy, hpool]
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [looTsallisInfluence, hreg]
  have hsub : (((R.card : ℝ) - 1) / (R.card : ℝ)) - 1 = -(1 / (R.card : ℝ)) := by
    field_simp [hK.ne']
    ring
  calc
    (((R.card : ℝ) - 1) / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p -
        regionalTsallisFStat q (R.erase c) p =
      ((((R.card : ℝ) - 1) / (R.card : ℝ)) - 1) * regionalTsallisFStat q (R.erase c) p := by ring
    _ = -(1 / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p := by rw [hsub]

/-- **Structure-driver theorem (Section 3.5)**: if all populations in $\mathcal{R} \setminus \{c\}$
are genetically identical ($p_{k\ell} = p_0(\ell)$) while focal population $c \in \mathcal{R}$
differs at some locus $\ell_0$, then $F_q^{(\mathcal{R} \setminus \{c\})} = 0$ and
$\Delta F_q(c) = F_q^{(\mathcal{R})} > 0$. -/
theorem looTsallisInfluence_pos_of_homogeneous_rest [DecidableEq ι] [Fintype L] {q : ℝ}
    (hq : 0 < q) {R : Finset ι} {c : ι} (hc : c ∈ R) (hcard : 2 ≤ R.card) {p : ι → L → ℝ}
    (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1)
    {p₀ : L → ℝ} (hrest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ = p₀ ℓ)
    {ℓ₀ : L} (hdiff : p c ℓ₀ ≠ p₀ ℓ₀) :
    0 < looTsallisInfluence q R c p := by
  have herase_card : (R.erase c).card = R.card - 1 := Finset.card_erase_of_mem hc
  have hne' : (R.erase c).Nonempty := Finset.card_pos.mp (by omega)
  have hrest_zero : regionalTsallisFStat q (R.erase c) p = 0 := by
    rw [regionalTsallisFStat]
    have hnum : ∑ ℓ : L, regionalAbsTsallisDiff q (R.erase c) (fun k ↦ p k ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [regionalAbsTsallisDiff_eq_absTsallisDiff,
        absTsallisDiff_eq_zero_iff hq (isProbDist_uniformSubtype hne')
          (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hne'.card_pos))
          (fun k ↦ hp k.1 (Finset.mem_of_mem_erase k.2) ℓ)]
      intro k
      rw [hrest k.1 k.2 ℓ, pooledFreq_def]
      have hconst : ∑ j : R.erase c, ((R.erase c).card : ℝ)⁻¹ * p j.1 ℓ = p₀ ℓ := by
        simp_rw [fun j : R.erase c ↦ hrest j.1 j.2 ℓ]
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne'.card_pos.ne'), one_mul]
      exact hconst.symm
    rw [hnum, zero_div]
  have hne : R.Nonempty := ⟨c, hc⟩
  have hpos_num : 0 < ∑ ℓ : L, regionalAbsTsallisDiff q R (fun k ↦ p k ℓ) := by
    refine Finset.sum_pos' (fun ℓ _ ↦ ?_) ⟨ℓ₀, Finset.mem_univ ℓ₀, ?_⟩
    · rw [regionalAbsTsallisDiff_eq_absTsallisDiff]
      exact absTsallisDiff_nonneg hq (isProbDist_uniformSubtype hne) fun k ↦ hp k.1 k.2 ℓ
    · rw [regionalAbsTsallisDiff_eq_absTsallisDiff]
      have hnn := absTsallisDiff_nonneg hq (isProbDist_uniformSubtype hne)
        fun k ↦ hp k.1 k.2 ℓ₀
      have hne0 : absTsallisDiff q (fun _ : R ↦ ((R.card : ℝ))⁻¹) (fun k : R ↦ p k.1 ℓ₀) ≠ 0 := by
        intro heq
        rw [absTsallisDiff_eq_zero_iff hq (isProbDist_uniformSubtype hne)
          (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hne.card_pos))
          (fun k ↦ hp k.1 k.2 ℓ₀)] at heq
        obtain ⟨k₁, hk₁⟩ := hne'
        have hc_eq := heq ⟨c, hc⟩
        have hk₁_eq := heq ⟨k₁, Finset.mem_of_mem_erase hk₁⟩
        rw [hrest k₁ hk₁ ℓ₀] at hk₁_eq
        exact hdiff (hc_eq.trans hk₁_eq.symm)
      exact lt_of_le_of_ne hnn (Ne.symm hne0)
  have hpos_den : 0 < ∑ ℓ : L, regionalTotalTsallisEntropy q R (fun k ↦ p k ℓ) :=
    lt_of_lt_of_le hpos_num (Finset.sum_le_sum fun ℓ _ ↦ by
      rw [regionalAbsTsallisDiff_eq_absTsallisDiff, regionalTotalTsallisEntropy,
        regionalPooledFreq]
      have hle := absTsallisDiff_le_totalTsallisEntropy hq (isProbDist_uniformSubtype hne)
        fun k ↦ hp k.1 k.2 ℓ
      rw [totalTsallisEntropy_def, pooledFreq_def, ← Finset.mul_sum,
        Finset.sum_coe_sort R (fun k ↦ p k ℓ), inv_mul_eq_div] at hle
      exact hle)
  rw [looTsallisInfluence, hrest_zero, sub_zero, regionalTsallisFStat]
  exact div_pos hpos_num hpos_den

/-! ### 2. Concrete intended-domain non-vacuity and attribution witness -/

private def driverPanel : Fin 3 → Fin 2 → ℝ :=
  ![![1 / 2, 1 / 2], ![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]

private lemma driverPanel_zero_zero : driverPanel 0 0 = 1 / 2 := rfl
private lemma driverPanel_zero_one : driverPanel 0 1 = 1 / 2 := rfl
private lemma driverPanel_one_zero : driverPanel 1 0 = 1 / 4 := rfl
private lemma driverPanel_one_one : driverPanel 1 1 = 1 / 4 := rfl
private lemma driverPanel_two_zero : driverPanel 2 0 = 1 / 4 := rfl
private lemma driverPanel_two_one : driverPanel 2 1 = 1 / 4 := rfl

private def homogenizerPanel : Fin 3 → Fin 2 → ℝ :=
  ![![1 / 2, 1 / 2], ![1 / 4, 1 / 4], ![0, 0]]

private lemma homogenizerPanel_zero_zero : homogenizerPanel 0 0 = 1 / 2 := rfl
private lemma homogenizerPanel_zero_one : homogenizerPanel 0 1 = 1 / 2 := rfl
private lemma homogenizerPanel_one_zero : homogenizerPanel 1 0 = 1 / 4 := rfl
private lemma homogenizerPanel_one_one : homogenizerPanel 1 1 = 1 / 4 := rfl
private lemma homogenizerPanel_two_zero : homogenizerPanel 2 0 = 0 := rfl
private lemma homogenizerPanel_two_one : homogenizerPanel 2 1 = 0 := rfl

/-- Concrete 3-population, 2-locus panels witnessing both positive structure-driving LOO
influence ($\Delta F_2(0) > 0$) and negative homogenizing LOO influence ($\Delta F_2(1) < 0$),
with strictly positive total entropy denominators on both the full region and the leave-one-out
complement (Eq. 6). -/
theorem exists_regional_driver_and_homogenizer :
    (∃ (p₁ : Fin 3 → Fin 2 → ℝ),
      (∀ k ℓ, p₁ k ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 < ∑ ℓ : Fin 2, regionalTotalTsallisEntropy 2 Finset.univ (fun k ↦ p₁ k ℓ)) ∧
      (0 < ∑ ℓ : Fin 2,
        regionalTotalTsallisEntropy 2 (Finset.univ.erase 0) (fun k ↦ p₁ k ℓ)) ∧
      0 < looTsallisInfluence 2 Finset.univ 0 p₁) ∧
    (∃ (p₂ : Fin 3 → Fin 2 → ℝ),
      (∀ k ℓ, p₂ k ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 < ∑ ℓ : Fin 2, regionalTotalTsallisEntropy 2 Finset.univ (fun k ↦ p₂ k ℓ)) ∧
      (0 < ∑ ℓ : Fin 2,
        regionalTotalTsallisEntropy 2 (Finset.univ.erase 1) (fun k ↦ p₂ k ℓ)) ∧
      looTsallisInfluence 2 Finset.univ 1 p₂ < 0) := by
  have hdrv_mem : ∀ k ℓ, driverPanel k ℓ ∈ Set.Icc (0 : ℝ) 1 := by
    intro k ℓ
    fin_cases k <;> fin_cases ℓ
    · change driverPanel 0 0 ∈ _; rw [driverPanel_zero_zero]; norm_num
    · change driverPanel 0 1 ∈ _; rw [driverPanel_zero_one]; norm_num
    · change driverPanel 1 0 ∈ _; rw [driverPanel_one_zero]; norm_num
    · change driverPanel 1 1 ∈ _; rw [driverPanel_one_one]; norm_num
    · change driverPanel 2 0 ∈ _; rw [driverPanel_two_zero]; norm_num
    · change driverPanel 2 1 ∈ _; rw [driverPanel_two_one]; norm_num
  have hhom_mem : ∀ k ℓ, homogenizerPanel k ℓ ∈ Set.Icc (0 : ℝ) 1 := by
    intro k ℓ
    fin_cases k <;> fin_cases ℓ
    · change homogenizerPanel 0 0 ∈ _; rw [homogenizerPanel_zero_zero]; norm_num
    · change homogenizerPanel 0 1 ∈ _; rw [homogenizerPanel_zero_one]; norm_num
    · change homogenizerPanel 1 0 ∈ _; rw [homogenizerPanel_one_zero]; norm_num
    · change homogenizerPanel 1 1 ∈ _; rw [homogenizerPanel_one_one]; norm_num
    · change homogenizerPanel 2 0 ∈ _; rw [homogenizerPanel_two_zero]; norm_num
    · change homogenizerPanel 2 1 ∈ _; rw [homogenizerPanel_two_one]; norm_num
  have herase0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have herase1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have hcard2_12 : (({1, 2} : Finset (Fin 3)).card : ℝ) = 2 := by norm_num
  have hcard2_02 : (({0, 2} : Finset (Fin 3)).card : ℝ) = 2 := by norm_num
  have hcard3 : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by norm_num
  have hpair_12 : ∀ f : Fin 3 → ℝ, ∑ k ∈ ({1, 2} : Finset (Fin 3)), f k = f 1 + f 2 :=
    fun f ↦ Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)
  have hpair_02 : ∀ f : Fin 3 → ℝ, ∑ k ∈ ({0, 2} : Finset (Fin 3)), f k = f 0 + f 2 :=
    fun f ↦ Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)
  refine ⟨⟨driverPanel, hdrv_mem, ?_, ?_, ?_⟩, ⟨homogenizerPanel, hhom_mem, ?_, ?_, ?_⟩⟩
  · simp only [Fin.sum_univ_two, regionalTotalTsallisEntropy, regionalPooledFreq,
      Fin.sum_univ_three, hcard3, binaryTsallisEntropy_two, binaryHeterozygosity_def,
      driverPanel_zero_zero, driverPanel_zero_one, driverPanel_one_zero, driverPanel_one_one,
      driverPanel_two_zero, driverPanel_two_one]
    norm_num
  · simp only [herase0, Fin.sum_univ_two, regionalTotalTsallisEntropy, regionalPooledFreq,
      hpair_12, hcard2_12, binaryTsallisEntropy_two, binaryHeterozygosity_def,
      driverPanel_one_zero, driverPanel_one_one, driverPanel_two_zero, driverPanel_two_one]
    norm_num
  · refine looTsallisInfluence_pos_of_homogeneous_rest (by norm_num) (Finset.mem_univ 0)
      (by simp) (fun k _ ℓ ↦ hdrv_mem k ℓ)
      (p₀ := fun _ ↦ 1 / 4) ?_ (ℓ₀ := 0) (by rw [driverPanel_zero_zero]; norm_num)
    intro k hk ℓ
    fin_cases k
    · simp at hk
    · fin_cases ℓ
      · exact driverPanel_one_zero
      · exact driverPanel_one_one
    · fin_cases ℓ
      · exact driverPanel_two_zero
      · exact driverPanel_two_one
  · simp only [Fin.sum_univ_two, regionalTotalTsallisEntropy, regionalPooledFreq,
      Fin.sum_univ_three, hcard3, binaryTsallisEntropy_two, binaryHeterozygosity_def,
      homogenizerPanel_zero_zero, homogenizerPanel_zero_one, homogenizerPanel_one_zero,
      homogenizerPanel_one_one, homogenizerPanel_two_zero, homogenizerPanel_two_one]
    norm_num
  · simp only [herase1, Fin.sum_univ_two, regionalTotalTsallisEntropy, regionalPooledFreq,
      hpair_02, hcard2_02, binaryTsallisEntropy_two, binaryHeterozygosity_def,
      homogenizerPanel_zero_zero, homogenizerPanel_zero_one, homogenizerPanel_two_zero,
      homogenizerPanel_two_one]
    norm_num
  · have hmean : ∀ ℓ : Fin 2,
        homogenizerPanel 1 ℓ = restPooledFreq Finset.univ 1 (fun k ↦ homogenizerPanel k ℓ) := by
      intro ℓ
      rw [restPooledFreq_def, herase1, hpair_02, hcard2_02]
      fin_cases ℓ
      · change homogenizerPanel 1 0 = (homogenizerPanel 0 0 + homogenizerPanel 2 0) / 2
        rw [homogenizerPanel_one_zero, homogenizerPanel_zero_zero, homogenizerPanel_two_zero]
        norm_num
      · change homogenizerPanel 1 1 = (homogenizerPanel 0 1 + homogenizerPanel 2 1) / 2
        rw [homogenizerPanel_one_one, homogenizerPanel_zero_one, homogenizerPanel_two_one]
        norm_num
    rw [looTsallisInfluence_of_eq_rest_mean 2 (Finset.mem_univ 1) (by simp) hmean]
    have hpos_erase : 0 < regionalTsallisFStat 2 ((Finset.univ : Finset (Fin 3)).erase 1)
        homogenizerPanel := by
      rw [regionalTsallisFStat, herase1]
      have hnum : ∑ ℓ : Fin 2, regionalAbsTsallisDiff 2 {0, 2} (fun k ↦ homogenizerPanel k ℓ) =
          1 / 4 := by
        simp only [Fin.sum_univ_two, regionalAbsTsallisDiff, regionalTotalTsallisEntropy,
          regionalWithinTsallisEntropy, regionalPooledFreq, hpair_02, hcard2_02,
          binaryTsallisEntropy_two, binaryHeterozygosity_def,
          homogenizerPanel_zero_zero, homogenizerPanel_zero_one,
          homogenizerPanel_two_zero, homogenizerPanel_two_one]
        norm_num
      have hden : ∑ ℓ : Fin 2, regionalTotalTsallisEntropy 2 {0, 2} (fun k ↦ homogenizerPanel k ℓ) =
          3 / 4 := by
        simp only [Fin.sum_univ_two, regionalTotalTsallisEntropy, regionalPooledFreq, hpair_02,
          hcard2_02, binaryTsallisEntropy_two, binaryHeterozygosity_def,
          homogenizerPanel_zero_zero, homogenizerPanel_zero_one,
          homogenizerPanel_two_zero, homogenizerPanel_two_one]
        norm_num
      rw [hnum, hden]
      norm_num
    rw [hcard3]
    linarith

end LeaveOneOut

end Papers.arxiv_2511_03063
