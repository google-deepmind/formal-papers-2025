module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Jha, Valentin Leplat, and Anh Huy
   Phan, "Market-Driven Subset Selection for Budgeted Training", arXiv:2510.02456 (v2),
   https://arxiv.org/abs/2510.02456v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2510_02456.MarketFramework

/-!
# Utility Signals, Topic Standardization, and Experimental Pipeline for LMSR Data Selection

This module formalizes Section 5, the topic-conditional signal
standardization of Section 3.4, and the experimental configuration,
label-balance metric, and end-to-end multi-topic selection pipeline of Section 6 of Ashish Jha,
Valentin Leplat, and Anh Huy Phan,
*"Market-Driven Subset Selection for Budgeted Training"* (`arXiv:2510.02456v2`):

1. **Uncertainty-based signals**: length-normalized token-level negative log-likelihood
   `Papers.arxiv_2510_02456.uncertaintySignal`
   ($s_i^{\mathrm{unc}} = -\ell_i^{-1} \sum_{t=1}^{\ell_i}
   \log p_\theta(y_{i,t} \mid x_i, y_{i,<t})$),
   nonnegativity on valid probabilities in $(0, 1]$, zero-uncertainty characterization, length-
   normalization invariance under constant per-token likelihood, and monotonicity with respect to
   model confidence.
2. **Rarity and distributional coverage signals**: $k$-nearest-neighbor anti-density
   `Papers.arxiv_2510_02456.raritySignal`
   ($s_i^{\mathrm{rare}} = k^{-1} \sum_{j \in \mathrm{kNN}(i)} \|\phi(x_i) - \phi(x_j)\|$),
   nonnegativity, translation invariance, and homogeneous scaling under scalar multiplication.
3. **Diversity signals**: cluster centroids `Papers.arxiv_2510_02456.clusterCentroid`,
   centroid-distance diversity `Papers.arxiv_2510_02456.centroidDiversitySignal`
   ($s_i^{\mathrm{div\text{-}cent}} = \|\phi(x_i) - \mu_c\|$), and combined global-and-local
   diversity `Papers.arxiv_2510_02456.combinedDiversitySignal`
   ($s_i^{\mathrm{div}} = \alpha_{\mathrm{cent}} s_i^{\mathrm{div\text{-}cent}} +
   \alpha_{\mathrm{knn}} s_i^{\mathrm{rare}}$), together with nonnegativity, singleton-cluster
   vanishing, and translation invariance.
4. **Robustness and alignment signals**: paraphrase mean reward
   `Papers.arxiv_2510_02456.paraphraseMeanReward`, paraphrase reward variance
   `Papers.arxiv_2510_02456.paraphraseRewardVariance`, and paraphrase-invariance robustness
   `Papers.arxiv_2510_02456.paraphraseRobustnessSignal`
   ($s_i^{\mathrm{robust}} =
   -\mathrm{Var}_{\tilde{x} \sim \mathrm{Para}(x_i)}[r_\theta(\tilde{x}, y_i)]$),
   together with nonpositivity, zero-variance characterization of constant paraphrase reward, and
   shift invariance.
5. **Topic-conditional signal standardization, rank normalization, and outlier clipping**:
   topic-conditional mean `Papers.arxiv_2510_02456.topicMean`, variance
   `Papers.arxiv_2510_02456.topicVariance`, standard deviation
   `Papers.arxiv_2510_02456.topicStdDev`, z-score standardization
   `Papers.arxiv_2510_02456.zScoreStandardize` with within-topic zero-mean and unit-variance
   theorems, empirical quartiles and median/IQR (`Papers.arxiv_2510_02456.topicLowerQuartile`,
   `Papers.arxiv_2510_02456.topicUpperQuartile`, `Papers.arxiv_2510_02456.topicMedian`,
   `Papers.arxiv_2510_02456.topicIQR`), robust median/IQR standardization
   `Papers.arxiv_2510_02456.robustStandardize`, rank-to-$[0, 1]$ normalization
   `Papers.arxiv_2510_02456.rankNormalize`, and symmetric outlier clipping
   `Papers.arxiv_2510_02456.clipSignal` to $[-\tau, \tau]$.
6. **Experimental hyperparameters, label-balance deviation, and end-to-end multi-topic benchmark**:
   default liquidity `Papers.arxiv_2510_02456.defaultLiquidity` ($\beta = 2$) and length-bias
   `Papers.arxiv_2510_02456.defaultLengthBias` ($\gamma = 1.6$), label-balance deviation
   `Papers.arxiv_2510_02456.labelBalanceDeviation`, and concrete 4-example benchmarks verifying
   end-to-end topic standardization, clipping, share aggregation, topic-separable LMSR pricing,
   strictly ordered length-penalized selection scores, budget-feasible greedy selection, perfect
   label balance, and empirical median/IQR robust standardization.

## Main declarations

- `Papers.arxiv_2510_02456.uncertaintySignal`,
  `Papers.arxiv_2510_02456.uncertaintySignal_def`,
  `Papers.arxiv_2510_02456.uncertaintySignal_apply`,
  `Papers.arxiv_2510_02456.uncertaintySignal_zero_length`,
  `Papers.arxiv_2510_02456.uncertaintySignal_nonneg`,
  `Papers.arxiv_2510_02456.uncertaintySignal_eq_zero_iff`,
  `Papers.arxiv_2510_02456.uncertaintySignal_const`,
  `Papers.arxiv_2510_02456.uncertaintySignal_le_of_tokenProb_ge`: length-normalized token-level
  negative log-likelihood uncertainty signal and its basic properties.
- `Papers.arxiv_2510_02456.raritySignal`, `Papers.arxiv_2510_02456.raritySignal_def`,
  `Papers.arxiv_2510_02456.raritySignal_apply`,
  `Papers.arxiv_2510_02456.raritySignal_empty_kNN`,
  `Papers.arxiv_2510_02456.raritySignal_nonneg`,
  `Papers.arxiv_2510_02456.raritySignal_add_const`,
  `Papers.arxiv_2510_02456.raritySignal_smul`: $k$-NN anti-density rarity signal in normed
  embedding spaces.
- `Papers.arxiv_2510_02456.clusterCentroid`, `Papers.arxiv_2510_02456.clusterCentroid_def`,
  `Papers.arxiv_2510_02456.clusterCentroid_empty`,
  `Papers.arxiv_2510_02456.clusterCentroid_singleton`,
  `Papers.arxiv_2510_02456.clusterCentroid_add_const`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal_def`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal_apply`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal_nonneg`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal_singleton_self`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal_add_const`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal_def`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal_apply`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal_nonneg`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal_zero_left`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal_zero_right`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal_add_const`: cluster-centroid and combined
  diversity signals.
- `Papers.arxiv_2510_02456.paraphraseMeanReward`,
  `Papers.arxiv_2510_02456.paraphraseMeanReward_def`,
  `Papers.arxiv_2510_02456.paraphraseRewardVariance`,
  `Papers.arxiv_2510_02456.paraphraseRewardVariance_def`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal_def`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal_apply`,
  `Papers.arxiv_2510_02456.paraphraseRewardVariance_nonneg`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal_nonpos`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal_eq_zero_iff`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal_add_const`: paraphrase-variance robustness
  signal.
- `Papers.arxiv_2510_02456.topicMean`, `Papers.arxiv_2510_02456.topicVariance`,
  `Papers.arxiv_2510_02456.topicStdDev`, `Papers.arxiv_2510_02456.zScoreStandardize`,
  `Papers.arxiv_2510_02456.sum_sub_topicMean_eq_zero`,
  `Papers.arxiv_2510_02456.sum_zScoreStandardize_topicGroup_eq_zero`,
  `Papers.arxiv_2510_02456.mean_sq_zScoreStandardize_topicGroup_eq_one`,
  `Papers.arxiv_2510_02456.topicLowerQuartile`, `Papers.arxiv_2510_02456.topicUpperQuartile`,
  `Papers.arxiv_2510_02456.topicMedian`, `Papers.arxiv_2510_02456.topicIQR`,
  `Papers.arxiv_2510_02456.topicIQR_nonneg`, `Papers.arxiv_2510_02456.topicMedian_add_const`,
  `Papers.arxiv_2510_02456.topicIQR_add_const`,
  `Papers.arxiv_2510_02456.robustStandardize`,
  `Papers.arxiv_2510_02456.robustStandardize_eq_zero_iff`,
  `Papers.arxiv_2510_02456.rankNormalize`, `Papers.arxiv_2510_02456.rankNormalize_mem_Icc`,
  `Papers.arxiv_2510_02456.rankNormalize_mono`,
  `Papers.arxiv_2510_02456.rankNormalize_strictMono`, `Papers.arxiv_2510_02456.clipSignal`,
  `Papers.arxiv_2510_02456.clipSignal_mem_Icc`, `Papers.arxiv_2510_02456.abs_clipSignal_le`,
  `Papers.arxiv_2510_02456.clipSignal_eq_self`, `Papers.arxiv_2510_02456.clipSignal_mono`:
  topic-conditional z-score and median/IQR standardization, rank-to-$[0, 1]$ normalization, and
  outlier clipping.
- `Papers.arxiv_2510_02456.defaultLiquidity`, `Papers.arxiv_2510_02456.defaultLengthBias`,
  `Papers.arxiv_2510_02456.defaultLiquidity_mem_Icc`,
  `Papers.arxiv_2510_02456.defaultLengthBias_mem_Icc`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation_nonneg`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation_eq_zero_iff`,
  `Papers.arxiv_2510_02456.isSimplexWeightOn_benchmarkPrice`,
  `Papers.arxiv_2510_02456.benchmarkScore_strict_order`,
  `Papers.arxiv_2510_02456.zero_mem_benchmarkSelectedFinset`,
  `Papers.arxiv_2510_02456.sum_benchmarkSelectedFinset_le_budget`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation_topTwoBenchmark`,
  `Papers.arxiv_2510_02456.robustStandardize_fin4_witness`: default hyperparameters, label-balance
  deviation, and concrete multi-topic and median/IQR verification.

## Source correspondence

- Section: utility signals for language model training, including
  uncertainty (`Papers.arxiv_2510_02456.uncertaintySignal`), $k$-NN rarity
  (`Papers.arxiv_2510_02456.raritySignal`), centroid and combined diversity
  (`Papers.arxiv_2510_02456.clusterCentroid`,
  `Papers.arxiv_2510_02456.centroidDiversitySignal`,
  `Papers.arxiv_2510_02456.combinedDiversitySignal`), paraphrase robustness
  (`Papers.arxiv_2510_02456.paraphraseMeanReward`,
  `Papers.arxiv_2510_02456.paraphraseRewardVariance`,
  `Papers.arxiv_2510_02456.paraphraseRobustnessSignal`), empirical quartiles and robust
  median/IQR scaling (`Papers.arxiv_2510_02456.topicLowerQuartile`,
  `Papers.arxiv_2510_02456.topicUpperQuartile`, `Papers.arxiv_2510_02456.topicMedian`,
  `Papers.arxiv_2510_02456.topicIQR`, `Papers.arxiv_2510_02456.robustStandardize`),
  rank-to-$[0, 1]$ normalization (`Papers.arxiv_2510_02456.rankNormalize`), and outlier clipping
  (`Papers.arxiv_2510_02456.clipSignal`).
- Section: within-topic z-score standardization
  (`Papers.arxiv_2510_02456.topicMean`, `Papers.arxiv_2510_02456.topicVariance`,
  `Papers.arxiv_2510_02456.topicStdDev`, `Papers.arxiv_2510_02456.zScoreStandardize`,
  `Papers.arxiv_2510_02456.sum_sub_topicMean_eq_zero`,
  `Papers.arxiv_2510_02456.sum_zScoreStandardize_topicGroup_eq_zero`,
  `Papers.arxiv_2510_02456.mean_sq_zScoreStandardize_topicGroup_eq_one`).
- Section, Table,
  Table, and Table: default
  liquidity $\beta = 2.0 \in [0.5, 5.0]$ (`Papers.arxiv_2510_02456.defaultLiquidity`,
  `Papers.arxiv_2510_02456.defaultLiquidity_mem_Icc`), default length-bias
  $\gamma = 1.6 \in [1.4, 1.8]$ (`Papers.arxiv_2510_02456.defaultLengthBias`,
  `Papers.arxiv_2510_02456.defaultLengthBias_mem_Icc`), label-balance deviation
  (`Papers.arxiv_2510_02456.labelBalanceDeviation`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation_nonneg`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation_eq_zero_iff`), and end-to-end multi-topic and
  median/IQR witnesses (`Papers.arxiv_2510_02456.isSimplexWeightOn_benchmarkPrice`,
  `Papers.arxiv_2510_02456.benchmarkScore_strict_order`,
  `Papers.arxiv_2510_02456.zero_mem_benchmarkSelectedFinset`,
  `Papers.arxiv_2510_02456.sum_benchmarkSelectedFinset_le_budget`,
  `Papers.arxiv_2510_02456.labelBalanceDeviation_topTwoBenchmark`,
  `Papers.arxiv_2510_02456.robustStandardize_fin4_witness`).
-/

public section

open Finset Set

namespace Papers.arxiv_2510_02456

section UncertaintySignals

variable {ι : Type*}

/-! ### Uncertainty-based utility signals -/

/-- The length-normalized token-level negative log-likelihood uncertainty signal
$s_i^{\mathrm{unc}} = -\ell_i^{-1}
\sum_{t=0}^{\ell_i - 1} \log p_\theta(y_{i,t} \mid x_i, y_{i,<t})$
for example `i : ι` with response token length `ℓ i` and per-token conditional probabilities
`tokenProb i : ℕ → ℝ`. -/
@[expose] noncomputable def uncertaintySignal (ℓ : ι → ℕ) (tokenProb : ι → ℕ → ℝ) (i : ι) : ℝ :=
  -((ℓ i : ℝ)⁻¹ * ∑ t ∈ Finset.range (ℓ i), Real.log (tokenProb i t))

/-- Function-level definitional expansion of `uncertaintySignal`. -/
lemma uncertaintySignal_def (ℓ : ι → ℕ) (tokenProb : ι → ℕ → ℝ) :
    uncertaintySignal ℓ tokenProb =
      fun i ↦ -((ℓ i : ℝ)⁻¹ * ∑ t ∈ Finset.range (ℓ i), Real.log (tokenProb i t)) :=
  rfl

/-- Pointwise evaluation formula for `uncertaintySignal`. -/
lemma uncertaintySignal_apply (ℓ : ι → ℕ) (tokenProb : ι → ℕ → ℝ) (i : ι) :
    uncertaintySignal ℓ tokenProb i =
      -((ℓ i : ℝ)⁻¹ * ∑ t ∈ Finset.range (ℓ i), Real.log (tokenProb i t)) :=
  rfl

/-- When an example has zero response token length `ℓ i = 0`, `uncertaintySignal` evaluates to
`0`. -/
@[simp, grind =]
theorem uncertaintySignal_zero_length {ℓ : ι → ℕ} (tokenProb : ι → ℕ → ℝ) {i : ι}
    (hℓ : ℓ i = 0) :
    uncertaintySignal ℓ tokenProb i = 0 := by
  simp [uncertaintySignal_apply, hℓ]

/-- When all token conditional probabilities lie in `(0, 1]`, `uncertaintySignal` is
nonnegative. -/
theorem uncertaintySignal_nonneg (ℓ : ι → ℕ) {tokenProb : ι → ℕ → ℝ} {i : ι}
    (hp : ∀ t < ℓ i, 0 < tokenProb i t ∧ tokenProb i t ≤ 1) :
    0 ≤ uncertaintySignal ℓ tokenProb i := by
  rw [uncertaintySignal_apply, Left.nonneg_neg_iff]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonpos fun t ht ↦ ?_
  have ht' : t < ℓ i := Finset.mem_range.mp ht
  exact Real.log_nonpos (hp t ht').1.le (hp t ht').2

/-- For an example of positive token length `0 < ℓ i` with token conditional probabilities in
`(0, 1]`, `uncertaintySignal` equals `0` if and only if every token has conditional probability
`1`. -/
theorem uncertaintySignal_eq_zero_iff {ℓ : ι → ℕ} {tokenProb : ι → ℕ → ℝ} {i : ι}
    (hℓ : 0 < ℓ i) (hp : ∀ t < ℓ i, 0 < tokenProb i t ∧ tokenProb i t ≤ 1) :
    uncertaintySignal ℓ tokenProb i = 0 ↔ ∀ t < ℓ i, tokenProb i t = 1 := by
  have hℓ' : ((ℓ i : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne')
  rw [uncertaintySignal_apply, neg_eq_zero, mul_eq_zero, or_iff_right hℓ',
    ← neg_eq_zero, ← Finset.sum_neg_distrib]
  have hnonneg : ∀ t ∈ Finset.range (ℓ i), 0 ≤ -Real.log (tokenProb i t) := by
    intro t ht
    have ht' : t < ℓ i := Finset.mem_range.mp ht
    exact neg_nonneg.mpr (Real.log_nonpos (hp t ht').1.le (hp t ht').2)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hlog : Real.log (tokenProb i t) = 0 :=
      neg_eq_zero.mp (h t (Finset.mem_range.mpr ht))
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
    · linarith [(hp t ht).1]
    · exact h1
    · linarith [(hp t ht).1]
  · have ht' : t < ℓ i := Finset.mem_range.mp ht
    simp [h t ht']

/-- Length-normalization invariance of `uncertaintySignal`: for any example with positive token
length `0 < ℓ i` and constant per-token conditional probability `p`, the uncertainty score equals
`-Real.log p` independently of the response length `ℓ i`. -/
theorem uncertaintySignal_const {ℓ : ι → ℕ} {i : ι} (hℓ : 0 < ℓ i) (p : ℝ) :
    uncertaintySignal ℓ (fun _ _ ↦ p) i = -Real.log p := by
  have hℓ' : (ℓ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  rw [uncertaintySignal_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ hℓ']

/-- Monotonicity of `uncertaintySignal` with respect to model confidence: larger per-token
conditional probabilities yield a smaller uncertainty score. -/
theorem uncertaintySignal_le_of_tokenProb_ge (ℓ : ι → ℕ) {tokenProb₁ tokenProb₂ : ι → ℕ → ℝ}
    {i : ι} (hp₁ : ∀ t < ℓ i, 0 < tokenProb₁ i t)
    (hle : ∀ t < ℓ i, tokenProb₁ i t ≤ tokenProb₂ i t) :
    uncertaintySignal ℓ tokenProb₂ i ≤ uncertaintySignal ℓ tokenProb₁ i := by
  rw [uncertaintySignal_apply, uncertaintySignal_apply, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have ht' : t < ℓ i := Finset.mem_range.mp ht
  exact Real.log_le_log (hp₁ t ht') (hle t ht')

end UncertaintySignals

section RaritySignals

variable {ι E : Type*}

/-! ### Rarity and distributional coverage signals -/

/-- The $k$-nearest-neighbor anti-density rarity signal
$s_i^{\mathrm{rare}} = |\mathrm{kNN}(i)|^{-1}
\sum_{j \in \mathrm{kNN}(i)} \|\phi(x_i) - \phi(x_j)\|$
for example `i : ι` with nearest-neighbor set `kNN i : Finset ι` and embedding `φ : ι → E`. -/
@[expose] noncomputable def raritySignal [SeminormedAddCommGroup E] (kNN : ι → Finset ι)
    (φ : ι → E) (i : ι) : ℝ :=
  ((kNN i).card : ℝ)⁻¹ * ∑ j ∈ kNN i, ‖φ i - φ j‖

/-- Function-level definitional expansion of `raritySignal`. -/
lemma raritySignal_def [SeminormedAddCommGroup E] (kNN : ι → Finset ι) (φ : ι → E) :
    raritySignal kNN φ = fun i ↦ ((kNN i).card : ℝ)⁻¹ * ∑ j ∈ kNN i, ‖φ i - φ j‖ :=
  rfl

/-- Pointwise evaluation formula for `raritySignal`. -/
lemma raritySignal_apply [SeminormedAddCommGroup E] (kNN : ι → Finset ι) (φ : ι → E) (i : ι) :
    raritySignal kNN φ i = ((kNN i).card : ℝ)⁻¹ * ∑ j ∈ kNN i, ‖φ i - φ j‖ :=
  rfl

/-- When the nearest-neighbor set `kNN i` is empty, `raritySignal` evaluates to `0`. -/
@[simp, grind =]
theorem raritySignal_empty_kNN [SeminormedAddCommGroup E] {kNN : ι → Finset ι} (φ : ι → E)
    {i : ι} (h : kNN i = ∅) :
    raritySignal kNN φ i = 0 := by
  simp [raritySignal_apply, h]

/-- `raritySignal` is nonnegative for all neighbor sets and embeddings. -/
theorem raritySignal_nonneg [SeminormedAddCommGroup E] (kNN : ι → Finset ι) (φ : ι → E)
    (i : ι) :
    0 ≤ raritySignal kNN φ i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Translation invariance of `raritySignal` under a uniform embedding shift `v`. -/
@[simp]
theorem raritySignal_add_const [SeminormedAddCommGroup E] (kNN : ι → Finset ι) (φ : ι → E)
    (v : E) (i : ι) :
    raritySignal kNN (fun j ↦ φ j + v) i = raritySignal kNN φ i := by
  simp only [raritySignal_apply, add_sub_add_right_eq_sub]

/-- Homogeneous scaling of `raritySignal`: scaling embeddings by `c : ℝ` scales the rarity score
by `|c|`. -/
theorem raritySignal_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E] (kNN : ι → Finset ι)
    (φ : ι → E) (c : ℝ) (i : ι) :
    raritySignal kNN (fun j ↦ c • φ j) i = |c| * raritySignal kNN φ i := by
  simp only [raritySignal_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
  ring

end RaritySignals

section DiversitySignals

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Centroid and combined diversity signals -/

/-- The empirical centroid $\mu_c = |c|^{-1} \sum_{j \in c} \phi(x_j)$ of a cluster
`cluster : Finset ι` under embedding `φ : ι → E`. -/
@[expose] noncomputable def clusterCentroid (cluster : Finset ι) (φ : ι → E) : E :=
  (cluster.card : ℝ)⁻¹ • ∑ j ∈ cluster, φ j

/-- Definitional expansion of `clusterCentroid`. -/
lemma clusterCentroid_def (cluster : Finset ι) (φ : ι → E) :
    clusterCentroid cluster φ = (cluster.card : ℝ)⁻¹ • ∑ j ∈ cluster, φ j :=
  rfl

/-- The centroid of the empty cluster `∅` is `0`. -/
@[simp, grind =]
theorem clusterCentroid_empty (φ : ι → E) :
    clusterCentroid (∅ : Finset ι) φ = 0 := by
  simp [clusterCentroid_def]

/-- The centroid of a singleton cluster `{i}` equals `φ i`. -/
@[simp, grind =]
theorem clusterCentroid_singleton (i : ι) (φ : ι → E) :
    clusterCentroid ({i} : Finset ι) φ = φ i := by
  simp [clusterCentroid_def]

/-- Translating all embeddings by `v` translates `clusterCentroid` of any nonempty cluster by
`v`. -/
theorem clusterCentroid_add_const {cluster : Finset ι} (hc : cluster.Nonempty) (φ : ι → E)
    (v : E) :
    clusterCentroid cluster (fun j ↦ φ j + v) = clusterCentroid cluster φ + v := by
  have hcard : (cluster.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.card_pos.ne'
  rw [clusterCentroid_def, clusterCentroid_def, Finset.sum_add_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The cluster-centroid distance diversity signal
$s_i^{\mathrm{div\text{-}cent}} = \|\phi(x_i) - \mu_{c(i)}\|$ for example `i : ι` with cluster
assignment `cluster : ι → Finset ι` and embedding `φ : ι → E`. -/
@[expose] noncomputable def centroidDiversitySignal (cluster : ι → Finset ι) (φ : ι → E)
    (i : ι) : ℝ :=
  ‖φ i - clusterCentroid (cluster i) φ‖

/-- Function-level definitional expansion of `centroidDiversitySignal`. -/
lemma centroidDiversitySignal_def (cluster : ι → Finset ι) (φ : ι → E) :
    centroidDiversitySignal cluster φ = fun i ↦ ‖φ i - clusterCentroid (cluster i) φ‖ :=
  rfl

/-- Pointwise evaluation formula for `centroidDiversitySignal`. -/
lemma centroidDiversitySignal_apply (cluster : ι → Finset ι) (φ : ι → E) (i : ι) :
    centroidDiversitySignal cluster φ i = ‖φ i - clusterCentroid (cluster i) φ‖ :=
  rfl

/-- `centroidDiversitySignal` is nonnegative for all clusters and embeddings. -/
theorem centroidDiversitySignal_nonneg (cluster : ι → Finset ι) (φ : ι → E) (i : ι) :
    0 ≤ centroidDiversitySignal cluster φ i :=
  norm_nonneg _

/-- When example `i` forms its own singleton cluster `{i}`, `centroidDiversitySignal` evaluates to
`0`. -/
@[simp, grind =]
theorem centroidDiversitySignal_singleton_self {cluster : ι → Finset ι} (φ : ι → E) {i : ι}
    (h : cluster i = {i}) :
    centroidDiversitySignal cluster φ i = 0 := by
  simp [centroidDiversitySignal_apply, h]

/-- Translation invariance of `centroidDiversitySignal` on a nonempty cluster. -/
theorem centroidDiversitySignal_add_const {cluster : ι → Finset ι} (φ : ι → E) (v : E) {i : ι}
    (hc : (cluster i).Nonempty) :
    centroidDiversitySignal cluster (fun j ↦ φ j + v) i =
      centroidDiversitySignal cluster φ i := by
  rw [centroidDiversitySignal_apply, centroidDiversitySignal_apply, clusterCentroid_add_const hc,
    add_sub_add_right_eq_sub]

/-- The combined global-and-local diversity signal
$s_i^{\mathrm{div}} = \alpha_{\mathrm{cent}} s_i^{\mathrm{div\text{-}cent}} +
\alpha_{\mathrm{knn}} s_i^{\mathrm{rare}}$ combining cluster-centroid distance with $k$-NN
anti-density rarity. -/
@[expose] noncomputable def combinedDiversitySignal (αCent αKnn : ℝ) (cluster kNN : ι → Finset ι)
    (φ : ι → E) (i : ι) : ℝ :=
  αCent * centroidDiversitySignal cluster φ i + αKnn * raritySignal kNN φ i

/-- Function-level definitional expansion of `combinedDiversitySignal`. -/
lemma combinedDiversitySignal_def (αCent αKnn : ℝ) (cluster kNN : ι → Finset ι) (φ : ι → E) :
    combinedDiversitySignal αCent αKnn cluster kNN φ =
      fun i ↦ αCent * centroidDiversitySignal cluster φ i + αKnn * raritySignal kNN φ i :=
  rfl

/-- Pointwise evaluation formula for `combinedDiversitySignal`. -/
lemma combinedDiversitySignal_apply (αCent αKnn : ℝ) (cluster kNN : ι → Finset ι) (φ : ι → E)
    (i : ι) :
    combinedDiversitySignal αCent αKnn cluster kNN φ i =
      αCent * centroidDiversitySignal cluster φ i + αKnn * raritySignal kNN φ i :=
  rfl

/-- For nonnegative combination weights `0 ≤ αCent` and `0 ≤ αKnn`, `combinedDiversitySignal` is
nonnegative. -/
theorem combinedDiversitySignal_nonneg {αCent αKnn : ℝ} (hCent : 0 ≤ αCent) (hKnn : 0 ≤ αKnn)
    (cluster kNN : ι → Finset ι) (φ : ι → E) (i : ι) :
    0 ≤ combinedDiversitySignal αCent αKnn cluster kNN φ i :=
  add_nonneg (mul_nonneg hCent (centroidDiversitySignal_nonneg cluster φ i))
    (mul_nonneg hKnn (raritySignal_nonneg kNN φ i))

/-- When `αCent = 0`, `combinedDiversitySignal` reduces to the weighted rarity term
`αKnn * raritySignal kNN φ i`. -/
@[simp, grind =]
theorem combinedDiversitySignal_zero_left (αKnn : ℝ) (cluster kNN : ι → Finset ι) (φ : ι → E)
    (i : ι) :
    combinedDiversitySignal 0 αKnn cluster kNN φ i = αKnn * raritySignal kNN φ i := by
  simp [combinedDiversitySignal_apply]

/-- When `αKnn = 0`, `combinedDiversitySignal` reduces to the weighted centroid term
`αCent * centroidDiversitySignal cluster φ i`. -/
@[simp, grind =]
theorem combinedDiversitySignal_zero_right (αCent : ℝ) (cluster kNN : ι → Finset ι) (φ : ι → E)
    (i : ι) :
    combinedDiversitySignal αCent 0 cluster kNN φ i =
      αCent * centroidDiversitySignal cluster φ i := by
  simp [combinedDiversitySignal_apply]

/-- Translation invariance of `combinedDiversitySignal` on a nonempty cluster. -/
theorem combinedDiversitySignal_add_const (αCent αKnn : ℝ) {cluster : ι → Finset ι}
    (kNN : ι → Finset ι) (φ : ι → E) (v : E) {i : ι} (hc : (cluster i).Nonempty) :
    combinedDiversitySignal αCent αKnn cluster kNN (fun j ↦ φ j + v) i =
      combinedDiversitySignal αCent αKnn cluster kNN φ i := by
  rw [combinedDiversitySignal_apply, combinedDiversitySignal_apply,
    centroidDiversitySignal_add_const φ v hc, raritySignal_add_const]

end DiversitySignals

section RobustnessSignals

variable {ι π : Type*}

/-! ### Robustness and alignment signals -/

/-- The empirical mean reward $|P|^{-1} \sum_{p \in P} r(p)$ across a finite paraphrase set
`P : Finset π` with reward function `r : π → ℝ`. -/
@[expose] noncomputable def paraphraseMeanReward (P : Finset π) (r : π → ℝ) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ p ∈ P, r p

/-- The empirical reward variance
$\mathrm{Var}_{p \in P}[r(p)] = |P|^{-1} \sum_{p \in P} (r(p) - \bar{r}_P)^2$ across a finite
paraphrase set `P : Finset π`. -/
@[expose] noncomputable def paraphraseRewardVariance (P : Finset π) (r : π → ℝ) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ p ∈ P, (r p - paraphraseMeanReward P r) ^ 2

/-- The paraphrase-invariance robustness signal
$s_i^{\mathrm{robust}} = -\mathrm{Var}_{p \in \mathrm{Para}(x_i)}[r_\theta(p, y_i)]$ for example
`i : ι` with paraphrase set `para i : Finset π` and reward evaluations `reward i : π → ℝ`. -/
@[expose] noncomputable def paraphraseRobustnessSignal (para : ι → Finset π) (reward : ι → π → ℝ)
    (i : ι) : ℝ :=
  -paraphraseRewardVariance (para i) (reward i)

/-- Definitional expansion of `paraphraseMeanReward`. -/
lemma paraphraseMeanReward_def (P : Finset π) (r : π → ℝ) :
    paraphraseMeanReward P r = (P.card : ℝ)⁻¹ * ∑ p ∈ P, r p :=
  rfl

/-- Definitional expansion of `paraphraseRewardVariance`. -/
lemma paraphraseRewardVariance_def (P : Finset π) (r : π → ℝ) :
    paraphraseRewardVariance P r =
      (P.card : ℝ)⁻¹ * ∑ p ∈ P, (r p - paraphraseMeanReward P r) ^ 2 :=
  rfl

/-- Function-level definitional expansion of `paraphraseRobustnessSignal`. -/
lemma paraphraseRobustnessSignal_def (para : ι → Finset π) (reward : ι → π → ℝ) :
    paraphraseRobustnessSignal para reward =
      fun i ↦ -paraphraseRewardVariance (para i) (reward i) :=
  rfl

/-- Pointwise evaluation formula for `paraphraseRobustnessSignal`. -/
lemma paraphraseRobustnessSignal_apply (para : ι → Finset π) (reward : ι → π → ℝ) (i : ι) :
    paraphraseRobustnessSignal para reward i = -paraphraseRewardVariance (para i) (reward i) :=
  rfl

/-- `paraphraseRewardVariance` is nonnegative for all paraphrase sets and reward functions. -/
theorem paraphraseRewardVariance_nonneg (P : Finset π) (r : π → ℝ) :
    0 ≤ paraphraseRewardVariance P r :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `paraphraseRobustnessSignal` is nonpositive for all examples. -/
theorem paraphraseRobustnessSignal_nonpos (para : ι → Finset π) (reward : ι → π → ℝ) (i : ι) :
    paraphraseRobustnessSignal para reward i ≤ 0 := by
  rw [paraphraseRobustnessSignal_apply, neg_nonpos]
  exact paraphraseRewardVariance_nonneg (para i) (reward i)

/-- On a nonempty paraphrase set `para i`, `paraphraseRobustnessSignal` achieves its maximum value
`0` if and only if every paraphrase receives reward equal to the paraphrase mean reward. -/
theorem paraphraseRobustnessSignal_eq_zero_iff {para : ι → Finset π} {reward : ι → π → ℝ}
    {i : ι} (hP : (para i).Nonempty) :
    paraphraseRobustnessSignal para reward i = 0 ↔
      ∀ p ∈ para i, reward i p = paraphraseMeanReward (para i) (reward i) := by
  have hcard : (((para i).card : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hP.card_pos.ne')
  rw [paraphraseRobustnessSignal_apply, paraphraseRewardVariance_def, neg_eq_zero, mul_eq_zero,
    or_iff_right hcard, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun p _ ↦ ?_
  rw [sq_eq_zero_iff, sub_eq_zero]

/-- Adding a constant shift `c` to the paraphrase rewards of example `i` leaves
`paraphraseRobustnessSignal` invariant when `(para i).Nonempty`. -/
theorem paraphraseRobustnessSignal_add_const (para : ι → Finset π) (reward : ι → π → ℝ)
    (c : ℝ) {i : ι} (hP : (para i).Nonempty) :
    paraphraseRobustnessSignal para (fun j p ↦ reward j p + c) i =
      paraphraseRobustnessSignal para reward i := by
  have hcard : ((para i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  have hmean :
      paraphraseMeanReward (para i) (fun p ↦ reward i p + c) =
        paraphraseMeanReward (para i) (reward i) + c := by
    rw [paraphraseMeanReward_def, paraphraseMeanReward_def, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hcard]
  simp only [paraphraseRobustnessSignal_apply, paraphraseRewardVariance_def, hmean,
    add_sub_add_right_eq_sub]

end RobustnessSignals

section StandardizationAndClipping

variable {ι τ : Type*}

/-! ### Topic-conditional signal standardization, rank normalization, and outlier clipping -/

/-- The topic-conditional empirical mean
$\mu_t = |\mathcal{I}_t|^{-1} \sum_{j \in \mathcal{I}_t} s_j$ of signal `sig : ι → ℝ` over topic
group `topicGroup s topic t`. -/
@[expose] noncomputable def topicMean [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  ((topicGroup s topic t).card : ℝ)⁻¹ * ∑ j ∈ topicGroup s topic t, sig j

/-- The topic-conditional empirical variance
$(\sigma_t)^2 = |\mathcal{I}_t|^{-1} \sum_{j \in \mathcal{I}_t} (s_j - \mu_t)^2$ of signal
`sig : ι → ℝ` over topic group `topicGroup s topic t`. -/
@[expose] noncomputable def topicVariance [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  ((topicGroup s topic t).card : ℝ)⁻¹ *
    ∑ j ∈ topicGroup s topic t, (sig j - topicMean s topic sig t) ^ 2

/-- The topic-conditional empirical standard deviation $\sigma_t = \sqrt{(\sigma_t)^2}$ of signal
`sig : ι → ℝ` over topic group `topicGroup s topic t`. -/
@[expose] noncomputable def topicStdDev [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  Real.sqrt (topicVariance s topic sig t)

/-- Topic-conditional z-score signal standardization
$\tilde{s}_i = (s_i - \mu_{t(i)}) / \sigma_{t(i)}$ within the topic group of example `i`. -/
@[expose] noncomputable def zScoreStandardize [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (i : ι) : ℝ :=
  (sig i - topicMean s topic sig (topic i)) / topicStdDev s topic sig (topic i)

/-- Definitional expansion of `topicMean`. -/
lemma topicMean_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) (t : τ) :
    topicMean s topic sig t =
      ((topicGroup s topic t).card : ℝ)⁻¹ * ∑ j ∈ topicGroup s topic t, sig j :=
  rfl

/-- Definitional expansion of `topicVariance`. -/
lemma topicVariance_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) (t : τ) :
    topicVariance s topic sig t =
      ((topicGroup s topic t).card : ℝ)⁻¹ *
        ∑ j ∈ topicGroup s topic t, (sig j - topicMean s topic sig t) ^ 2 :=
  rfl

/-- Definitional expansion of `topicStdDev`. -/
lemma topicStdDev_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) (t : τ) :
    topicStdDev s topic sig t = Real.sqrt (topicVariance s topic sig t) :=
  rfl

/-- Function-level definitional expansion of `zScoreStandardize`. -/
lemma zScoreStandardize_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) :
    zScoreStandardize s topic sig =
      fun i ↦ (sig i - topicMean s topic sig (topic i)) / topicStdDev s topic sig (topic i) :=
  rfl

/-- Pointwise evaluation formula for `zScoreStandardize`. -/
lemma zScoreStandardize_apply [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (i : ι) :
    zScoreStandardize s topic sig i =
      (sig i - topicMean s topic sig (topic i)) / topicStdDev s topic sig (topic i) :=
  rfl

/-- `topicVariance` is nonnegative for all pools, topics, and signals. -/
theorem topicVariance_nonneg [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (t : τ) :
    0 ≤ topicVariance s topic sig t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `topicStdDev` is nonnegative for all pools, topics, and signals. -/
theorem topicStdDev_nonneg [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (t : τ) :
    0 ≤ topicStdDev s topic sig t :=
  Real.sqrt_nonneg _

/-- On any nonempty topic group `topicGroup s topic t`, the deviations from `topicMean` sum to
`0`. -/
theorem sum_sub_topicMean_eq_zero [DecidableEq τ] {s : Finset ι} {topic : ι → τ} (sig : ι → ℝ)
    {t : τ} (ht : (topicGroup s topic t).Nonempty) :
    ∑ j ∈ topicGroup s topic t, (sig j - topicMean s topic sig t) = 0 := by
  have hcard : ((topicGroup s topic t).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ht.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, topicMean_def,
    mul_inv_cancel_left₀ hcard, sub_self]

/-- Within every topic group `topicGroup s topic t`, the z-score standardized signal
`zScoreStandardize` sums to `0`. -/
@[simp, grind =]
theorem sum_zScoreStandardize_topicGroup_eq_zero [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) :
    ∑ j ∈ topicGroup s topic t, zScoreStandardize s topic sig j = 0 := by
  by_cases ht : (topicGroup s topic t).Nonempty
  · have hcongr :
        ∑ j ∈ topicGroup s topic t, zScoreStandardize s topic sig j =
          (∑ j ∈ topicGroup s topic t, (sig j - topicMean s topic sig t)) /
            topicStdDev s topic sig t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [zScoreStandardize_apply, (mem_topicGroup.mp hj).2]
    rw [hcongr, sum_sub_topicMean_eq_zero sig ht, zero_div]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]

/-- On any topic group with positive standard deviation `0 < topicStdDev s topic sig t`, the mean
squared z-score standardized signal equals `1` (unit topic-conditional variance). -/
theorem mean_sq_zScoreStandardize_topicGroup_eq_one [DecidableEq τ] {s : Finset ι}
    {topic : ι → τ} {sig : ι → ℝ} {t : τ} (hσ : 0 < topicStdDev s topic sig t) :
    ((topicGroup s topic t).card : ℝ)⁻¹ *
      ∑ j ∈ topicGroup s topic t, (zScoreStandardize s topic sig j) ^ 2 = 1 := by
  have hvar_pos : 0 < topicVariance s topic sig t := by
    rw [topicStdDev_def] at hσ
    exact Real.sqrt_pos.mp hσ
  have hsq : topicStdDev s topic sig t ^ 2 = topicVariance s topic sig t := by
    rw [topicStdDev_def, Real.sq_sqrt hvar_pos.le]
  have hcongr :
      ∑ j ∈ topicGroup s topic t, (zScoreStandardize s topic sig j) ^ 2 =
        (∑ j ∈ topicGroup s topic t, (sig j - topicMean s topic sig t) ^ 2) /
          topicVariance s topic sig t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [zScoreStandardize_apply, (mem_topicGroup.mp hj).2, div_pow, hsq]
  rw [hcongr, ← mul_div_assoc, ← topicVariance_def, div_self hvar_pos.ne']

section EmpiricalQuartilesAndRank

/-- The empirical lower quartile (25th-percentile order statistic) of signal `sig : ι → ℝ` over
topic group `topicGroup s topic t`, returning `0` on an empty group. -/
@[expose] noncomputable def topicLowerQuartile [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  let L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance
  @ite ℝ (L = []) (Classical.propDecidable _) 0 L[L.length / 4]!

/-- The empirical upper quartile (75th-percentile order statistic) of signal `sig : ι → ℝ` over
topic group `topicGroup s topic t`, returning `0` on an empty group. -/
@[expose] noncomputable def topicUpperQuartile [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  let L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance
  @ite ℝ (L = []) (Classical.propDecidable _) 0 L[(3 * L.length) / 4]!

/-- The empirical median of signal `sig : ι → ℝ` over topic group `topicGroup s topic t`,
computed as the midpoint of the two middle order statistics (or `0` on an empty group). -/
@[expose] noncomputable def topicMedian [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  let L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance
  @ite ℝ (L = []) (Classical.propDecidable _) 0 ((L[(L.length - 1) / 2]! + L[L.length / 2]!) / 2)

/-- The empirical interquartile range $\mathrm{IQR}_t(s) = Q_{3,t}(s) - Q_{1,t}(s)$ of signal
`sig : ι → ℝ` over topic group `topicGroup s topic t`. -/
@[expose] noncomputable def topicIQR [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (t : τ) : ℝ :=
  topicUpperQuartile s topic sig t - topicLowerQuartile s topic sig t

/-- Robust topic-conditional signal standardization using the empirical within-topic median and
interquartile range:
$\tilde{s}_i = (s_i - \mathrm{median}_{t(i)}(s)) / \mathrm{IQR}_{t(i)}(s)$. -/
@[expose] noncomputable def robustStandardize [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (i : ι) : ℝ :=
  (sig i - topicMedian s topic sig (topic i)) / topicIQR s topic sig (topic i)

/-- Definitional expansion of `topicLowerQuartile`. -/
lemma topicLowerQuartile_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (t : τ) :
    topicLowerQuartile s topic sig t =
      let L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
        (Classical.decRel _) inferInstance inferInstance inferInstance
      @ite ℝ (L = []) (Classical.propDecidable _) 0 L[L.length / 4]! :=
  rfl

/-- Definitional expansion of `topicUpperQuartile`. -/
lemma topicUpperQuartile_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (t : τ) :
    topicUpperQuartile s topic sig t =
      let L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
        (Classical.decRel _) inferInstance inferInstance inferInstance
      @ite ℝ (L = []) (Classical.propDecidable _) 0 L[(3 * L.length) / 4]! :=
  rfl

/-- Definitional expansion of `topicMedian`. -/
lemma topicMedian_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) (t : τ) :
    topicMedian s topic sig t =
      let L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
        (Classical.decRel _) inferInstance inferInstance inferInstance
      @ite ℝ (L = []) (Classical.propDecidable _) 0
        ((L[(L.length - 1) / 2]! + L[L.length / 2]!) / 2) :=
  rfl

/-- Definitional expansion of `topicIQR`. -/
lemma topicIQR_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) (t : τ) :
    topicIQR s topic sig t = topicUpperQuartile s topic sig t - topicLowerQuartile s topic sig t :=
  rfl

/-- Function-level definitional expansion of `robustStandardize`. -/
lemma robustStandardize_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) :
    robustStandardize s topic sig =
      fun i ↦ (sig i - topicMedian s topic sig (topic i)) / topicIQR s topic sig (topic i) :=
  rfl

/-- Pointwise evaluation formula for `robustStandardize`. -/
lemma robustStandardize_apply [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (i : ι) :
    robustStandardize s topic sig i =
      (sig i - topicMedian s topic sig (topic i)) / topicIQR s topic sig (topic i) :=
  rfl

private lemma topicSorted_map_add_const [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (sig : ι → ℝ) (c : ℝ) (t : τ) :
    @Multiset.sort ℝ ((topicGroup s topic t).val.map (fun j ↦ sig j + c)) (· ≤ ·)
        (Classical.decRel _) inferInstance inferInstance inferInstance =
      (@Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
        (Classical.decRel _) inferInstance inferInstance inferInstance).map (· + c) := by
  have hmap :
      (topicGroup s topic t).val.map (fun j ↦ sig j + c) =
        ((topicGroup s topic t).val.map sig).map (· + c) := by
    simp [Multiset.map_map]
  rw [hmap, ← @Multiset.map_sort ℝ ℝ (· + c) ((topicGroup s topic t).val.map sig) (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance]
  intro a _ b _
  exact (add_le_add_iff_right c).symm

/-- `topicIQR` is nonnegative for all pools, topic assignments, signals, and topics. -/
theorem topicIQR_nonneg [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ) (t : τ) :
    0 ≤ topicIQR s topic sig t := by
  classical
  rw [topicIQR_def, topicUpperQuartile_def, topicLowerQuartile_def]
  set L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance
  by_cases hL : L = []
  · simp [hL]
  · simp only [hL, ↓reduceIte, sub_nonneg]
    have hlen : 0 < L.length := List.length_pos_of_ne_nil hL
    have hi : L.length / 4 < L.length := by omega
    have hj : (3 * L.length) / 4 < L.length := by omega
    have hij : L.length / 4 ≤ (3 * L.length) / 4 := by omega
    have hmono : Monotone L.get :=
      (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)).monotone_get
    have hle : L[L.length / 4] ≤ L[(3 * L.length) / 4] :=
      hmono (Fin.mk_le_mk.mpr hij)
    rw [getElem!_pos L (L.length / 4) hi, getElem!_pos L ((3 * L.length) / 4) hj]
    exact hle

/-- Adding a constant shift `c` to the signal translates `topicMedian` on any nonempty topic group
by `c`. -/
theorem topicMedian_add_const [DecidableEq τ] {s : Finset ι} {topic : ι → τ} (sig : ι → ℝ)
    (c : ℝ) {t : τ} (ht : (topicGroup s topic t).Nonempty) :
    topicMedian s topic (fun j ↦ sig j + c) t = topicMedian s topic sig t + c := by
  classical
  rw [topicMedian_def, topicMedian_def, topicSorted_map_add_const]
  set L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
    (Classical.decRel _) inferInstance inferInstance inferInstance
  have hlen : 0 < L.length := by
    rw [show L.length = (topicGroup s topic t).card from by
      simp only [L, Multiset.length_sort, Multiset.card_map, Finset.card_val]]
    exact ht.card_pos
  have hL : L ≠ [] := List.ne_nil_of_length_pos hlen
  have hL' : L.map (· + c) ≠ [] := by simp [hL]
  have hk1 : (L.length - 1) / 2 < L.length := by omega
  have hk2 : L.length / 2 < L.length := by omega
  simp only [hL, hL', ↓reduceIte, List.length_map]
  have he1 : (L.map (· + c))[(L.length - 1) / 2]! = L[(L.length - 1) / 2]! + c := by
    rw [getElem!_pos (L.map (· + c)) _ (by simpa using hk1), List.getElem_map,
      getElem!_pos L _ hk1]
  have he2 : (L.map (· + c))[L.length / 2]! = L[L.length / 2]! + c := by
    rw [getElem!_pos (L.map (· + c)) _ (by simpa using hk2), List.getElem_map,
      getElem!_pos L _ hk2]
  rw [he1, he2]
  ring

/-- Adding a constant shift `c` to the signal leaves `topicIQR` invariant. -/
theorem topicIQR_add_const [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (sig : ι → ℝ)
    (c : ℝ) (t : τ) :
    topicIQR s topic (fun j ↦ sig j + c) t = topicIQR s topic sig t := by
  classical
  by_cases ht : (topicGroup s topic t).Nonempty
  · rw [topicIQR_def, topicIQR_def, topicUpperQuartile_def, topicUpperQuartile_def,
      topicLowerQuartile_def, topicLowerQuartile_def, topicSorted_map_add_const]
    set L := @Multiset.sort ℝ ((topicGroup s topic t).val.map sig) (· ≤ ·)
      (Classical.decRel _) inferInstance inferInstance inferInstance
    have hlen : 0 < L.length := by
      rw [show L.length = (topicGroup s topic t).card from by
        simp only [L, Multiset.length_sort, Multiset.card_map, Finset.card_val]]
      exact ht.card_pos
    have hL : L ≠ [] := List.ne_nil_of_length_pos hlen
    have hL' : L.map (· + c) ≠ [] := by simp [hL]
    have hi : L.length / 4 < L.length := by omega
    have hj : (3 * L.length) / 4 < L.length := by omega
    simp only [hL, hL', ↓reduceIte, List.length_map]
    have he1 : (L.map (· + c))[L.length / 4]! = L[L.length / 4]! + c := by
      rw [getElem!_pos (L.map (· + c)) _ (by simpa using hi), List.getElem_map,
        getElem!_pos L _ hi]
    have he2 : (L.map (· + c))[(3 * L.length) / 4]! = L[(3 * L.length) / 4]! + c := by
      rw [getElem!_pos (L.map (· + c)) _ (by simpa using hj), List.getElem_map,
        getElem!_pos L _ hj]
    rw [he1, he2]
    ring
  · have hmt : topicGroup s topic t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [topicIQR_def, topicUpperQuartile_def, topicLowerQuartile_def, hmt]

/-- When the topic interquartile range `topicIQR s topic sig (topic i)` is nonzero,
`robustStandardize` vanishes at `i` if and only if `sig i = topicMedian s topic sig (topic i)`. -/
theorem robustStandardize_eq_zero_iff [DecidableEq τ] {s : Finset ι} {topic : ι → τ}
    {sig : ι → ℝ} {i : ι} (hiqr : topicIQR s topic sig (topic i) ≠ 0) :
    robustStandardize s topic sig i = 0 ↔ sig i = topicMedian s topic sig (topic i) := by
  rw [robustStandardize_apply, div_eq_zero_iff, or_iff_left hiqr, sub_eq_zero]

/-- Empirical rank-to-$[0, 1]$ normalization
$r_i = |\{j \in s \mid s_j \le s_i\}| / |s|$ mapping heavy-tailed signals onto $[0, 1]$ before
standardization. -/
@[expose] noncomputable def rankNormalize (s : Finset ι) (sig : ι → ℝ) (i : ι) : ℝ :=
  ((@Finset.filter ι (fun j ↦ sig j ≤ sig i) (Classical.decPred _) s).card : ℝ) / (s.card : ℝ)

/-- Function-level definitional expansion of `rankNormalize`. -/
lemma rankNormalize_def (s : Finset ι) (sig : ι → ℝ) :
    rankNormalize s sig = fun i ↦
      ((@Finset.filter ι (fun j ↦ sig j ≤ sig i) (Classical.decPred _) s).card : ℝ) /
        (s.card : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `rankNormalize`. -/
lemma rankNormalize_apply (s : Finset ι) (sig : ι → ℝ) (i : ι) :
    rankNormalize s sig i =
      ((@Finset.filter ι (fun j ↦ sig j ≤ sig i) (Classical.decPred _) s).card : ℝ) /
        (s.card : ℝ) :=
  rfl

/-- `rankNormalize s sig i` lies in `Set.Icc 0 1` for all finite pools `s`, signals `sig`, and
examples `i`. -/
theorem rankNormalize_mem_Icc (s : Finset ι) (sig : ι → ℝ) (i : ι) :
    rankNormalize s sig i ∈ Set.Icc 0 1 := by
  rw [rankNormalize_apply, Set.mem_Icc]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- `rankNormalize` is monotone with respect to raw signal order: `sig i ≤ sig j` implies
`rankNormalize s sig i ≤ rankNormalize s sig j`. -/
theorem rankNormalize_mono (s : Finset ι) {sig : ι → ℝ} {i j : ι} (hij : sig i ≤ sig j) :
    rankNormalize s sig i ≤ rankNormalize s sig j := by
  rw [rankNormalize_apply, rankNormalize_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans hij⟩

/-- For any example `j ∈ s` with `sig i < sig j`, `rankNormalize` is strictly monotone:
`rankNormalize s sig i < rankNormalize s sig j`. -/
theorem rankNormalize_strictMono {s : Finset ι} {sig : ι → ℝ} {i j : ι} (hj : j ∈ s)
    (hij : sig i < sig j) :
    rankNormalize s sig i < rankNormalize s sig j := by
  rw [rankNormalize_apply, rankNormalize_apply]
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
  refine div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card ?_)) hs_pos
  rw [Finset.ssubset_def]
  refine ⟨fun k hk ↦ ?_, fun hns ↦ ?_⟩
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans hij.le⟩
  · exact not_le.mpr hij (Finset.mem_filter.mp (hns (Finset.mem_filter.mpr ⟨hj, le_rfl⟩))).2

end EmpiricalQuartilesAndRank

/-- Symmetric outlier clipping of a standardized signal value `x : ℝ` to the interval
$[-\tau, \tau]$. -/
@[expose] def clipSignal (τ x : ℝ) : ℝ :=
  max (-τ) (min τ x)

/-- Function-level definitional expansion of `clipSignal`. -/
lemma clipSignal_def (τ : ℝ) :
    clipSignal τ = fun x ↦ max (-τ) (min τ x) :=
  rfl

/-- Pointwise evaluation formula for `clipSignal`. -/
lemma clipSignal_apply (τ x : ℝ) :
    clipSignal τ x = max (-τ) (min τ x) :=
  rfl

/-- For `0 ≤ τ`, `clipSignal τ x` lies in `Set.Icc (-τ) τ`. -/
theorem clipSignal_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    clipSignal τ x ∈ Set.Icc (-τ) τ := by
  rw [clipSignal_apply, Set.mem_Icc]
  exact ⟨le_max_left (-τ) (min τ x), max_le (by linarith) (min_le_left τ x)⟩

/-- For `0 ≤ τ`, `|clipSignal τ x| ≤ τ`. -/
theorem abs_clipSignal_le {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    |clipSignal τ x| ≤ τ :=
  abs_le.mpr (clipSignal_mem_Icc hτ x)

/-- If `x ∈ Set.Icc (-τ) τ`, then `clipSignal τ x = x`. -/
@[simp, grind =]
theorem clipSignal_eq_self {τ x : ℝ} (hx : x ∈ Set.Icc (-τ) τ) :
    clipSignal τ x = x := by
  rw [clipSignal_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- `clipSignal τ` is monotone on `ℝ`. -/
theorem clipSignal_mono (τ : ℝ) :
    Monotone (clipSignal τ) :=
  fun _ _ hxy ↦ max_le_max_left (-τ) (min_le_min_left τ hxy)

end StandardizationAndClipping

section ExperimentsAndBenchmark

variable {ι τ : Type*}

/-! ### Default hyperparameters, label-balance deviation, and concrete multi-topic benchmark -/

/-- The default LMSR liquidity parameter $\beta = 2$ used in the experimental evaluation. -/
@[expose] def defaultLiquidity : ℝ := 2

/-- The default length-bias exponent $\gamma = 8 / 5 = 1.6$ used in the experimental evaluation. -/
@[expose] noncomputable def defaultLengthBias : ℝ := 8 / 5

/-- Definitional evaluation of `defaultLiquidity`. -/
lemma defaultLiquidity_def : defaultLiquidity = 2 := rfl

/-- Definitional evaluation of `defaultLengthBias`. -/
lemma defaultLengthBias_def : defaultLengthBias = 8 / 5 := rfl

/-- The default liquidity parameter `defaultLiquidity` is strictly positive. -/
theorem defaultLiquidity_pos : 0 < defaultLiquidity := by
  rw [defaultLiquidity_def]
  norm_num

/-- The default length-bias exponent `defaultLengthBias` is strictly positive. -/
theorem defaultLengthBias_pos : 0 < defaultLengthBias := by
  rw [defaultLengthBias_def]
  norm_num

/-- The default liquidity $\beta = 2$ belongs to the stable ablation range $[0.5, 5.0]$. -/
theorem defaultLiquidity_mem_Icc :
    defaultLiquidity ∈ Set.Icc (1 / 2 : ℝ) 5 := by
  rw [defaultLiquidity_def, Set.mem_Icc]
  norm_num

/-- The default length-bias exponent $\gamma = 1.6$ belongs to the stable ablation range
$[1.4, 1.8]$. -/
theorem defaultLengthBias_mem_Icc :
    defaultLengthBias ∈ Set.Icc (7 / 5 : ℝ) (9 / 5 : ℝ) := by
  rw [defaultLengthBias_def, Set.mem_Icc]
  norm_num

/-- The total-variation label-balance deviation
$\sum_{t \in \mathcal{T}} \big| |\mathcal{S}_t| / |\mathcal{S}| - |\mathcal{T}|^{-1} \big|$
measuring deviation of the selected subset `S : Finset ι` from a uniform topic distribution across
`topics : Finset τ`. -/
@[expose] noncomputable def labelBalanceDeviation [DecidableEq τ] (S : Finset ι)
    (topics : Finset τ) (topic : ι → τ) : ℝ :=
  ∑ t ∈ topics, |((topicGroup S topic t).card : ℝ) / (S.card : ℝ) - (topics.card : ℝ)⁻¹|

/-- Definitional expansion of `labelBalanceDeviation`. -/
lemma labelBalanceDeviation_def [DecidableEq τ] (S : Finset ι) (topics : Finset τ)
    (topic : ι → τ) :
    labelBalanceDeviation S topics topic =
      ∑ t ∈ topics, |((topicGroup S topic t).card : ℝ) / (S.card : ℝ) - (topics.card : ℝ)⁻¹| :=
  rfl

/-- `labelBalanceDeviation` is nonnegative for all subsets and topic partitions. -/
theorem labelBalanceDeviation_nonneg [DecidableEq τ] (S : Finset ι) (topics : Finset τ)
    (topic : ι → τ) :
    0 ≤ labelBalanceDeviation S topics topic :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `labelBalanceDeviation` vanishes (`0.000` perfect balance) if and only if every topic
`t ∈ topics` occupies an equal fraction `(topics.card : ℝ)⁻¹` of the selected subset `S`. -/
theorem labelBalanceDeviation_eq_zero_iff [DecidableEq τ] (S : Finset ι) (topics : Finset τ)
    (topic : ι → τ) :
    labelBalanceDeviation S topics topic = 0 ↔
      ∀ t ∈ topics, ((topicGroup S topic t).card : ℝ) / (S.card : ℝ) = (topics.card : ℝ)⁻¹ := by
  rw [labelBalanceDeviation_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine forall₂_congr fun t _ ↦ ?_
  rw [abs_eq_zero, sub_eq_zero]

/-! #### Concrete 4-example, 2-topic, 3-signal end-to-end benchmark -/

/-- Topic assignment on the 4-example benchmark dataset `Fin 4`: examples `0, 1` belong to topic
`false` and examples `2, 3` belong to topic `true`. -/
@[expose] def benchmarkTopic (i : Fin 4) : Bool :=
  decide (2 ≤ i.val)

/-- Raw utility signal matrix `Fin 3 → Fin 4 → ℝ` representing uncertainty, rarity, and diversity
signals across the 4 benchmark examples. -/
@[expose] def benchmarkRawSignal (m : Fin 3) (i : Fin 4) : ℝ :=
  match m.val with
  | 0 => if i.val % 2 = 0 then (if i.val < 2 then 1 else 2) else (if i.val < 2 then -1 else 0)
  | 1 => if i.val % 2 = 0 then 1 else -1
  | _ => if i.val % 2 = 0 then (if i.val < 2 then 1 else 3) else (if i.val < 2 then -1 else 1)

/-- Topic-standardized and clipped signal matrix on the 4-example benchmark with clipping threshold
$\tau = 2$. -/
@[expose] noncomputable def benchmarkProcessedSignal (m : Fin 3) (i : Fin 4) : ℝ :=
  clipSignal 2 (zScoreStandardize Finset.univ benchmarkTopic (benchmarkRawSignal m) i)

/-- Aggregated LMSR share vector on the 4-example benchmark under uniform signal weights across the
3 utility signals. -/
@[expose] noncomputable def benchmarkShare (i : Fin 4) : ℝ :=
  aggregateShare Finset.univ (uniformSignalWeight (Finset.univ : Finset (Fin 3)))
    benchmarkProcessedSignal i

/-- Topic-separable LMSR equilibrium price vector on the 4-example benchmark under proportional
topic budgets and default liquidity `defaultLiquidity`. -/
@[expose] noncomputable def benchmarkPrice (i : Fin 4) : ℝ :=
  topicLmsrPrice Finset.univ benchmarkTopic
    (proportionalTopicBudget Finset.univ benchmarkTopic)
    (fun _ ↦ defaultLiquidity) benchmarkShare i

/-- Token lengths $\ell = (10, 30, 20, 20)$ of the 4 benchmark examples. -/
@[expose] def benchmarkTokenLength (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => 10
  | 1 => 30
  | _ => 20

/-- Length-penalized price-per-token selection score on the 4-example benchmark at default
length-bias `defaultLengthBias`. -/
@[expose] noncomputable def benchmarkScore (i : Fin 4) : ℝ :=
  tokenSelectionScore defaultLengthBias benchmarkPrice benchmarkTokenLength i

/-- Candidate ordering `[0, 2, 3, 1]` sorted in strictly descending order of `benchmarkScore`. -/
@[expose] def benchmarkOrder : List (Fin 4) :=
  [0, 2, 3, 1]

/-- Greedily selected subset on the 4-example benchmark under token budget $B = 30$. -/
@[expose] noncomputable def benchmarkSelectedFinset : Finset (Fin 4) :=
  greedyTokenSelectFinset benchmarkOrder benchmarkTokenLength 30

/-- Exact topic fiber for topic `false` on the 4-example benchmark: `{0, 1}`. -/
theorem topicGroup_benchmarkTopic_false :
    topicGroup (Finset.univ : Finset (Fin 4)) benchmarkTopic false = {0, 1} := by
  decide

/-- Exact topic fiber for topic `true` on the 4-example benchmark: `{2, 3}`. -/
theorem topicGroup_benchmarkTopic_true :
    topicGroup (Finset.univ : Finset (Fin 4)) benchmarkTopic true = {2, 3} := by
  decide

/-- Every topic group on the 4-example benchmark is nonempty. -/
theorem nonempty_topicGroup_benchmarkTopic (t : Bool) :
    (topicGroup (Finset.univ : Finset (Fin 4)) benchmarkTopic t).Nonempty := by
  cases t
  · rw [topicGroup_benchmarkTopic_false]
    exact ⟨0, by decide⟩
  · rw [topicGroup_benchmarkTopic_true]
    exact ⟨2, by decide⟩

/-- The topic-separable LMSR price vector `benchmarkPrice` forms a valid probability distribution in
the simplex on `Finset.univ : Finset (Fin 4)`. -/
theorem isSimplexWeightOn_benchmarkPrice :
    (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn benchmarkPrice := by
  refine isSimplexWeightOn_topicLmsrPrice (topics := (Finset.univ : Finset Bool))
    (fun i _ ↦ Finset.mem_univ _) (fun t _ ↦ nonempty_topicGroup_benchmarkTopic t) ?_ _ _
  exact isSimplexWeightOn_proportionalTopicBudget Finset.univ_nonempty
    (fun i _ ↦ Finset.mem_univ _)

/-- Exact evaluation of `zScoreStandardize` on the 4-example benchmark: for each signal
`m : Fin 3`, examples `0` and `2` have standardized score `1` and examples `1` and `3` have
standardized score `-1`. -/
theorem zScoreStandardize_benchmarkRawSignal (m : Fin 3) (i : Fin 4) :
    zScoreStandardize Finset.univ benchmarkTopic (benchmarkRawSignal m) i =
      if i.val % 2 = 0 then 1 else -1 := by
  have hsum01 (f : Fin 4 → ℝ) :
      ∑ j ∈ ({0, 1} : Finset (Fin 4)), f j = f 0 + f 1 :=
    Finset.sum_pair (by decide)
  have hsum23 (f : Fin 4 → ℝ) :
      ∑ j ∈ ({2, 3} : Finset (Fin 4)), f j = f 2 + f 3 :=
    Finset.sum_pair (by decide)
  have hcard01 : (({0, 1} : Finset (Fin 4)).card : ℝ) = 2 := by norm_num
  have hcard23 : (({2, 3} : Finset (Fin 4)).card : ℝ) = 2 := by norm_num
  have hbt0 : benchmarkTopic 0 = false := rfl
  have hbt1 : benchmarkTopic 1 = false := rfl
  have hbt2 : benchmarkTopic 2 = true := rfl
  have hbt3 : benchmarkTopic 3 = true := rfl
  fin_cases m <;> fin_cases i <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    rw [zScoreStandardize_apply, topicStdDev_def, topicVariance_def, topicMean_def]
    simp only [hbt0, hbt1, hbt2, hbt3, topicGroup_benchmarkTopic_false,
      topicGroup_benchmarkTopic_true, hcard01, hcard23, hsum01, hsum23, benchmarkRawSignal]
    norm_num

/-- Exact evaluation of the aggregated share vector `benchmarkShare`: examples `0` and `2` have
share `1` and examples `1` and `3` have share `-1`. -/
theorem benchmarkShare_eq (i : Fin 4) :
    benchmarkShare i = if i.val % 2 = 0 then 1 else -1 := by
  have hclip (m : Fin 3) :
      benchmarkProcessedSignal m i = if i.val % 2 = 0 then 1 else -1 := by
    rw [benchmarkProcessedSignal, zScoreStandardize_benchmarkRawSignal]
    fin_cases i <;>
    · dsimp
      rw [clipSignal_eq_self (by norm_num)]
  rw [benchmarkShare, aggregateShare_uniformSignalWeight]
  simp only [hclip, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  fin_cases i <;> norm_num

/-- Each topic receives proportional topic budget `1 / 2` on the 4-example benchmark. -/
theorem proportionalTopicBudget_benchmarkTopic (t : Bool) :
    proportionalTopicBudget (Finset.univ : Finset (Fin 4)) benchmarkTopic t = 1 / 2 := by
  rw [proportionalTopicBudget_def]
  cases t
  · rw [topicGroup_benchmarkTopic_false]
    norm_num
  · rw [topicGroup_benchmarkTopic_true]
    norm_num

/-- Symmetry of topic-separable LMSR prices across the two balanced topics on the 4-example
benchmark: `benchmarkPrice 0 = benchmarkPrice 2` and `benchmarkPrice 1 = benchmarkPrice 3`. -/
theorem benchmarkPrice_symm :
    benchmarkPrice 0 = benchmarkPrice 2 ∧ benchmarkPrice 1 = benchmarkPrice 3 := by
  have hpair {a b : Fin 4} (hab : a ≠ b) (f : Fin 4 → ℝ) :
      ∑ j ∈ ({a, b} : Finset (Fin 4)), f j = f a + f b :=
    Finset.sum_pair hab
  constructor
  · rw [benchmarkPrice, benchmarkPrice, topicLmsrPrice_apply, topicLmsrPrice_apply,
      proportionalTopicBudget_benchmarkTopic, proportionalTopicBudget_benchmarkTopic]
    change (1 / 2 : ℝ) * lmsrPrice (topicGroup Finset.univ benchmarkTopic false)
        defaultLiquidity benchmarkShare 0 =
      (1 / 2 : ℝ) * lmsrPrice (topicGroup Finset.univ benchmarkTopic true)
        defaultLiquidity benchmarkShare 2
    rw [topicGroup_benchmarkTopic_false, topicGroup_benchmarkTopic_true,
      lmsrPrice_eq_exp_div_sum_exp, lmsrPrice_eq_exp_div_sum_exp,
      hpair (by decide), hpair (by decide)]
    simp only [benchmarkShare_eq]
    rfl
  · rw [benchmarkPrice, benchmarkPrice, topicLmsrPrice_apply, topicLmsrPrice_apply,
      proportionalTopicBudget_benchmarkTopic, proportionalTopicBudget_benchmarkTopic]
    change (1 / 2 : ℝ) * lmsrPrice (topicGroup Finset.univ benchmarkTopic false)
        defaultLiquidity benchmarkShare 1 =
      (1 / 2 : ℝ) * lmsrPrice (topicGroup Finset.univ benchmarkTopic true)
        defaultLiquidity benchmarkShare 3
    rw [topicGroup_benchmarkTopic_false, topicGroup_benchmarkTopic_true,
      lmsrPrice_eq_exp_div_sum_exp, lmsrPrice_eq_exp_div_sum_exp,
      hpair (by decide), hpair (by decide)]
    simp only [benchmarkShare_eq]
    rfl

/-- Within topic `true`, example `2` (share `1`) has strictly larger LMSR price than example `3`
(share `-1`), and all benchmark prices are strictly positive. -/
theorem benchmarkPrice_pos_and_lt :
    0 < benchmarkPrice 1 ∧ benchmarkPrice 3 < benchmarkPrice 2 := by
  have hne_false :
      (topicGroup (Finset.univ : Finset (Fin 4)) benchmarkTopic false).Nonempty :=
    nonempty_topicGroup_benchmarkTopic false
  have hne_true :
      (topicGroup (Finset.univ : Finset (Fin 4)) benchmarkTopic true).Nonempty :=
    nonempty_topicGroup_benchmarkTopic true
  have hp1 : 0 < benchmarkPrice 1 := by
    rw [benchmarkPrice, topicLmsrPrice_apply, proportionalTopicBudget_benchmarkTopic]
    exact mul_pos (by norm_num) (lmsrPrice_pos hne_false defaultLiquidity benchmarkShare 1)
  have hlt : benchmarkPrice 3 < benchmarkPrice 2 := by
    rw [benchmarkPrice, benchmarkPrice, topicLmsrPrice_apply, topicLmsrPrice_apply,
      proportionalTopicBudget_benchmarkTopic, proportionalTopicBudget_benchmarkTopic]
    change (1 / 2 : ℝ) * lmsrPrice (topicGroup Finset.univ benchmarkTopic true)
        defaultLiquidity benchmarkShare 3 <
      (1 / 2 : ℝ) * lmsrPrice (topicGroup Finset.univ benchmarkTopic true)
        defaultLiquidity benchmarkShare 2
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    rw [lmsrPrice_lt_lmsrPrice_iff hne_true defaultLiquidity_pos, benchmarkShare_eq,
      benchmarkShare_eq]
    norm_num
  exact ⟨hp1, hlt⟩

/-- Strict ordering and positivity of the length-penalized selection scores on the 4-example
benchmark: `0 < benchmarkScore 1 < benchmarkScore 3 < benchmarkScore 2 < benchmarkScore 0`. -/
theorem benchmarkScore_strict_order :
    0 < benchmarkScore 1 ∧
      benchmarkScore 1 < benchmarkScore 3 ∧
      benchmarkScore 3 < benchmarkScore 2 ∧
      benchmarkScore 2 < benchmarkScore 0 := by
  obtain ⟨hp02, hp13⟩ := benchmarkPrice_symm
  obtain ⟨hp1_pos, hp32_lt⟩ := benchmarkPrice_pos_and_lt
  have hp3_pos : 0 < benchmarkPrice 3 := hp13 ▸ hp1_pos
  have hp2_pos : 0 < benchmarkPrice 2 := hp3_pos.trans hp32_lt
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ defaultLengthBias :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h20_pos : (0 : ℝ) < (20 : ℝ) ^ defaultLengthBias :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h30_pos : (0 : ℝ) < (30 : ℝ) ^ defaultLengthBias :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h10_20 : (10 : ℝ) ^ defaultLengthBias < (20 : ℝ) ^ defaultLengthBias :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) defaultLengthBias_pos
  have h20_30 : (20 : ℝ) ^ defaultLengthBias < (30 : ℝ) ^ defaultLengthBias :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) defaultLengthBias_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tokenSelectionScore_pos defaultLengthBias hp1_pos (by rw [benchmarkTokenLength]; norm_num)
  · rw [benchmarkScore, benchmarkScore, tokenSelectionScore_apply, tokenSelectionScore_apply,
      hp13]
    exact div_lt_div_of_pos_left hp3_pos h20_pos h20_30
  · rw [benchmarkScore, benchmarkScore, tokenSelectionScore_apply, tokenSelectionScore_apply]
    exact div_lt_div_of_pos_right hp32_lt h20_pos
  · rw [benchmarkScore, benchmarkScore, tokenSelectionScore_apply, tokenSelectionScore_apply,
      hp02]
    exact div_lt_div_of_pos_left hp2_pos h10_pos h10_20

/-- The top-ranked example `0` (with highest selection score `benchmarkScore 0` and token length
`10 ≤ 30`) is selected by `benchmarkSelectedFinset`. -/
theorem zero_mem_benchmarkSelectedFinset :
    (0 : Fin 4) ∈ benchmarkSelectedFinset := by
  rw [benchmarkSelectedFinset, greedyTokenSelectFinset_def, List.mem_toFinset, benchmarkOrder]
  exact head_mem_greedyTokenSelect 0 [2, 3, 1] benchmarkTokenLength
    (by rw [benchmarkTokenLength]; norm_num)

/-- The greedily selected benchmark subset `benchmarkSelectedFinset` is nonempty and respects the
token budget $B = 30$. -/
theorem sum_benchmarkSelectedFinset_le_budget :
    benchmarkSelectedFinset.Nonempty ∧
      ∑ i ∈ benchmarkSelectedFinset, benchmarkTokenLength i ≤ 30 := by
  refine ⟨⟨0, zero_mem_benchmarkSelectedFinset⟩, ?_⟩
  have hnodup : benchmarkOrder.Nodup := by decide
  exact sum_greedyTokenSelectFinset_le_budget hnodup benchmarkTokenLength (by norm_num)

/-- The top-2 balanced benchmark subset `{0, 2}` (selecting the highest-scoring example from each
topic within the 30-token budget) achieves perfect label balance (`labelBalanceDeviation = 0`). -/
theorem labelBalanceDeviation_topTwoBenchmark :
    labelBalanceDeviation ({0, 2} : Finset (Fin 4)) (Finset.univ : Finset Bool)
      benchmarkTopic = 0 := by
  rw [labelBalanceDeviation_eq_zero_iff]
  intro t _
  cases t
  · have hfg : topicGroup ({0, 2} : Finset (Fin 4)) benchmarkTopic false = {0} := by decide
    rw [hfg]
    norm_num
  · have htg : topicGroup ({0, 2} : Finset (Fin 4)) benchmarkTopic true = {2} := by decide
    rw [htg]
    norm_num

/-- Non-vacuity and exact computation witness for empirical quartiles, median, IQR, and
`robustStandardize` on a 4-example single-topic `Fin 4` pool with unsorted raw signal values
`(5, 1, 9, 3)`, yielding sorted order statistics `[1, 3, 5, 9]`, `topicMedian = 4`,
`topicIQR = 6 > 0`, and standardized values `(1 / 6, -1 / 2, 5 / 6, -1 / 6)`. -/
theorem robustStandardize_fin4_witness :
    let topic : Fin 4 → Bool := fun _ ↦ true
    let sig : Fin 4 → ℝ := fun i ↦
      match i.val with
      | 0 => 5
      | 1 => 1
      | 2 => 9
      | _ => 3
    0 < topicIQR Finset.univ topic sig true ∧
      topicMedian Finset.univ topic sig true = 4 ∧
      topicIQR Finset.univ topic sig true = 6 ∧
      robustStandardize Finset.univ topic sig 0 = 1 / 6 ∧
      robustStandardize Finset.univ topic sig 1 = -1 / 2 ∧
      robustStandardize Finset.univ topic sig 2 = 5 / 6 ∧
      robustStandardize Finset.univ topic sig 3 = -1 / 6 := by
  classical
  dsimp only
  let topic : Fin 4 → Bool := fun _ ↦ true
  let sig : Fin 4 → ℝ := fun i ↦
    match i.val with
    | 0 => 5
    | 1 => 1
    | 2 => 9
    | _ => 3
  have htg : topicGroup (Finset.univ : Finset (Fin 4)) topic true = Finset.univ := by decide
  have huniv : (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := by decide
  have hperm : ([0, 1, 2, 3] : List (Fin 4)).Perm [1, 3, 0, 2] := by decide
  have hsig_perm : (([0, 1, 2, 3] : List (Fin 4)).map sig).Perm [1, 3, 5, 9] := by
    simpa [sig] using hperm.map sig
  have hpair : ([1, 3, 5, 9] : List ℝ).Pairwise (· ≤ ·) := by
    simp [List.pairwise_cons]
    norm_num
  have hsort :
      ((topicGroup (Finset.univ : Finset (Fin 4)) topic true).val.map sig).sort (· ≤ ·) =
        [1, 3, 5, 9] := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair ?_
    have hcoe :
        (((topicGroup (Finset.univ : Finset (Fin 4)) topic true).val.map sig).sort (· ≤ ·) :
            Multiset ℝ) =
          ↑(([0, 1, 2, 3] : List (Fin 4)).map sig) := by
      rw [Multiset.sort_eq, htg, huniv, Multiset.map_coe]
    exact (Multiset.coe_eq_coe.mp hcoe).trans hsig_perm
  have hQ1 : topicLowerQuartile Finset.univ topic sig true = 3 := by
    rw [topicLowerQuartile_def, hsort]
    norm_num
  have hQ3 : topicUpperQuartile Finset.univ topic sig true = 9 := by
    rw [topicUpperQuartile_def, hsort]
    norm_num
  have hmed : topicMedian Finset.univ topic sig true = 4 := by
    rw [topicMedian_def, hsort]
    norm_num
  have hiqr : topicIQR Finset.univ topic sig true = 6 := by
    rw [topicIQR_def, hQ3, hQ1]
    norm_num
  refine ⟨by rw [hiqr]; norm_num, hmed, hiqr, ?_, ?_, ?_, ?_⟩ <;>
  · rw [robustStandardize_apply]
    simp only [topic, hmed, hiqr, sig]
    norm_num

end ExperimentsAndBenchmark

end Papers.arxiv_2510_02456
