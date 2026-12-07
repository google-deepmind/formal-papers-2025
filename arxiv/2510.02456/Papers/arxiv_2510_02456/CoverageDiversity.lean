module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Jha, Valentin Leplat, and Anh Huy
   Phan, "Market-Driven Subset Selection for Budgeted Training", arXiv:2510.02456 (v2),
   https://arxiv.org/abs/2510.02456v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.Combinatorial.FarthestPointClustering
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2510_02456.MarketFramework
public import Papers.arxiv_2510_02456.UtilityRecovery
public import Papers.arxiv_2510_02456.UtilitySignals

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coverage and Diversity Guarantees for LMSR Subset Selection

Formalization of Section 4.3 of Ashish Jha, Valentin Leplat, and
Anh Huy Phan, *"Market-Driven Subset Selection for Budgeted Training"* (`arXiv:2510.02456v2`):

1. **Carriers**: `Finset.centroid ℝ`, `embeddingVariance`, `meanSqDistFrom`, and
   `coveringRadius` (via `Optimization.coveringRadius`).
2. **Variance and dispersion**: Huygens–Steiner decomposition, top-$K$ global-centroid dispersion
   (including multi-signal perturbations), and within-subset variance under bounded centroid shift.
3. **Counterexamples**: 5-point and all-$K$ centroid-distance failures, unit-ball probabilistic
   refutation, 5-point and injective all-$(k, K)$ $k$-NN failures, and a `[0, 1]^3` grid barrier.
4. **Repaired probabilistic covering bounds**: `lmsrPriceMeasure` and $O(\sqrt{d \log(N / \delta) /
   K})$ / $d$-dimensional ball-mass covering guarantees, plus `nonvacuity_coverage_diversity`.

## Main declarations

- `Papers.arxiv_2510_02456.embeddingVariance`, `Papers.arxiv_2510_02456.meanSqDistFrom`,
  `Papers.arxiv_2510_02456.coveringRadius`
- `Papers.arxiv_2510_02456.sum_sub_centroid_eq_zero`,
  `Papers.arxiv_2510_02456.meanSqDistFrom_eq_embeddingVariance_add_norm_sub_sq`
- `Papers.arxiv_2510_02456.embeddingVariance_le_meanSqDistFrom_of_isTopKSubset`,
  `Papers.arxiv_2510_02456.embeddingVariance_le_meanSqDistFrom_of_isTopKSubset_lmsrPrice`
- `Papers.arxiv_2510_02456.meanSqDistFrom_ge_of_isTopKSubset_lmsrPrice_multiSignal`,
  `Papers.arxiv_2510_02456.embeddingVariance_ge_of_isTopKSubset_of_centroid_shift_le`
- `Papers.arxiv_2510_02456.exists_topK_diversity_embeddingVariance_zero`,
  `Papers.arxiv_2510_02456.exists_topK_centroid_coveringRadius_const_for_all_K`
- `Papers.arxiv_2510_02456.not_prob_centroid_coveringRadius_O_sqrt_log_div_K`,
  `Papers.arxiv_2510_02456.exists_topK_knn_diversity_embeddingVariance_zero`
- `Papers.arxiv_2510_02456.exists_topK_knn_injective_coveringRadius_and_low_variance`,
  `Papers.arxiv_2510_02456.not_coveringRadius_O_sqrt_log_div_K_dim_three`
- `Papers.arxiv_2510_02456.lmsrPriceMeasure`,
  `Papers.arxiv_2510_02456.isProbabilityMeasure_lmsrPriceMeasure`
- `Papers.arxiv_2510_02456.measure_coveringRadius_le_lmsrSample`,
  `Papers.arxiv_2510_02456.measure_coveringRadius_le_sqrt_log_div`
- `Papers.arxiv_2510_02456.measure_coveringRadius_le_rpow_dim`,
  `Papers.arxiv_2510_02456.nonvacuity_coverage_diversity`

## Source correspondence

- Proposition: dispersion bounds, counterexamples, and repaired
  probabilistic LMSR covering-radius guarantees for Section 4.3.

## Formalization notes

- In `arXiv:2510.02456v2`, Proposition 4.3 (`\label{prop:coverage}`, `elsarticle-template-num.tex`,
  lines 355–363) asserts that deterministic top-$K$ centroid-distance or $k$-NN anti-density
  selection preserves within-subset variance and achieves $r_{\mathrm{cover}}(\mathcal{S}) =
  O(\sqrt{d \log(N / \delta) / K})$ with probability $1 - \delta$.
- Because centroid-distance selection maximizes dispersion around the global centroid $\mu_D$,
  which decomposes as $\mathrm{Var}_S[\phi] + \|\mu_S - \mu_D\|^2$, both rules can collapse
  $\mathrm{Var}_S[\phi]$ with constant covering radius even inside the unit ball, and a `[0, 1]^3`
  grid rules out $O(\sqrt{3 \log(N / \delta) / K})$ deterministic $K$-covers for large $K$.
- Repaired statements prove global-centroid dispersion, variance preservation under bounded centroid
  shift, and high-probability covering-radius bounds under i.i.d. LMSR sampling.
-/

public section

open Finset Filter MeasureTheory Real Set

namespace Papers.arxiv_2510_02456

/-! ### Part 1: Canonical Carriers & Basic API -/

section Carriers

variable {ι E : Type*}

private lemma centroid_eq_inv_card_smul_sum [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset ι} (hA : A.Nonempty) (φ : ι → E) :
    A.centroid ℝ φ = (A.card : ℝ)⁻¹ • ∑ i ∈ A, φ i := by
  rw [Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination A φ (A.centroidWeights ℝ)
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ A hA), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.centroidWeights_apply]

/-- The empirical embedding variance
$\mathrm{Var}_A[\phi] = |A|^{-1} \sum_{i \in A} \|\phi(x_i) - \mu_A\|^2$ of a finite subset
`A : Finset ι` under embedding `φ : ι → E`, where $\mu_A$ is `A.centroid ℝ φ`. -/
@[expose] noncomputable def embeddingVariance [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset ι) (φ : ι → E) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ i ∈ A, ‖φ i - A.centroid ℝ φ‖ ^ 2

/-- Definitional expansion of `embeddingVariance`. -/
lemma embeddingVariance_def [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset ι) (φ : ι → E) :
    embeddingVariance A φ = (A.card : ℝ)⁻¹ * ∑ i ∈ A, ‖φ i - A.centroid ℝ φ‖ ^ 2 := rfl

/-- The empirical variance of the empty set `∅` is `0`. -/
@[simp, grind =]
lemma embeddingVariance_empty [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ι → E) :
    embeddingVariance (∅ : Finset ι) φ = 0 := by simp [embeddingVariance_def]

/-- The empirical variance of a singleton `{i}` is `0`. -/
@[simp, grind =]
lemma embeddingVariance_singleton [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ι) (φ : ι → E) :
    embeddingVariance ({i} : Finset ι) φ = 0 := by
  rw [embeddingVariance_def, Finset.centroid_singleton]; simp

/-- `embeddingVariance` is always nonnegative. -/
theorem embeddingVariance_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset ι)
    (φ : ι → E) : 0 ≤ embeddingVariance A φ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The mean squared distance $|A|^{-1} \sum_{i \in A} \|\phi(x_i) - \mu\|^2$ of subset `A`
from a reference point `μ : E`. -/
@[expose] noncomputable def meanSqDistFrom [NormedAddCommGroup E]
    (A : Finset ι) (φ : ι → E) (μ : E) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ i ∈ A, ‖φ i - μ‖ ^ 2

/-- Definitional expansion of `meanSqDistFrom`. -/
lemma meanSqDistFrom_def [NormedAddCommGroup E] (A : Finset ι) (φ : ι → E)
    (μ : E) : meanSqDistFrom A φ μ = (A.card : ℝ)⁻¹ * ∑ i ∈ A, ‖φ i - μ‖ ^ 2 := rfl

/-- `meanSqDistFrom` on the empty set `∅` is `0`. -/
@[simp, grind =]
lemma meanSqDistFrom_empty [NormedAddCommGroup E] (φ : ι → E) (μ : E) :
    meanSqDistFrom (∅ : Finset ι) φ μ = 0 := by simp [meanSqDistFrom_def]

/-- Evaluating `meanSqDistFrom` at `A.centroid ℝ φ` recovers `embeddingVariance A φ`. -/
lemma meanSqDistFrom_centroid [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset ι) (φ : ι → E) :
    meanSqDistFrom A φ (A.centroid ℝ φ) = embeddingVariance A φ := rfl

/-- `meanSqDistFrom` is always nonnegative. -/
theorem meanSqDistFrom_nonneg [NormedAddCommGroup E] (A : Finset ι)
    (φ : ι → E) (μ : E) : 0 ≤ meanSqDistFrom A φ μ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The covering radius
$r_{\mathrm{cover}}(S) = \max_{j \in D} \min_{i \in S} \|\phi(j) - \phi(i)\|$
for subset `S : Finset ι` relative to dataset `D : Finset ι` under embedding `φ : ι → E`,
instantiating canonical `Optimization.coveringRadius`. -/
noncomputable abbrev coveringRadius [NormedAddCommGroup E] (D S : Finset ι) (φ : ι → E) : ℝ :=
  Optimization.coveringRadius (fun j i ↦ ‖φ j - φ i‖) D S

/-- `coveringRadius` is always nonnegative. -/
theorem coveringRadius_nonneg [NormedAddCommGroup E] (D S : Finset ι) (φ : ι → E) :
    0 ≤ coveringRadius D S φ := by
  by_cases hD : D.Nonempty
  · obtain ⟨j, _, hj⟩ := Optimization.exists_mem_coveringRadius_eq hD S
    rw [coveringRadius, hj]
    by_cases hS : S.Nonempty
    · obtain ⟨i, _, hi⟩ := Optimization.exists_mem_pointSetDist_eq hS
      rw [hi]; exact norm_nonneg _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Optimization.pointSetDist_empty]
  · rw [coveringRadius, Finset.not_nonempty_iff_eq_empty.mp hD, Optimization.coveringRadius_empty]

/-- Characterization of `coveringRadius D S φ ≤ r` for nonempty `D` and `S` in terms of
$\varepsilon$-net coverage. -/
theorem coveringRadius_le_iff [NormedAddCommGroup E] {D S : Finset ι} (hD : D.Nonempty)
    (hS : S.Nonempty) {r : ℝ} (φ : ι → E) :
    coveringRadius D S φ ≤ r ↔ ∀ j ∈ D, ∃ i ∈ S, ‖φ j - φ i‖ ≤ r :=
  Optimization.coveringRadius_le_iff_exists hD hS

end Carriers

/-! ### Part 2: Variance & Dispersion Analysis (Proposition 4.3) -/

section VarianceDispersion

variable {ι E : Type*}

/-- Centered embedding deviations sum to zero on any nonempty finite set `A`. -/
theorem sum_sub_centroid_eq_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset ι} (hA : A.Nonempty) (φ : ι → E) :
    ∑ i ∈ A, (φ i - A.centroid ℝ φ) = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    centroid_eq_inv_card_smul_sum hA, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- **Huygens–Steiner Parallel-Axis Identity**: on any nonempty finite set `A` in a real inner
product space `E`, the mean squared distance from `μ` decomposes as the empirical embedding
variance plus the squared centroid shift `‖A.centroid ℝ φ - μ‖ ^ 2`. -/
theorem meanSqDistFrom_eq_embeddingVariance_add_norm_sub_sq
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Finset ι} (hA : A.Nonempty)
    (φ : ι → E) (μ : E) :
    meanSqDistFrom A φ μ = embeddingVariance A φ + ‖A.centroid ℝ φ - μ‖ ^ 2 := by
  let c := A.centroid ℝ φ
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hsum_pt :
      ∑ i ∈ A, ‖φ i - μ‖ ^ 2 =
        ∑ i ∈ A, (‖φ i - c‖ ^ 2 + 2 * inner ℝ (φ i - c) (c - μ) + ‖c - μ‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show φ i - μ = (φ i - c) + (c - μ) by abel, norm_add_sq_real]
  have hcross : ∑ i ∈ A, 2 * inner ℝ (φ i - c) (c - μ) = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_sub_centroid_eq_zero hA φ, inner_zero_left,
      mul_zero]
  rw [meanSqDistFrom_def, hsum_pt, Finset.sum_add_distrib, Finset.sum_add_distrib, hcross,
    add_zero, Finset.sum_const, nsmul_eq_mul, mul_add, ← embeddingVariance_def, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

private lemma mean_le_mul_mean_add_of_sdiff {D S : Finset ι} (hSD : S ⊆ D) (hS : S.Nonempty)
    (g : ι → ℝ) {a b : ℝ}
    (hS_bound : ∀ i ∈ S, g i ≤ a * g i + b)
    (hsdiff_bound : ∀ i ∈ S, ∀ j ∈ D, j ∉ S → g j ≤ a * g i + b) :
    (D.card : ℝ)⁻¹ * ∑ j ∈ D, g j ≤ a * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g i) + b := by
  classical
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hS.mono hSD))
  let M : ℝ := (S.card : ℝ)⁻¹ * ∑ i ∈ S, g i
  have hSM : a * ∑ i ∈ S, g i + (S.card : ℝ) * b = (S.card : ℝ) * (a * M + b) := by
    dsimp only [M]; field_simp [hS_pos.ne']
  have hsum_S : ∑ i ∈ S, g i ≤ (S.card : ℝ) * (a * M + b) := by
    have h1 := Finset.sum_le_sum hS_bound
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hsdiff_pt : ∀ j ∈ D \ S, g j ≤ a * M + b := fun j hj ↦ by
    have h1 := Finset.sum_le_sum fun i hi ↦
      hsdiff_bound i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hSM] at h1
    exact le_of_mul_le_mul_left h1 hS_pos
  have hcard : (S.card : ℝ) + ((D \ S).card : ℝ) = (D.card : ℝ) := by
    exact_mod_cast (add_comm (D \ S).card S.card ▸ Finset.card_sdiff_add_card_eq_card hSD)
  have hsum_D : ∑ j ∈ D, g j ≤ (D.card : ℝ) * (a * M + b) := by
    have h2 := (Finset.sum_le_sum hsdiff_pt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [← Finset.sum_sdiff hSD, add_comm]
    linarith [add_le_add hsum_S h2, show (S.card : ℝ) * (a * M + b) +
      ((D \ S).card : ℝ) * (a * M + b) = (D.card : ℝ) * (a * M + b) by rw [← add_mul, hcard]]
  rw [inv_mul_eq_div, div_le_iff₀ hD_pos]; linarith

/-- Any nonempty top-$K$ subset `S` selected by distance from `D.centroid ℝ φ` preserves
at least the full dataset variance as mean squared distance from `D.centroid ℝ φ`. -/
theorem embeddingVariance_le_meanSqDistFrom_of_isTopKSubset
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D S : Finset ι} {K : ℕ} {φ : ι → E}
    (hS : S.Nonempty) (htop : IsTopKSubset D S K (fun i ↦ ‖φ i - D.centroid ℝ φ‖)) :
    embeddingVariance D φ ≤ meanSqDistFrom S φ (D.centroid ℝ φ) := by
  rw [embeddingVariance_def, meanSqDistFrom_def]
  have h := mean_le_mul_mean_add_of_sdiff htop.1 hS (fun i ↦ ‖φ i - D.centroid ℝ φ‖ ^ 2)
    (a := 1) (b := 0) (fun i _ ↦ by linarith) fun i hi j hj hjS ↦ by
      simpa only [one_mul, add_zero] using
        pow_le_pow_left₀ (norm_nonneg _) (htop.2.2 i hi j hj hjS) 2
  simpa only [one_mul, add_zero] using h

/-- Top-$K$ LMSR selection with a centroid-distance diversity signal (`0 < β`, `0 < wDiv`)
preserves at least the full dataset variance as mean squared distance from
`D.centroid ℝ φ`. -/
theorem embeddingVariance_le_meanSqDistFrom_of_isTopKSubset_lmsrPrice
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D S : Finset ι} {K : ℕ} {β wDiv : ℝ}
    {φ : ι → E} (hβ : 0 < β) (hw : 0 < wDiv) (hS : S.Nonempty)
    (htop : IsTopKSubset D S K (lmsrPrice D β (fun i ↦ wDiv * ‖φ i - D.centroid ℝ φ‖))) :
    embeddingVariance D φ ≤ meanSqDistFrom S φ (D.centroid ℝ φ) := by
  rw [isTopKSubset_lmsrPrice_iff hβ] at htop
  exact embeddingVariance_le_meanSqDistFrom_of_isTopKSubset hS
    ⟨htop.1, htop.2.1, fun i hi j hj hjS ↦ le_of_mul_le_mul_left (htop.2.2 i hi j hj hjS) hw⟩

/-- **Multi-Signal Global-Centroid Dispersion Bound**: if `0 < β`, `0 < wDiv`, `S.Nonempty`,
the residual signals satisfy `∀ i ∈ D, |r i| ≤ B`, and `S` is a top-$K$ LMSR subset for
`wDiv * ‖φ i - D.centroid ℝ φ‖ + r i`, then
`(1 / 2) * embeddingVariance D φ - 4 * (B / wDiv) ^ 2 ≤
meanSqDistFrom S φ (D.centroid ℝ φ)`. -/
theorem meanSqDistFrom_ge_of_isTopKSubset_lmsrPrice_multiSignal
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D S : Finset ι} {K : ℕ} {β wDiv B : ℝ}
    {φ : ι → E} {r : ι → ℝ} (hβ : 0 < β) (hw : 0 < wDiv) (hS : S.Nonempty)
    (hr : ∀ i ∈ D, |r i| ≤ B)
    (htop : IsTopKSubset D S K
      (lmsrPrice D β (fun i ↦ wDiv * ‖φ i - D.centroid ℝ φ‖ + r i))) :
    (1 / 2 : ℝ) * embeddingVariance D φ - 4 * (B / wDiv) ^ 2 ≤
      meanSqDistFrom S φ (D.centroid ℝ φ) := by
  rw [isTopKSubset_lmsrPrice_iff hβ] at htop
  obtain ⟨i₀, hi₀⟩ := hS
  have hsdiff :
      ∀ i ∈ S, ∀ j ∈ D, j ∉ S →
        ‖φ j - D.centroid ℝ φ‖ ^ 2 ≤
          2 * ‖φ i - D.centroid ℝ φ‖ ^ 2 + 8 * (B / wDiv) ^ 2 := fun i hi j hj hjS ↦ by
    have hscore := htop.2.2 i hi j hj hjS
    have hri := (abs_le.mp (hr i (htop.1 hi))).2
    have hrj := (abs_le.mp (hr j hj)).1
    have hd_le : ‖φ j - D.centroid ℝ φ‖ ≤
        ‖φ i - D.centroid ℝ φ‖ + 2 * (B / wDiv) := le_of_mul_le_mul_left (by
      rw [mul_add, show wDiv * (2 * (B / wDiv)) = 2 * B by field_simp [hw.ne']]
      linarith) hw
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    nlinarith [sq_nonneg (‖φ i - D.centroid ℝ φ‖ - 2 * (B / wDiv))]
  have hmean := mean_le_mul_mean_add_of_sdiff htop.1 ⟨i₀, hi₀⟩
    (fun i ↦ ‖φ i - D.centroid ℝ φ‖ ^ 2)
    (fun i _ ↦ by nlinarith [sq_nonneg ‖φ i - D.centroid ℝ φ‖]) hsdiff
  rw [← embeddingVariance_def, ← meanSqDistFrom_def] at hmean
  linarith

/-- **Repaired Within-Subset Variance Preservation under Bounded Centroid Shift**: if `0 < β`,
`0 < wDiv`, `S.Nonempty`, `S` is a top-$K$ LMSR subset for `wDiv * ‖φ i - D.centroid ℝ φ‖`,
and the centroid shift satisfies `‖S.centroid ℝ φ - D.centroid ℝ φ‖ ^ 2 ≤
(1 - c) * embeddingVariance D φ`, then `c * embeddingVariance D φ ≤ embeddingVariance S φ`. -/
theorem embeddingVariance_ge_of_isTopKSubset_of_centroid_shift_le
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D S : Finset ι} {K : ℕ} {β wDiv c : ℝ}
    {φ : ι → E} (hβ : 0 < β) (hw : 0 < wDiv) (hS : S.Nonempty)
    (htop : IsTopKSubset D S K (lmsrPrice D β (fun i ↦ wDiv * ‖φ i - D.centroid ℝ φ‖)))
    (hshift :
      ‖S.centroid ℝ φ - D.centroid ℝ φ‖ ^ 2 ≤ (1 - c) * embeddingVariance D φ) :
    c * embeddingVariance D φ ≤ embeddingVariance S φ := by
  have hdisp := embeddingVariance_le_meanSqDistFrom_of_isTopKSubset_lmsrPrice hβ hw hS htop
  rw [meanSqDistFrom_eq_embeddingVariance_add_norm_sub_sq hS] at hdisp
  linarith

end VarianceDispersion

/-! ### Part 3: Counterexamples to Literal Proposition 4.3 -/

section Counterexamples

private lemma eq_of_isTopKSubset_of_strict {ι : Type*} {D S S' : Finset ι} {K : ℕ}
    {score : ι → ℝ} (hS_sub : S ⊆ D) (hS_card : S.card = K)
    (hstrict : ∀ i ∈ S, ∀ j ∈ D, j ∉ S → score j < score i)
    (htop' : IsTopKSubset D S' K score) : S' = S := by
  by_contra hne
  have hnot1 : ¬ S ⊆ S' := fun h ↦
    hne (Finset.eq_of_subset_of_card_le h (by rw [htop'.2.1, hS_card])).symm
  have hnot2 : ¬ S' ⊆ S := fun h ↦
    hne (Finset.eq_of_subset_of_card_le h (by rw [hS_card, htop'.2.1]))
  obtain ⟨i, hiS, hiS'⟩ := Finset.not_subset.mp hnot1
  obtain ⟨j, hjS', hjS⟩ := Finset.not_subset.mp hnot2
  linarith [htop'.2.2 j hjS' i (hS_sub hiS) hiS', hstrict i hiS j (htop'.1 hjS') hjS]

private lemma isTopKSubset_lmsrPrice_of_strict {ι : Type*} {D S : Finset ι} {K : ℕ}
    (hS_sub : S ⊆ D) (hS_card : S.card = K) {β : ℝ} (hβ : 0 < β) {q : ι → ℝ}
    (hq : ∀ i ∈ S, ∀ j ∈ D, j ∉ S → q j < q i) :
    IsTopKSubset D S K (lmsrPrice D β q) ∧
      ∀ S', IsTopKSubset D S' K (lmsrPrice D β q) → S' = S := by
  have hstrict : ∀ i ∈ S, ∀ j ∈ D, j ∉ S → lmsrPrice D β q j < lmsrPrice D β q i := by
    intro i hi j hj hjS
    rw [lmsrPrice_lt_lmsrPrice_iff ⟨j, hj⟩ hβ]
    exact hq i hi j hj hjS
  exact ⟨⟨hS_sub, hS_card, fun i hi j hj hjS ↦ (hstrict i hi j hj hjS).le⟩,
    fun S' htop' ↦ eq_of_isTopKSubset_of_strict hS_sub hS_card hstrict htop'⟩

private lemma card_filter_lt_fin_two_mul_add_one (K : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * K + 1) ↦ i.val < K)).card = K := by
  simpa using Finset.card_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩

private lemma twoCluster_topK_properties {K : ℕ} (hK : 0 < K) {a b : ℝ} (hba : b < a) :
    let φ : Fin (2 * K + 1) → ℝ := fun i ↦ if i.val < K then a else b
    let S : Finset (Fin (2 * K + 1)) := Finset.univ.filter (fun i ↦ i.val < K)
    S.card = K ∧ embeddingVariance S φ = 0 ∧ 0 < embeddingVariance Finset.univ φ ∧
    coveringRadius Finset.univ S φ = a - b ∧
    ∀ {β wDiv : ℝ}, 0 < β → 0 < wDiv →
      IsTopKSubset Finset.univ S K
        (lmsrPrice Finset.univ β
          (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) ∧
      ∀ S', IsTopKSubset Finset.univ S' K
          (lmsrPrice Finset.univ β
            (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) →
        S' = S := by
  intro φ S
  have hS_card : S.card = K := card_filter_lt_fin_two_mul_add_one K
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card.symm ▸ hK)
  have hSc_card : (Finset.univ \ S).card = K + 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [hS_card, Finset.card_univ, Fintype.card_fin] at h; omega
  have hS_sum : ∑ i ∈ S, φ i = (K : ℝ) * a := by
    rw [Finset.sum_congr rfl fun i hi ↦ show φ i = a by
      simp [φ, (Finset.mem_filter.mp hi).2], Finset.sum_const, hS_card, nsmul_eq_mul]
  have hSc_sum : ∑ i ∈ Finset.univ \ S, φ i = ((K + 1 : ℕ) : ℝ) * b := by
    rw [Finset.sum_congr rfl fun i hi ↦ show φ i = b by
      have hi' : ¬ i.val < K := fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [φ, hi'], Finset.sum_const, hSc_card, nsmul_eq_mul]
  have hsum_univ : ∑ i : Fin (2 * K + 1), φ i = (K : ℝ) * a + ((K + 1 : ℕ) : ℝ) * b := by
    linarith [Finset.sum_sdiff (Finset.subset_univ S) (f := φ), hS_sum, hSc_sum]
  set N : ℝ := ((2 * K + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN_eq : N = (K : ℝ) + ((K + 1 : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
  have hcent_univ :
      Finset.univ.centroid ℝ φ = ((K : ℝ) * a + ((K + 1 : ℕ) : ℝ) * b) / N := by
    rw [centroid_eq_inv_card_smul_sum Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin,
      hsum_univ, smul_eq_mul, div_eq_inv_mul]
  have hdist_S :
      ∀ i ∈ S, ‖φ i - Finset.univ.centroid ℝ φ‖ = ((K + 1 : ℕ) : ℝ) * (a - b) / N := by
    intro i hi
    rw [show φ i - Finset.univ.centroid ℝ φ = ((K + 1 : ℕ) : ℝ) * (a - b) / N by
      rw [hcent_univ]; simp only [φ, (Finset.mem_filter.mp hi).2, ↓reduceIte]
      have hN_ne := hN_pos.ne'; rw [hN_eq] at hN_ne ⊢; field_simp [hN_ne]; ring,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdist_Sc : ∀ j ∉ S, ‖φ j - Finset.univ.centroid ℝ φ‖ = (K : ℝ) * (a - b) / N := by
    intro j hj
    have hjK : ¬ j.val < K := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [show φ j - Finset.univ.centroid ℝ φ = -((K : ℝ) * (a - b) / N) by
      rw [hcent_univ]; simp only [φ, hjK, ↓reduceIte]
      have hN_ne := hN_pos.ne'; rw [hN_eq] at hN_ne ⊢; field_simp [hN_ne]; ring,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hcent_S : S.centroid ℝ φ = a := by
    rw [centroid_eq_inv_card_smul_sum hS_ne, hS_card, hS_sum, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]
  have hvar_S : embeddingVariance S φ = 0 := by
    rw [embeddingVariance_def, hcent_S]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦ by
      simp [φ, (Finset.mem_filter.mp hi).2])
  have hvar_univ : 0 < embeddingVariance Finset.univ φ := by
    have h0 : (⟨0, by omega⟩ : Fin (2 * K + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩
    have hterm : 0 < ‖φ ⟨0, by omega⟩ - Finset.univ.centroid ℝ φ‖ ^ 2 := by
      rw [hdist_S _ h0]; positivity
    have hsingle := Finset.single_le_sum (f := fun i ↦ ‖φ i - Finset.univ.centroid ℝ φ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * K + 1)))
    rw [embeddingVariance_def, Finset.card_univ, Fintype.card_fin]
    exact mul_pos (inv_pos.mpr hN_pos) (lt_of_lt_of_le hterm hsingle)
  have hcov : coveringRadius Finset.univ S φ = a - b := by
    refine le_antisymm ?_ ?_
    · rw [coveringRadius_le_iff Finset.univ_nonempty hS_ne]; intro j _
      refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, ?_⟩
      simp only [φ, show (⟨0, by omega⟩ : Fin (2 * K + 1)).val < K from hK, ↓reduceIte]
      split_ifs
      · rw [sub_self, norm_zero]; linarith
      · rw [Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
    · refine le_trans ?_ (Optimization.pointSetDist_le_coveringRadius (d := fun j i ↦ ‖φ j - φ i‖)
        (Finset.mem_univ (⟨K, by omega⟩ : Fin (2 * K + 1))) (C := S))
      rw [Optimization.le_pointSetDist_iff hS_ne]; intro i hi
      simp only [φ, (Finset.mem_filter.mp hi).2, show ¬ (⟨K, by omega⟩ : Fin (2 * K + 1)).val < K
        by simp, ↓reduceIte, Real.norm_eq_abs, abs_of_neg (by linarith : b - a < 0), neg_sub]
      linarith
  refine ⟨hS_card, hvar_S, hvar_univ, hcov, fun {β wDiv} hβ hw ↦ ?_⟩
  refine isTopKSubset_lmsrPrice_of_strict (Finset.subset_univ _) hS_card hβ fun i hi j _ hjS ↦ ?_
  rw [centroidDiversitySignal_apply, centroidDiversitySignal_apply, clusterCentroid_def,
    ← centroid_eq_inv_card_smul_sum Finset.univ_nonempty]
  rw [hdist_S i hi, hdist_Sc j hjS]
  have hK_lt : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hK_lt (sub_pos.mpr hba)) hN_pos) hw

private lemma fin5_base_properties :
    let φ : Fin 5 → ℝ := ![3, 3, -2, -2, -2]
    let S : Finset (Fin 5) := {0, 1}
    S.card = 2 ∧ Finset.univ.centroid ℝ φ = 0 ∧ embeddingVariance Finset.univ φ = 6 ∧
    embeddingVariance S φ = 0 ∧ coveringRadius Finset.univ S φ = 5 := by
  intro φ S
  have h01 : (0 : Fin 5) ∉ ({1} : Finset (Fin 5)) := by decide
  have hS_ne : S.Nonempty := by simp [S]
  have hcent : Finset.univ.centroid ℝ φ = 0 := by
    rw [centroid_eq_inv_card_smul_sum Finset.univ_nonempty, Fin.sum_univ_five]; norm_num [φ]
  have hvar_univ : embeddingVariance Finset.univ φ = 6 := by
    rw [embeddingVariance_def, hcent, Fin.sum_univ_five]; norm_num [φ]
  have hcent_S : S.centroid ℝ φ = 3 := by
    rw [centroid_eq_inv_card_smul_sum hS_ne, show S.card = 2 by decide, Finset.sum_insert h01,
      Finset.sum_singleton]; norm_num [φ]
  have hvar_S : embeddingVariance S φ = 0 := by
    rw [embeddingVariance_def, hcent_S, Finset.sum_insert h01, Finset.sum_singleton]; norm_num [φ]
  have hcov : coveringRadius Finset.univ S φ = 5 := by
    refine le_antisymm ?_ ?_
    · rw [coveringRadius_le_iff Finset.univ_nonempty hS_ne]
      intro j _; exact ⟨0, by simp [S], by fin_cases j <;> norm_num [φ]⟩
    · refine le_trans ?_ (Optimization.pointSetDist_le_coveringRadius (d := fun j i ↦ ‖φ j - φ i‖)
        (Finset.mem_univ (2 : Fin 5)) (C := S))
      rw [Optimization.le_pointSetDist_iff hS_ne]; intro i hi; fin_cases hi <;> norm_num [φ]
  exact ⟨by decide, hcent, hvar_univ, hvar_S, hcov⟩

/-- **Counterexample 1 to Literal Proposition 4.3 (5-point centroid-distance zero variance)**:
on `Fin 5` with `φ = ![3, 3, -2, -2, -2]` and `K = 2`, `S = {0, 1}` is the unique top-`2` LMSR
subset for every `β > 0, wDiv > 0`, yet `embeddingVariance S φ = 0 < 6 =
embeddingVariance Finset.univ φ` and `coveringRadius Finset.univ S φ = 5`. -/
theorem exists_topK_diversity_embeddingVariance_zero :
    ∃ (φ : Fin 5 → ℝ) (S : Finset (Fin 5)),
      S.card = 2 ∧
      embeddingVariance Finset.univ φ = 6 ∧
      embeddingVariance S φ = 0 ∧
      coveringRadius Finset.univ S φ = 5 ∧
      ∀ {β wDiv : ℝ}, 0 < β → 0 < wDiv →
        IsTopKSubset Finset.univ S 2
          (lmsrPrice Finset.univ β
            (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) ∧
        ∀ S',
          IsTopKSubset Finset.univ S' 2
            (lmsrPrice Finset.univ β
              (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) →
          S' = S := by
  let φ : Fin 5 → ℝ := ![3, 3, -2, -2, -2]
  let S : Finset (Fin 5) := {0, 1}
  obtain ⟨hcard, hcent, hvar_univ, hvar_S, hcov⟩ := fin5_base_properties
  refine ⟨φ, S, hcard, hvar_univ, hvar_S, hcov, fun {β wDiv} hβ hw ↦ ?_⟩
  refine isTopKSubset_lmsrPrice_of_strict (Finset.subset_univ _) hcard hβ fun i hi j _ hjS ↦ ?_
  rw [centroidDiversitySignal_apply, centroidDiversitySignal_apply, clusterCentroid_def,
    ← centroid_eq_inv_card_smul_sum Finset.univ_nonempty]
  rw [hcent]; refine mul_lt_mul_of_pos_left ?_ hw
  fin_cases hi <;> fin_cases j <;> simp_all [φ] <;> norm_num

/-- **Counterexample 2 to Literal Proposition 4.3 (All-$K$ centroid-distance failure)**:
for every `K ≥ 1`, on `Fin (2 * K + 1)` with `K` points at `3` and `K + 1` points at `-2`,
for all `β > 0, wDiv > 0` the unique top-`K` LMSR subset `S` satisfies
`embeddingVariance S φ = 0 < embeddingVariance Finset.univ φ` and
`coveringRadius Finset.univ S φ = 5`. -/
theorem exists_topK_centroid_coveringRadius_const_for_all_K {K : ℕ} (hK : 0 < K) :
    ∃ (φ : Fin (2 * K + 1) → ℝ) (S : Finset (Fin (2 * K + 1))),
      S.card = K ∧
      embeddingVariance S φ = 0 ∧
      0 < embeddingVariance Finset.univ φ ∧
      coveringRadius Finset.univ S φ = 5 ∧
      ∀ {β wDiv : ℝ}, 0 < β → 0 < wDiv →
        IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ β
            (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) ∧
        ∀ S',
          IsTopKSubset Finset.univ S' K
            (lmsrPrice Finset.univ β
              (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) →
          S' = S := by
  have h := twoCluster_topK_properties hK (by norm_num : (-2 : ℝ) < 3)
  dsimp only at h
  exact ⟨_, _, h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2.1], h.2.2.2.2⟩

private lemma log_mul_pow_div_le {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hδ1 : δ < 1)
    {p n : ℕ} (hn : 1 ≤ n) :
    Real.log (c * (n : ℝ) ^ p / δ) ≤ (Real.log (c / δ) + (p : ℝ)) * (n : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_cδ : 0 ≤ Real.log (c / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have h1 : Real.log (c / δ) ≤ Real.log (c / δ) * (n : ℝ) :=
    le_mul_of_one_le_right hlog_cδ (by exact_mod_cast hn)
  have h2 : (p : ℝ) * Real.log (n : ℝ) ≤ (p : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg p)
  rw [show c * (n : ℝ) ^ p / δ = (c / δ) * (n : ℝ) ^ p by ring,
    Real.log_mul (div_pos hc_pos hδ).ne' (pow_pos hn_pos p).ne', Real.log_pow]
  linarith

/-- **Counterexample 3 to Literal Proposition 4.3 (Unit-ball probabilistic refutation)**:
even when embeddings lie in the unit ball (`∀ i, ‖φ i‖ ≤ 1`), for any `C > 0`, `δ ∈ (0, 1)`, and
`d ≥ 1`, there exist `K ≥ 1`, `φ : Fin (2 * K + 1) → ℝ`, and `S` of size `K` that is the
unique top-`K` LMSR subset for all `β > 0, wDiv > 0` and violates
`coveringRadius Finset.univ S φ ≤ C * Real.sqrt (d * Real.log ((2 * K + 1) / δ) / K)`
deterministically (hence with probability `1 ≥ 1 - δ`). -/
theorem not_prob_centroid_coveringRadius_O_sqrt_log_div_K {C δ : ℝ} (hC : 0 < C)
    (hδ : δ ∈ Set.Ioo 0 1) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (K : ℕ) (φ : Fin (2 * K + 1) → ℝ) (S : Finset (Fin (2 * K + 1))),
      1 ≤ K ∧ (∀ i, ‖φ i‖ ≤ 1) ∧ S.card = K ∧
      (∀ {β wDiv : ℝ}, 0 < β → 0 < wDiv →
        IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ β
            (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) ∧
        ∀ S',
          IsTopKSubset Finset.univ S' K
            (lmsrPrice Finset.univ β
              (fun i ↦ wDiv * centroidDiversitySignal (fun _ ↦ Finset.univ) φ i)) →
          S' = S) ∧
      C * Real.sqrt ((d : ℝ) * Real.log ((2 * (K : ℝ) + 1) / δ) / (K : ℝ)) <
        coveringRadius Finset.univ S φ := by
  have hδ_pos : 0 < δ := hδ.1
  set B : ℝ := Real.log (4 / δ) + (2 : ℕ)
  have hB_pos : 0 < B := by
    have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith [hδ.2]))
    positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (9 * C ^ 2 * (d : ℝ) * B / 25))
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn).le
  have hn_bound : 9 * C ^ 2 * (d : ℝ) * B / 25 < (n : ℝ) := (le_max_right _ _).trans_lt hn
  let K : ℕ := n ^ 2
  have hK_pos : 0 < K := Nat.pow_pos hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hK_cast : (K : ℝ) = (n : ℝ) ^ 2 := by push_cast [K]; ring
  have h2K1 : 2 * (K : ℝ) + 1 ≤ 4 * (n : ℝ) ^ 2 := by
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [hK_cast]; nlinarith
  have hlog_le : Real.log ((2 * (K : ℝ) + 1) / δ) ≤ B * (n : ℝ) :=
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h2K1 hδ_pos.le)).trans
      (log_mul_pow_div_le (by norm_num) hδ_pos hδ.2 hn1)
  have hdiv_lt : (d : ℝ) * Real.log ((2 * (K : ℝ) + 1) / δ) / (K : ℝ) < 25 / (9 * C ^ 2) := by
    have h1 : (d : ℝ) * Real.log ((2 * (K : ℝ) + 1) / δ) / (K : ℝ) ≤ (d : ℝ) * B / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le hd_pos.le
      rw [hK_cast] at hmul ⊢; rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    have h2 : (d : ℝ) * B / (n : ℝ) < 25 / (9 * C ^ 2) := by
      rw [div_lt_div_iff₀ hn_pos (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hn_bound (by norm_num : (0 : ℝ) < 25)]
    exact h1.trans_lt h2
  have hrate_lt : C * Real.sqrt ((d : ℝ) * Real.log ((2 * (K : ℝ) + 1) / δ) / (K : ℝ)) < 5 / 3 := by
    have hsq : Real.sqrt ((d : ℝ) * Real.log ((2 * (K : ℝ) + 1) / δ) / (K : ℝ)) < 5 / (3 * C) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 / (3 * C)),
        show (5 / (3 * C)) ^ 2 = 25 / (9 * C ^ 2) by ring]
      refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg hd_pos.le (Real.log_nonneg ?_))
        (Nat.cast_nonneg K)) hdiv_lt
      rw [one_le_div hδ_pos]; linarith [hδ.2, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    calc C * Real.sqrt ((d : ℝ) * Real.log ((2 * (K : ℝ) + 1) / δ) / (K : ℝ))
        < C * (5 / (3 * C)) := mul_lt_mul_of_pos_left hsq hC
      _ = 5 / 3 := by field_simp [hC.ne']
  have h := twoCluster_topK_properties hK_pos (by norm_num : -(2 / 3 : ℝ) < 1)
  dsimp only at h
  refine ⟨K, _, _, hK_pos, fun i ↦ ?_, h.1, h.2.2.2.2, by linarith [h.2.2.2.1]⟩
  split_ifs <;> norm_num

/-- **Counterexample 4 to Literal Proposition 4.3 (5-point $k$-NN anti-density zero variance)**:
on `Fin 5` with `φ = ![3, 3, -2, -2, -2]` and exact `3`-nearest-neighbor sets `kNN`, `raritySignal`
gives `10 / 3` on `{0, 1}` versus `5 / 3` on `{2, 3, 4}`, so `S = {0, 1}` is the unique top-`2`
LMSR subset for all `β > 0, wDiv > 0` with `embeddingVariance S φ = 0 < 6` and `coveringRadius =
5`. -/
theorem exists_topK_knn_diversity_embeddingVariance_zero :
    ∃ (φ : Fin 5 → ℝ) (kNN : Fin 5 → Finset (Fin 5)) (S : Finset (Fin 5)),
      (∀ i, i ∉ kNN i ∧ (kNN i).card = 3 ∧
        ∀ u ∈ kNN i, ∀ v ∈ Finset.univ \ insert i (kNN i), ‖φ i - φ u‖ ≤ ‖φ i - φ v‖) ∧
      S.card = 2 ∧
      embeddingVariance Finset.univ φ = 6 ∧
      embeddingVariance S φ = 0 ∧
      coveringRadius Finset.univ S φ = 5 ∧
      ∀ {β wDiv : ℝ}, 0 < β → 0 < wDiv →
        IsTopKSubset Finset.univ S 2
          (lmsrPrice Finset.univ β (fun i ↦ wDiv * raritySignal kNN φ i)) ∧
        ∀ S',
          IsTopKSubset Finset.univ S' 2
            (lmsrPrice Finset.univ β (fun i ↦ wDiv * raritySignal kNN φ i)) →
          S' = S := by
  let φ : Fin 5 → ℝ := ![3, 3, -2, -2, -2]
  let kNN : Fin 5 → Finset (Fin 5) := fun i ↦ match i with
    | 0 => {1, 2, 3} | 1 => {0, 2, 3} | 2 => {0, 3, 4} | 3 => {0, 2, 4} | 4 => {0, 2, 3}
  let S : Finset (Fin 5) := {0, 1}
  have hknn : ∀ i, i ∉ kNN i ∧ (kNN i).card = 3 ∧
      ∀ u ∈ kNN i, ∀ v ∈ Finset.univ \ insert i (kNN i), ‖φ i - φ u‖ ≤ ‖φ i - φ v‖ := by
    intro i; fin_cases i <;>
    exact ⟨by decide, by decide, fun u hu v hv ↦ by fin_cases hu <;> fin_cases v <;> simp_all [kNN,
      φ]⟩
  obtain ⟨hcard, _, hvar_univ, hvar_S, hcov⟩ := fin5_base_properties
  have hrare : ∀ i : Fin 5, raritySignal kNN φ i = if i.val < 2 then 10 / 3 else 5 / 3 := by
    intro i
    rw [raritySignal_apply, show (kNN i).card = 3 by fin_cases i <;> decide]
    fin_cases i <;> simp [kNN, Fin.isValue] <;> norm_num [φ]
  refine ⟨φ, kNN, S, hknn, hcard, hvar_univ, hvar_S, hcov, fun {β wDiv} hβ hw ↦
    isTopKSubset_lmsrPrice_of_strict (Finset.subset_univ _) hcard hβ fun i hi j _ hjS ↦
      mul_lt_mul_of_pos_left (by
        rw [hrare i, hrare j]; fin_cases hi <;> fin_cases j <;> simp_all <;> norm_num) hw⟩

private lemma exists_exact_knn {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (D : Finset ι) {k : ℕ} (hk : ∀ i ∈ D, k ≤ (D.erase i).card) (φ : ι → E) :
    ∃ kNN : ι → Finset ι,
      ∀ i ∈ D, kNN i ⊆ D ∧ i ∉ kNN i ∧ (kNN i).card = k ∧
        ∀ u ∈ kNN i, ∀ v ∈ D \ insert i (kNN i), ‖φ i - φ u‖ ≤ ‖φ i - φ v‖ := by
  have hpt : ∀ i ∈ D, ∃ T : Finset ι, T ⊆ D ∧ i ∉ T ∧ T.card = k ∧
      ∀ u ∈ T, ∀ v ∈ D \ insert i T, ‖φ i - φ u‖ ≤ ‖φ i - φ v‖ := fun i hi ↦ by
    obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image ((D.erase i).powersetCard k)
      (fun T ↦ ∑ u ∈ T, ‖φ i - φ u‖) (Finset.powersetCard_nonempty.mpr (hk i hi))
    rw [Finset.mem_powersetCard] at hT_mem
    refine ⟨T, hT_mem.1.trans (Finset.erase_subset i D),
      fun h ↦ (Finset.mem_erase.mp (hT_mem.1 h)).1 rfl, hT_mem.2, fun u hu v hv ↦ ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hv
    have hv_not : v ∉ T.erase u := fun h ↦ hv.2.2 (Finset.erase_subset u T h)
    have hT'_mem : insert v (T.erase u) ∈ (D.erase i).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨Finset.mem_erase.mpr ⟨hv.2.1, hv.1⟩, (Finset.erase_subset u T).trans hT_mem.1⟩, by
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu, hT_mem.2]
        exact Nat.sub_add_cancel (hT_mem.2 ▸ Finset.card_pos.mpr ⟨u, hu⟩)⟩
    linarith [hT_min _ hT'_mem, Finset.sum_insert (f := fun w ↦ ‖φ i - φ w‖) hv_not,
      Finset.add_sum_erase T (fun w ↦ ‖φ i - φ w‖) hu]
  choose T hT using hpt
  exact ⟨fun i ↦ if hi : i ∈ D then T i hi else ∅,
    fun i hi ↦ by simp only [dite_eq_left hi]; exact hT i hi⟩

/-- **Counterexample 5 to Literal Proposition 4.3 (Injective $k$-NN anti-density failure)**:
for every `1 ≤ k ≤ K` and `η > 0`, there exist an **injective** embedding
`φ : Fin (2 * K + 1) → ℝ` and exact `k`-nearest-neighbor neighborhoods `kNN` such that for all
`β > 0, wDiv > 0` the unique top-`K` LMSR subset `S` under `raritySignal kNN φ` satisfies
`embeddingVariance S φ ≤ η`, `1 ≤ embeddingVariance Finset.univ φ`, and
`4 ≤ coveringRadius Finset.univ S φ`. -/
theorem exists_topK_knn_injective_coveringRadius_and_low_variance
    {K k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : Fin (2 * K + 1) → ℝ) (kNN : Fin (2 * K + 1) → Finset (Fin (2 * K + 1)))
      (S : Finset (Fin (2 * K + 1))),
      Function.Injective φ ∧
      (∀ i, i ∉ kNN i ∧ (kNN i).card = k ∧
        ∀ u ∈ kNN i, ∀ v ∈ Finset.univ \ insert i (kNN i), ‖φ i - φ u‖ ≤ ‖φ i - φ v‖) ∧
      S.card = K ∧
      embeddingVariance S φ ≤ η ∧
      1 ≤ embeddingVariance Finset.univ φ ∧
      4 ≤ coveringRadius Finset.univ S φ ∧
      ∀ {β wDiv : ℝ}, 0 < β → 0 < wDiv →
        IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ β (fun i ↦ wDiv * raritySignal kNN φ i)) ∧
        ∀ S',
          IsTopKSubset Finset.univ S' K
            (lmsrPrice Finset.univ β (fun i ↦ wDiv * raritySignal kNN φ i)) →
          S' = S := by
  have hK : 0 < K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let mη : ℝ := min 1 η
  have hmη_pos : 0 < mη := lt_min zero_lt_one hη
  let δA : ℝ := mη / (2 * (K : ℝ))
  let δB : ℝ := δA / (2 * (K : ℝ))
  have hδA_pos : 0 < δA := by positivity
  have hδB_pos : 0 < δB := by positivity
  have hKδA : (K : ℝ) * δA = mη / 2 := by dsimp only [δA]; field_simp [hK_pos.ne']
  have hKδB : (K : ℝ) * δB = δA / 2 := by dsimp only [δB]; field_simp [hK_pos.ne']
  have hδA_le : δA ≤ 1 / 2 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith [mul_le_mul_of_nonneg_right hK1 hδA_pos.le, hKδA, min_le_left (1 : ℝ) η]
  let φ : Fin (2 * K + 1) → ℝ := fun i ↦
    if i.val < K then 3 + (i.val : ℝ) * δA else -2 - ((i.val - K : ℕ) : ℝ) * δB
  let S : Finset (Fin (2 * K + 1)) := Finset.univ.filter (fun i ↦ i.val < K)
  have hS_card : S.card = K := card_filter_lt_fin_two_mul_add_one K
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card.symm ▸ hK)
  have hSc_card : (Finset.univ \ S).card = K + 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [hS_card, Finset.card_univ, Fintype.card_fin] at h; omega
  have hA_bd : ∀ i ∈ S, 3 ≤ φ i ∧ φ i ≤ 3 + (K : ℝ) * δA := fun i hi ↦ by
    have hiK := (Finset.mem_filter.mp hi).2
    have hi_le : (i.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast hiK.le
    simp only [φ, hiK, ↓reduceIte]; exact ⟨by nlinarith, by nlinarith⟩
  have hB_bd : ∀ j ∉ S, -2 - (K : ℝ) * δB ≤ φ j ∧ φ j ≤ -2 := fun j hj ↦ by
    have hjK : ¬ j.val < K := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hj_le : ((j.val - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j.val - K ≤ K)
    simp only [φ, hjK, ↓reduceIte]; exact ⟨by nlinarith, by nlinarith⟩
  have hinj : Function.Injective φ := fun i j hij ↦ by
    by_cases hi : i.val < K <;> by_cases hj : j.val < K
    · simp only [φ, hi, hj, ↓reduceIte] at hij
      exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hδA_pos.ne' (by linarith)))
    · linarith [(hA_bd i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)).1,
        (hB_bd j fun h ↦ hj (Finset.mem_filter.mp h).2).2]
    · linarith [(hA_bd j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).1,
        (hB_bd i fun h ↦ hi (Finset.mem_filter.mp h).2).2]
    · simp only [φ, hi, hj, ↓reduceIte] at hij
      have hsub : i.val - K = j.val - K :=
        Nat.cast_injective (mul_right_cancel₀ hδB_pos.ne' (by linarith))
      exact Fin.ext (by linarith [hsub, Nat.sub_add_cancel (not_lt.mp hi),
        Nat.sub_add_cancel (not_lt.mp hj)])
  obtain ⟨kNN, hkNN⟩ := exists_exact_knn (k := k) (Finset.univ : Finset (Fin (2 * K + 1)))
    (fun i _ ↦ by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]; omega) φ
  have hvar_S : embeddingVariance S φ ≤ η := by
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hcent_lo : 3 ≤ S.centroid ℝ φ := by
      rw [centroid_eq_inv_card_smul_sum hS_ne, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hS_pos]
      exact (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] :
        (3 : ℝ) * (S.card : ℝ) = ∑ _ ∈ S, (3 : ℝ)).trans_le
        (Finset.sum_le_sum fun i hi ↦ (hA_bd i hi).1)
    have hcent_hi : S.centroid ℝ φ ≤ 3 + (K : ℝ) * δA := by
      rw [centroid_eq_inv_card_smul_sum hS_ne, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hS_pos]
      exact (Finset.sum_le_sum fun i hi ↦ (hA_bd i hi).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    rw [embeddingVariance_def, inv_mul_eq_div, div_le_iff₀ hS_pos]
    calc ∑ i ∈ S, ‖φ i - S.centroid ℝ φ‖ ^ 2
        ≤ ∑ _ ∈ S, η := Finset.sum_le_sum fun i hi ↦ by
          have habs : |φ i - S.centroid ℝ φ| ≤ mη / 2 := by
            rw [abs_le, ← hKδA]; constructor <;> linarith [(hA_bd i hi).1, (hA_bd i hi).2]
          rw [Real.norm_eq_abs]
          have hmη1 : mη ≤ 1 := min_le_left 1 η
          have hmηη : mη ≤ η := min_le_right 1 η
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by nlinarith)
      _ = η * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hvar_univ : 1 ≤ embeddingVariance Finset.univ φ := by
    let μ := Finset.univ.centroid ℝ φ
    have hsum_ge : (K : ℝ) * (25 / 4) ≤ ∑ x : Fin (2 * K + 1), ‖φ x - μ‖ ^ 2 := by
      by_cases hμ : μ ≤ 1 / 2
      · refine le_trans (by simp [hS_card] : (K : ℝ) * (25 / 4) ≤ ∑ _ ∈ S, (25 / 4 : ℝ))
          ((Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _))
        rw [Real.norm_eq_abs]; linarith [pow_le_pow_left₀ (by norm_num)
          ((by linarith [(hA_bd i hi).1] : (5 / 2 : ℝ) ≤ φ i - μ).trans (le_abs_self _)) 2]
      · have h1 : (K : ℝ) * (25 / 4) ≤ ∑ _ ∈ Finset.univ \ S, (25 / 4 : ℝ) := by simp [hSc_card]
        refine h1.trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := Finset.univ) (t := S))
            fun _ _ _ ↦ sq_nonneg _))
        rw [Real.norm_eq_abs]; linarith [pow_le_pow_left₀ (by norm_num)
          ((by linarith [(hB_bd j (Finset.mem_sdiff.mp hj).2).2] :
            (5 / 2 : ℝ) ≤ -(φ j - μ)).trans (neg_le_abs _)) 2]
    have hN_le : ((2 * K + 1 : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by
      exact_mod_cast (by omega : 2 * K + 1 ≤ 3 * K)
    have hN_pos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
    rw [embeddingVariance_def, Finset.card_univ, Fintype.card_fin, inv_mul_eq_div,
      one_le_div hN_pos]
    linarith
  have hcov : 4 ≤ coveringRadius Finset.univ S φ := by
    refine le_trans ?_ (Optimization.pointSetDist_le_coveringRadius (d := fun j i ↦ ‖φ j - φ i‖)
      (Finset.mem_univ (⟨K, by omega⟩ : Fin (2 * K + 1))) (C := S))
    rw [Optimization.le_pointSetDist_iff hS_ne]; intro i hi
    have hK2 := (hB_bd ⟨K, by omega⟩ (by simp [S])).2
    rw [Real.norm_eq_abs]
    exact (by linarith [(hA_bd i hi).1] : (4 : ℝ) ≤ -(φ ⟨K, by omega⟩ - φ i)).trans (neg_le_abs _)
  have hknn_prop := fun i ↦ (hkNN i (Finset.mem_univ i)).2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrare_S : ∀ i ∈ S, δA ≤ raritySignal kNN φ i := fun i hi ↦ by
    have hcard_i := (hknn_prop i).2.1
    have hdist_ge : ∀ u ∈ kNN i, δA ≤ ‖φ i - φ u‖ := fun u hu ↦ by
      have hui : u ≠ i := fun h ↦ (hknn_prop i).1 (h ▸ hu)
      by_cases huS : u ∈ S
      · have hiK := (Finset.mem_filter.mp hi).2; have huK := (Finset.mem_filter.mp huS).2
        have hiu_ne : (i.val : ℤ) ≠ (u.val : ℤ) := fun h ↦ hui (Fin.ext (Int.ofNat.inj h)).symm
        have hdiff_ge : (1 : ℝ) ≤ |(i.val : ℝ) - (u.val : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |(i.val : ℤ) - (u.val : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hiu_ne)
          exact_mod_cast h1
        have hnorm : ‖φ i - φ u‖ = |(i.val : ℝ) - (u.val : ℝ)| * δA := by
          simp only [φ, hiK, huK, ↓reduceIte, Real.norm_eq_abs]
          rw [show (3 + (i.val : ℝ) * δA) - (3 + (u.val : ℝ) * δA) =
            ((i.val : ℝ) - (u.val : ℝ)) * δA by ring, abs_mul, abs_of_pos hδA_pos]
        rw [hnorm]; nlinarith
      · have h5 : (5 : ℝ) ≤ ‖φ i - φ u‖ := by
          rw [Real.norm_eq_abs]
          exact (by linarith [(hA_bd i hi).1, (hB_bd u huS).2] : (5 : ℝ) ≤ φ i - φ u).trans
            (le_abs_self _)
        exact hδA_le.trans (by linarith)
    rw [raritySignal_apply, hcard_i, inv_mul_eq_div, le_div_iff₀ hk_pos]
    calc δA * (k : ℝ) = ∑ _ ∈ kNN i, δA := by rw [Finset.sum_const, hcard_i, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ kNN i, ‖φ i - φ u‖ := Finset.sum_le_sum hdist_ge
  have hrare_Sc : ∀ j ∉ S, raritySignal kNN φ j ≤ δA / 2 := fun j hj ↦ by
    have hcard_j := (hknn_prop j).2.1
    have hsub_B : kNN j ⊆ (Finset.univ \ S).erase j := fun u hu ↦ by
      by_contra huB
      have huS : u ∈ S := by
        by_contra huSc
        exact huB (Finset.mem_erase.mpr
          ⟨fun h ↦ (hknn_prop j).1 (h ▸ hu), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huSc⟩⟩)
      have hcard_Be : ((Finset.univ \ S).erase j).card = K := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩),
          hSc_card]; omega
      obtain ⟨v, hvB, hvk⟩ : ∃ v ∈ (Finset.univ \ S).erase j, v ∉ kNN j := by
        by_contra hnot; push Not at hnot
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hnot, fun heq ↦ huB (heq ▸ hu)⟩)
        rw [hcard_Be, hcard_j] at hlt; omega
      have hle := (hknn_prop j).2.2 u hu v (by
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨Finset.mem_univ _, ⟨(Finset.mem_erase.mp hvB).1, hvk⟩⟩)
      have hjB := hB_bd j hj; have huA := hA_bd u huS
      have hvB' := hB_bd v (Finset.mem_sdiff.mp (Finset.mem_erase.mp hvB).2).2
      simp only [Real.norm_eq_abs] at hle
      linarith [(by linarith : (5 : ℝ) ≤ -(φ j - φ u)).trans (neg_le_abs _),
        (abs_le.mpr (by constructor <;> linarith [hKδA, hKδB]) : |φ j - φ v| ≤ 1 / 4)]
    rw [raritySignal_apply, hcard_j, inv_mul_eq_div, div_le_iff₀ hk_pos]
    calc ∑ u ∈ kNN j, ‖φ j - φ u‖
        ≤ ∑ _ ∈ kNN j, (δA / 2) := Finset.sum_le_sum fun u hu ↦ by
          have hjB := hB_bd j hj
          have huB := hB_bd u (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hsub_B hu)).2).2
          rw [Real.norm_eq_abs, ← hKδB, abs_le]; constructor <;> linarith
      _ = δA / 2 * (k : ℝ) := by rw [Finset.sum_const, hcard_j, nsmul_eq_mul, mul_comm]
  refine ⟨φ, kNN, S, hinj, hknn_prop, hS_card, hvar_S, hvar_univ, hcov, fun {β wDiv} hβ hw ↦ ?_⟩
  refine isTopKSubset_lmsrPrice_of_strict (Finset.subset_univ _) hS_card hβ fun i hi j _ hjS ↦ ?_
  exact mul_lt_mul_of_pos_left (by linarith [hrare_S i hi, hrare_Sc j hjS]) hw

private noncomputable def gridEmbed (m : ℕ) (g : Fin 3 → Fin (m + 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun t ↦ (g t : ℝ) / (m : ℝ))

private lemma card_grid_ball_le (m : ℕ) (hm : 0 < m) {r : ℝ} (s : Fin 3 → Fin (m + 1)) :
    (@Finset.filter (Fin 3 → Fin (m + 1)) (fun g ↦ ‖gridEmbed m g - gridEmbed m s‖ ≤ r)
      (Classical.decPred _) Finset.univ).card ≤ (2 * Nat.floor (r * (m : ℝ)) + 1) ^ 3 := by
  let f : ℕ := Nat.floor (r * (m : ℝ))
  let I : Fin 3 → Finset (Fin (m + 1)) := fun t ↦
    Finset.univ.filter (fun x : Fin (m + 1) ↦ |(x : ℤ) - (s t : ℤ)| ≤ (f : ℤ))
  have hI_card : ∀ t : Fin 3, (I t).card ≤ 2 * f + 1 := fun t ↦ by
    let T : Finset ℤ := Finset.Icc ((s t : ℤ) - (f : ℤ)) ((s t : ℤ) + (f : ℤ))
    have hmap : Set.MapsTo (fun x : Fin (m + 1) ↦ (x : ℤ)) (I t : Set (Fin (m + 1))) (T : Set ℤ) :=
      fun x hx ↦ Finset.mem_Icc.mpr ⟨by linarith [(abs_le.mp (Finset.mem_filter.mp hx).2).1],
        by linarith [(abs_le.mp (Finset.mem_filter.mp hx).2).2]⟩
    have hle := Finset.card_le_card_of_injOn (fun x : Fin (m + 1) ↦ (x : ℤ)) hmap
      fun _ _ _ _ h ↦ Fin.ext (Nat.cast_injective (Int.ofNat.inj h))
    have hT : T.card = 2 * f + 1 := by simp only [T, Int.card_Icc]; omega
    omega
  have hsub :
      @Finset.filter (Fin 3 → Fin (m + 1)) (fun g ↦ ‖gridEmbed m g - gridEmbed m s‖ ≤ r)
        (Classical.decPred _) Finset.univ ⊆ Fintype.piFinset I := fun g hg ↦ by
    have hnorm := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hg).2
    rw [Fintype.mem_piFinset]; intro t; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hle_r : |(g t : ℝ) / (m : ℝ) - (s t : ℝ) / (m : ℝ)| ≤ r := by
      have hcoord := PiLp.norm_apply_le (gridEmbed m g - gridEmbed m s) t
      change |(gridEmbed m g - gridEmbed m s).ofLp t| ≤ r at *
      rw [← Real.norm_eq_abs]; exact hcoord.trans hnorm
    have hmul : |(g t : ℝ) - (s t : ℝ)| ≤ r * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hle_r hm_pos.le
      rw [← sub_div, abs_div, abs_of_pos hm_pos, div_mul_cancel₀ _ hm_pos.ne'] at h1; exact h1
    have hlt_int : |(g t : ℤ) - (s t : ℤ)| < (f : ℤ) + 1 := Int.cast_lt.mp <| by
      calc ((|(g t : ℤ) - (s t : ℤ)| : ℤ) : ℝ) = |(g t : ℝ) - (s t : ℝ)| := by push_cast; rfl
        _ ≤ r * (m : ℝ) := hmul
        _ < ((f : ℤ) + 1 : ℤ) := by push_cast; exact Nat.lt_floor_add_one (r * (m : ℝ))
    omega
  exact (Finset.card_le_card hsub).trans <| (Fintype.card_piFinset I).symm ▸
    (Finset.prod_le_prod fun t _ ↦ hI_card t).trans_eq
      (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl)

/-- **Counterexample 6 to Literal Proposition 4.3 (Dimension-3 `[0, 1]^3` volumetric grid
barrier)**: for any `C > 0` and `δ ∈ (0, 1)`, there exist `m ≥ 1`, `K ≥ 1`, and an injective
`[0, 1]^3`-valued embedding `φ : (Fin 3 → Fin (m + 1)) → EuclideanSpace ℝ (Fin 3)` such that
**no** `K`-element subset `S` of the `N = (m + 1)^3`-point grid can achieve covering radius
`≤ C * Real.sqrt (3 * Real.log (N / δ) / K)`. -/
theorem not_coveringRadius_O_sqrt_log_div_K_dim_three {C δ : ℝ} (hC : 0 < C)
    (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ (m K : ℕ) (φ : (Fin 3 → Fin (m + 1)) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ m ∧ 1 ≤ K ∧ Function.Injective φ ∧
      (∀ g t, (φ g).ofLp t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ S : Finset (Fin 3 → Fin (m + 1)), S.card = K →
        C * Real.sqrt
            (3 * Real.log (((Finset.univ : Finset (Fin 3 → Fin (m + 1))).card : ℝ) / δ) /
              (K : ℝ)) <
          coveringRadius Finset.univ S φ := by
  have hδ_pos : 0 < δ := hδ.1
  set B : ℝ := Real.log (8 / δ) + (15 : ℕ)
  have hB_pos : 0 < B := by
    have : 0 ≤ Real.log (8 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith [hδ.2]))
    positivity
  set A : ℝ := C * Real.sqrt (3 * B)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) ((2 * A + 1) ^ 3))
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn).le
  have hn_bound : (2 * A + 1) ^ 3 < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let m : ℕ := n ^ 5; let K : ℕ := n ^ 5
  have hm1 : 1 ≤ m := Nat.pow_pos hn1; have hK1 : 1 ≤ K := Nat.pow_pos hn1
  let φ := gridEmbed m
  have hinj : Function.Injective φ := fun g₁ g₂ h ↦ funext fun t ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    exact Fin.ext (Nat.cast_injective
      ((div_left_inj₀ hm_pos.ne').mp (congrFun (congrArg WithLp.ofLp h) t)))
  have hbox : ∀ g t, (φ g).ofLp t ∈ Set.Icc (0 : ℝ) 1 := fun g t ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    exact ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      (div_le_one hm_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (g t).isLt)⟩
  let N : ℕ := (Finset.univ : Finset (Fin 3 → Fin (m + 1))).card
  have hN_eq : N = (m + 1) ^ 3 := by simp [N, Finset.card_univ, Fintype.card_fin]
  let r : ℝ := C * Real.sqrt (3 * Real.log ((N : ℝ) / δ) / (K : ℝ))
  have hr_nonneg : 0 ≤ r := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hK_cast : (K : ℝ) = (n : ℝ) ^ 5 := by push_cast [K]; ring
  have hm_cast : (m : ℝ) = (n : ℝ) ^ 5 := by push_cast [m]; ring
  have hN_le : (N : ℝ) ≤ 8 * (n : ℝ) ^ 15 := by
    rw [hN_eq]; push_cast [m]
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hn1)
    exact (pow_le_pow_left₀ (by positivity) (by linarith : (n : ℝ) ^ 5 + 1 ≤ 2 * (n : ℝ) ^ 5)
      3).trans_eq (by ring)
  have hlog_le : Real.log ((N : ℝ) / δ) ≤ B * (n : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
    exact (Real.log_le_log (div_pos hN_pos hδ_pos)
      (div_le_div_of_nonneg_right hN_le hδ_pos.le)).trans
        (log_mul_pow_div_le (by norm_num) hδ_pos hδ.2 hn1)
  have hdiv_le : 3 * Real.log ((N : ℝ) / δ) / (K : ℝ) ≤ (3 * B) / ((n : ℝ) ^ 2) ^ 2 := by
    rw [hK_cast, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 * Real.log ((N : ℝ) / δ) ≤ 3 * (B * (n : ℝ)) := by linarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hrm_le : r * (m : ℝ) ≤ A * (n : ℝ) ^ 3 := by
    have hsq : Real.sqrt (3 * Real.log ((N : ℝ) / δ) / (K : ℝ)) ≤
        Real.sqrt (3 * B) / (n : ℝ) ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (3 * B) / (n : ℝ) ^ 2), div_pow,
        Real.sq_sqrt (by positivity)]
      exact Real.sqrt_le_sqrt hdiv_le
    calc r * (m : ℝ) ≤ C * (Real.sqrt (3 * B) / (n : ℝ) ^ 2) * (n : ℝ) ^ 5 := by
          rw [hm_cast]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq hC.le) (by positivity)
      _ = A * (n : ℝ) ^ 3 := by dsimp only [A]; field_simp [hn_pos.ne']
  have hvol_lt : K * (2 * Nat.floor (r * (m : ℝ)) + 1) ^ 3 < N := by
    have hfl := Nat.floor_le (mul_nonneg hr_nonneg (Nat.cast_nonneg m))
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn1)
    have hcube := pow_le_pow_left₀ (by positivity)
      (by nlinarith : 2 * (Nat.floor (r * (m : ℝ)) : ℝ) + 1 ≤ (2 * A + 1) * (n : ℝ) ^ 3) 3
    have hN_ge : (n : ℝ) ^ 15 < (N : ℝ) := by
      rw [hN_eq]; push_cast [m]; nlinarith [pow_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 5) 2]
    exact_mod_cast calc (K : ℝ) * (2 * (Nat.floor (r * (m : ℝ)) : ℝ) + 1) ^ 3
        ≤ (K : ℝ) * ((2 * A + 1) * (n : ℝ) ^ 3) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg K)
      _ = (2 * A + 1) ^ 3 * (n : ℝ) ^ 14 := by rw [hK_cast]; ring
      _ < (n : ℝ) * (n : ℝ) ^ 14 := mul_lt_mul_of_pos_right hn_bound (by positivity)
      _ = (n : ℝ) ^ 15 := by ring
      _ < (N : ℝ) := hN_ge
  refine ⟨m, K, φ, hm1, hK1, hinj, hbox, fun S hS_card ↦ ?_⟩
  by_contra hnot
  have hr_ge : coveringRadius Finset.univ S φ ≤ r := le_of_not_gt hnot
  rw [coveringRadius_le_iff Finset.univ_nonempty (Finset.card_pos.mp (hS_card ▸ hK1))] at hr_ge
  let ball : (Fin 3 → Fin (m + 1)) → Finset (Fin 3 → Fin (m + 1)) := fun s ↦
    @Finset.filter (Fin 3 → Fin (m + 1)) (fun g ↦ ‖φ g - φ s‖ ≤ r) (Classical.decPred _) Finset.univ
  have hsub : (Finset.univ : Finset (Fin 3 → Fin (m + 1))) ⊆ S.biUnion ball := fun g _ ↦ by
    obtain ⟨s, hs, hgs⟩ := hr_ge g (Finset.mem_univ g)
    exact Finset.mem_biUnion.mpr ⟨s, hs,
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ g, hgs⟩⟩
  have hsum_le : ∑ s ∈ S, (ball s).card ≤ K * (2 * Nat.floor (r * (m : ℝ)) + 1) ^ 3 :=
    (Finset.sum_le_sum fun s _ ↦ card_grid_ball_le m hm1 s).trans_eq
      (by rw [Finset.sum_const, hS_card, smul_eq_mul])
  linarith [((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans hsum_le]

end Counterexamples

/-! ### Part 4: Repaired Probabilistic Covering-Radius Theorems (LMSR Sampling) -/

section ProbabilisticCovering

variable {ι : Type*}

/-- The empirical LMSR probability measure on `ι` supported on finite pool `D`, assigning weight
`lmsrPrice D β q i` to each `i ∈ D`. -/
@[expose] noncomputable def lmsrPriceMeasure [MeasurableSpace ι]
    (D : Finset ι) (β : ℝ) (q : ι → ℝ) : Measure ι :=
  ∑ i ∈ D, ENNReal.ofReal (lmsrPrice D β q i) • Measure.dirac i

/-- Definitional expansion of `lmsrPriceMeasure`. -/
lemma lmsrPriceMeasure_def [MeasurableSpace ι] (D : Finset ι) (β : ℝ) (q : ι → ℝ) :
    lmsrPriceMeasure D β q = ∑ i ∈ D, ENNReal.ofReal (lmsrPrice D β q i) • Measure.dirac i :=
  rfl

private lemma finset_sum_measure_apply {α κ : Type*} [MeasurableSpace α]
    (D : Finset κ) (f : κ → Measure α) (s : Set α) :
    (∑ i ∈ D, f i) s = ∑ i ∈ D, f i s := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- For any nonempty pool `D : Finset ι`, `lmsrPriceMeasure D β q` is a probability measure. -/
theorem isProbabilityMeasure_lmsrPriceMeasure [MeasurableSpace ι] {D : Finset ι}
    (hD : D.Nonempty) (β : ℝ) (q : ι → ℝ) :
    IsProbabilityMeasure (lmsrPriceMeasure D β q) := by
  refine ⟨?_⟩
  rw [lmsrPriceMeasure_def, finset_sum_measure_apply]
  calc ∑ i ∈ D, (ENNReal.ofReal (lmsrPrice D β q i) • Measure.dirac i) Set.univ
      = ∑ i ∈ D, ENNReal.ofReal (lmsrPrice D β q i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    _ = ENNReal.ofReal (∑ i ∈ D, lmsrPrice D β q i) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ lmsrPrice_nonneg D β q i).symm
    _ = 1 := by rw [sum_lmsrPrice hD β q, ENNReal.ofReal_one]

/-- Evaluation of `lmsrPriceMeasure D β q` on any finite subset `B : Finset ι`. -/
theorem lmsrPriceMeasure_apply_finset [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (D B : Finset ι) (β : ℝ) (q : ι → ℝ) :
    lmsrPriceMeasure D β q (B : Set ι) = ENNReal.ofReal (∑ i ∈ D ∩ B, lmsrPrice D β q i) := by
  rw [lmsrPriceMeasure_def, finset_sum_measure_apply]
  have hterm : ∀ i ∈ D,
      (ENNReal.ofReal (lmsrPrice D β q i) • Measure.dirac i) (B : Set ι) =
        if i ∈ B then ENNReal.ofReal (lmsrPrice D β q i) else 0 := fun i _ ↦ by
    rw [smul_apply, Measure.dirac_apply' i B.measurableSet, smul_eq_mul]
    by_cases hi : i ∈ B <;> simp [Set.indicator, hi]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show D.filter (fun i ↦ i ∈ B) = D ∩ B by ext i; simp,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ lmsrPrice_nonneg D β q i]

/-- **Repaired Probabilistic Covering-Radius Guarantee Under I.I.D. LMSR Sampling**:
if `0 < K`, `hD : D.Nonempty`, and every `j ∈ D` has LMSR ball mass
`α ≤ ∑ i ∈ D.filter (fun i ↦ ‖φ j - φ i‖ ≤ r), lmsrPrice D β q i`, then `K` independent draws
from `lmsrPriceMeasure D β q` satisfy `S ω ⊆ D`, `(S ω).Nonempty`, `(S ω).card ≤ K`, and
`coveringRadius D (S ω) φ ≤ r` with probability at least `1 - D.card * Real.exp (-K * α)`. -/
theorem measure_coveringRadius_le_lmsrSample {E : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {K : ℕ} (hK : 0 < K) (β : ℝ) (q : ι → ℝ) (φ : ι → E)
    {r α : ℝ}
    (hmass : ∀ j ∈ D,
      α ≤ ∑ i ∈ @Finset.filter ι (fun i ↦ ‖φ j - φ i‖ ≤ r) (Classical.decPred _) D,
        lmsrPrice D β q i) :
    1 - (D.card : ℝ) * Real.exp (-(K : ℝ) * α) ≤
      (Measure.pi (fun _ : Fin K ↦ lmsrPriceMeasure D β q)).real
        {ω : Fin K → ι |
          Finset.image ω Finset.univ ⊆ D ∧
          (Finset.image ω Finset.univ).Nonempty ∧
          (Finset.image ω Finset.univ).card ≤ K ∧
          coveringRadius D (Finset.image ω Finset.univ) φ ≤ r} := by
  let ν := lmsrPriceMeasure D β q
  let μ := Measure.pi (fun _ : Fin K ↦ ν)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_lmsrPriceMeasure hD β q
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let S : (Fin K → ι) → Finset ι := fun ω ↦ Finset.image ω Finset.univ
  let Good : Set (Fin K → ι) :=
    {ω | S ω ⊆ D ∧ (S ω).Nonempty ∧ (S ω).card ≤ K ∧ coveringRadius D (S ω) φ ≤ r}
  let B : ι → Finset ι :=
    fun j ↦ @Finset.filter ι (fun i ↦ ‖φ j - φ i‖ ≤ r) (Classical.decPred _) D
  let BadSupp : Set (Fin K → ι) := (Set.univ.pi (fun _ : Fin K ↦ (D : Set ι)))ᶜ
  let BadBall : ι → Set (Fin K → ι) := fun j ↦ Set.univ.pi (fun _ : Fin K ↦ (B j : Set ι)ᶜ)
  have hBadSupp : μ.real BadSupp = 0 := by
    have hD_meas : ν (D : Set ι) = 1 := by
      rw [lmsrPriceMeasure_apply_finset, Finset.inter_self, sum_lmsrPrice hD β q,
        ENNReal.ofReal_one]
    have hpi : μ (Set.univ.pi (fun _ : Fin K ↦ (D : Set ι))) = 1 := by
      rw [Measure.pi_pi]; simp [hD_meas]
    rw [measureReal_def, measure_compl (MeasurableSet.univ_pi fun _ ↦ D.measurableSet)
      (measure_ne_top μ _), hpi, measure_univ, tsub_self, ENNReal.toReal_zero]
  have hBadBall : ∀ j ∈ D, μ.real (BadBall j) ≤ Real.exp (-(K : ℝ) * α) := fun j hj ↦ by
    let m : ℝ := ∑ i ∈ B j, lmsrPrice D β q i
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ ↦ lmsrPrice_nonneg D β q i
    have hm1 : m ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D)
      fun i _ _ ↦ lmsrPrice_nonneg D β q i).trans_eq (sum_lmsrPrice hD β q)
    have hνc : ν (B j : Set ι)ᶜ = ENNReal.ofReal (1 - m) := by
      rw [measure_compl (B j).measurableSet (measure_ne_top ν _), measure_univ,
        lmsrPriceMeasure_apply_finset,
        show D ∩ B j = B j from Finset.inter_eq_right.mpr (Finset.filter_subset _ D),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hm0]
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hνc, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
    calc (1 - m) ^ K ≤ (Real.exp (-α)) ^ K :=
          pow_le_pow_left₀ (by linarith) ((by linarith [hmass j hj] : 1 - m ≤ 1 - α).trans
            (Real.one_sub_le_exp_neg α)) K
      _ = Real.exp (-(K : ℝ) * α) := by rw [← Real.exp_nat_mul]; ring_nf
  have huniv : Set.univ ⊆ Good ∪ BadSupp ∪ ⋃ j ∈ D, BadBall j := fun ω _ ↦ by
    by_cases hsupp : ω ∈ BadSupp
    · exact Or.inl (Or.inr hsupp)
    · by_cases hball : ∃ j ∈ D, ω ∈ BadBall j
      · obtain ⟨j, hj, hjω⟩ := hball; exact Or.inr (Set.mem_biUnion hj hjω)
      · have hSne : (S ω).Nonempty := ⟨ω ⟨0, hK⟩, Finset.mem_image_of_mem ω (Finset.mem_univ _)⟩
        refine Or.inl (Or.inl ⟨fun i hi ↦ ?_, hSne,
          Finset.card_image_le.trans_eq (Fintype.card_fin K), ?_⟩)
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
          exact (by_contra fun hnot ↦ hsupp hnot :
            ω ∈ Set.univ.pi (fun _ : Fin K ↦ (D : Set ι))) k (Set.mem_univ k)
        · rw [coveringRadius_le_iff hD hSne]; intro j hj; push Not at hball
          have hn := hball j hj
          simp only [BadBall, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff, Finset.mem_coe,
            true_imp_iff, not_forall, not_not] at hn
          obtain ⟨k, hkB⟩ := hn
          exact ⟨ω k, Finset.mem_image_of_mem ω (Finset.mem_univ k),
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hkB).2⟩
  have h1 : (1 : ℝ) ≤ μ.real Good + μ.real BadSupp + ∑ j ∈ D, μ.real (BadBall j) := by
    linarith [probReal_univ (μ := μ), measureReal_mono (μ := μ) huniv,
      measureReal_union_le (μ := μ) (Good ∪ BadSupp) (⋃ j ∈ D, BadBall j),
      measureReal_union_le (μ := μ) Good BadSupp,
      measureReal_biUnion_finset_le (μ := μ) D BadBall]
  have hsum : ∑ j ∈ D, μ.real (BadBall j) ≤ (D.card : ℝ) * Real.exp (-(K : ℝ) * α) :=
    (Finset.sum_le_sum hBadBall).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  linarith

private lemma log_card_div_nonneg {D : Finset ι} (hD : D.Nonempty) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) : 0 ≤ Real.log ((D.card : ℝ) / δ) :=
  Real.log_nonneg ((one_le_div hδ.1).mpr (by
    have hD1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD.card_pos
    linarith [hδ.2]))

private lemma measure_coveringRadius_le_of_log_mass {E : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {K : ℕ} (hK : 0 < K) (β : ℝ) (q : ι → ℝ) (φ : ι → E)
    {δ r : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hmass : ∀ j ∈ D,
      Real.log ((D.card : ℝ) / δ) / (K : ℝ) ≤
        ∑ i ∈ @Finset.filter ι (fun i ↦ ‖φ j - φ i‖ ≤ r) (Classical.decPred _) D,
          lmsrPrice D β q i) :
    1 - δ ≤
      (Measure.pi (fun _ : Fin K ↦ lmsrPriceMeasure D β q)).real
        {ω : Fin K → ι |
          Finset.image ω Finset.univ ⊆ D ∧
          (Finset.image ω Finset.univ).Nonempty ∧
          (Finset.image ω Finset.univ).card ≤ K ∧
          coveringRadius D (Finset.image ω Finset.univ) φ ≤ r} := by
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hres := measure_coveringRadius_le_lmsrSample hD hK β q φ hmass
  have hexp : (D.card : ℝ) * Real.exp (-(K : ℝ) * (Real.log ((D.card : ℝ) / δ) / (K : ℝ))) = δ := by
    rw [show -(K : ℝ) * (Real.log ((D.card : ℝ) / δ) / (K : ℝ)) = -Real.log ((D.card : ℝ) / δ) by
        field_simp [hK_pos.ne'], Real.exp_neg, Real.exp_log (div_pos hD_pos hδ.1), inv_div]
    field_simp [hD_pos.ne']
  linarith

/-- **Repaired $O(\sqrt{d \log(N / \delta) / K})$ Covering-Radius Guarantee (Quadratic Ball-Mass
Regularity)**: under local ball-mass lower bound
`c * (r ^ 2 / d) ≤ ∑ i ∈ B_r(j), lmsrPrice D β q i` at
`r = Real.sqrt (d * Real.log (D.card / δ) / (c * K))` (for `0 < c`, `0 < d`, `δ ∈ Set.Ioc 0 1`,
`0 < K`), `K` i.i.d. draws from `lmsrPriceMeasure D β q` achieve covering radius `≤ r` with
probability at least `1 - δ`. -/
theorem measure_coveringRadius_le_sqrt_log_div {E : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {K d : ℕ} (hK : 0 < K) (hd : 0 < d) (β : ℝ) (q : ι → ℝ)
    (φ : ι → E) {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioc 0 1)
    (hmass : ∀ j ∈ D,
      c * ((Real.sqrt ((d : ℝ) * Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ)))) ^ 2 / (d : ℝ)) ≤
        ∑ i ∈ @Finset.filter ι
            (fun i ↦ ‖φ j - φ i‖ ≤
              Real.sqrt ((d : ℝ) * Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ))))
            (Classical.decPred _) D,
          lmsrPrice D β q i) :
    1 - δ ≤
      (Measure.pi (fun _ : Fin K ↦ lmsrPriceMeasure D β q)).real
        {ω : Fin K → ι |
          Finset.image ω Finset.univ ⊆ D ∧
          (Finset.image ω Finset.univ).Nonempty ∧
          (Finset.image ω Finset.univ).card ≤ K ∧
          coveringRadius D (Finset.image ω Finset.univ) φ ≤
            Real.sqrt ((d : ℝ) * Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ)))} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsq :
      (Real.sqrt ((d : ℝ) * Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ)))) ^ 2 =
        (d : ℝ) * Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ)) :=
    Real.sq_sqrt
      (div_nonneg (mul_nonneg hd_pos.le (log_card_div_nonneg hD hδ)) (mul_pos hc hK_pos).le)
  have hα_eq :
      c * ((Real.sqrt ((d : ℝ) * Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ)))) ^ 2 / (d : ℝ)) =
        Real.log ((D.card : ℝ) / δ) / (K : ℝ) := by
    rw [hsq]; field_simp [hc.ne', hd_pos.ne', hK_pos.ne']
  exact measure_coveringRadius_le_of_log_mass hD hK β q φ hδ fun j hj ↦ hα_eq ▸ hmass j hj

/-- **General $d$-Dimensional Covering-Radius Guarantee Under LMSR Sampling**:
under $d$-dimensional local ball-mass regularity
`c * (r / Real.sqrt d) ^ d ≤ ∑ i ∈ B_r(j), lmsrPrice D β q i` at
`r = Real.sqrt d * (Real.log (D.card / δ) / (c * K)) ^ (1 / d : ℝ)`, `K` i.i.d. draws from
`lmsrPriceMeasure D β q` achieve covering radius `≤ r` with probability at least `1 - δ`. -/
theorem measure_coveringRadius_le_rpow_dim {E : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E]
    {D : Finset ι} (hD : D.Nonempty) {K d : ℕ} (hK : 0 < K) (hd : 0 < d) (β : ℝ) (q : ι → ℝ)
    (φ : ι → E) {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioc 0 1)
    (hmass : ∀ j ∈ D,
      c * ((Real.sqrt (d : ℝ) *
          (Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ))) ^ (1 / (d : ℝ))) / Real.sqrt (d : ℝ)) ^ d ≤
        ∑ i ∈ @Finset.filter ι
            (fun i ↦ ‖φ j - φ i‖ ≤
              Real.sqrt (d : ℝ) *
                (Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ))) ^ (1 / (d : ℝ)))
            (Classical.decPred _) D,
          lmsrPrice D β q i) :
    1 - δ ≤
      (Measure.pi (fun _ : Fin K ↦ lmsrPriceMeasure D β q)).real
        {ω : Fin K → ι |
          Finset.image ω Finset.univ ⊆ D ∧
          (Finset.image ω Finset.univ).Nonempty ∧
          (Finset.image ω Finset.univ).card ≤ K ∧
          coveringRadius D (Finset.image ω Finset.univ) φ ≤
            Real.sqrt (d : ℝ) *
              (Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ))) ^ (1 / (d : ℝ))} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let u : ℝ := Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ))
  have hu_nonneg : 0 ≤ u := div_nonneg (log_card_div_nonneg hD hδ) (mul_pos hc hK_pos).le
  have hpow_d : ((Real.sqrt (d : ℝ) * u ^ (1 / (d : ℝ))) / Real.sqrt (d : ℝ)) ^ d = u := by
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hd_pos).ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hu_nonneg, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hα_eq :
      c * ((Real.sqrt (d : ℝ) *
          (Real.log ((D.card : ℝ) / δ) / (c * (K : ℝ))) ^ (1 / (d : ℝ))) / Real.sqrt (d : ℝ)) ^ d =
        Real.log ((D.card : ℝ) / δ) / (K : ℝ) := by
    dsimp only [u] at hpow_d; rw [hpow_d]; field_simp [hc.ne', hK_pos.ne']
  exact measure_coveringRadius_le_of_log_mass hD hK β q φ hδ fun j hj ↦ hα_eq ▸ hmass j hj

/-- **Joint-Hypothesis Non-Vacuity Witness for Proposition 4.3**: on the symmetric non-constant
4-point dataset `φ = ![-1, -1, 1, 1]` on `Fin 4`, all hypotheses of both the deterministic
centroid-shift variance-preservation theorem (`K = 2`, `S = {0, 2}`,
`0 < embeddingVariance D φ ≤ embeddingVariance S φ`) and the probabilistic LMSR-sampling
covering-radius theorem (`K = 8`, `d = 1`, `c = 1 / 2`, `δ = 1 / 2`, `α = Real.log 8 / 8`) hold
simultaneously with strictly positive probability `1 - δ = 1 / 2 > 0`. -/
theorem nonvacuity_coverage_diversity :
    ∃ (φ : Fin 4 → ℝ) (S : Finset (Fin 4)),
      (∃ i j : Fin 4, φ i ≠ φ j) ∧
      0 < embeddingVariance Finset.univ φ ∧
      embeddingVariance Finset.univ φ ≤ embeddingVariance S φ ∧
      IsTopKSubset Finset.univ S 2
        (lmsrPrice Finset.univ 1 (fun i ↦ 1 * ‖φ i - Finset.univ.centroid ℝ φ‖)) ∧
      let r := Real.sqrt ((1 : ℕ) * Real.log (((Finset.univ : Finset (Fin 4)).card : ℝ) / (1 / 2)) /
        ((1 / 2 : ℝ) * (8 : ℕ)))
      let α := (1 / 2 : ℝ) * (r ^ 2 / (1 : ℕ))
      (∀ j ∈ (Finset.univ : Finset (Fin 4)),
        α ≤ ∑ i ∈ @Finset.filter (Fin 4) (fun i ↦ ‖φ j - φ i‖ ≤
          r) (Classical.decPred _) Finset.univ,
          lmsrPrice Finset.univ 1 (fun i ↦ 1 * ‖φ i - Finset.univ.centroid ℝ φ‖) i) ∧
      0 < 1 - ((Finset.univ : Finset (Fin 4)).card : ℝ) * Real.exp (-(8 : ℕ) * α) ∧
      (1 / 2 : ℝ) ≤
        (Measure.pi (fun _ : Fin 8 ↦
          lmsrPriceMeasure (Finset.univ : Finset (Fin 4)) 1
            (fun i ↦ 1 * ‖φ i - Finset.univ.centroid ℝ φ‖))).real
          {ω : Fin 8 → Fin 4 |
            Finset.image ω Finset.univ ⊆ Finset.univ ∧
            (Finset.image ω Finset.univ).Nonempty ∧
            (Finset.image ω Finset.univ).card ≤ 8 ∧
            coveringRadius Finset.univ (Finset.image ω Finset.univ) φ ≤ r} := by
  let φ : Fin 4 → ℝ := ![-1, -1, 1, 1]
  let S : Finset (Fin 4) := {0, 2}
  let q : Fin 4 → ℝ := fun i ↦ 1 * ‖φ i - Finset.univ.centroid ℝ φ‖
  have h02 : (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  have hS_ne : S.Nonempty := by simp [S]
  have hcent : Finset.univ.centroid ℝ φ = 0 := by
    rw [centroid_eq_inv_card_smul_sum Finset.univ_nonempty, Fin.sum_univ_four]; norm_num [φ]
  have hvar_univ : embeddingVariance Finset.univ φ = 1 := by
    rw [embeddingVariance_def, hcent, Fin.sum_univ_four]; norm_num [φ]
  have hcent_S : S.centroid ℝ φ = 0 := by
    rw [centroid_eq_inv_card_smul_sum hS_ne, show S.card = 2 by decide, Finset.sum_insert h02,
      Finset.sum_singleton]; norm_num [φ]
  have hvar_S : embeddingVariance S φ = 1 := by
    rw [embeddingVariance_def, show S.card = 2 by decide, hcent_S, Finset.sum_insert h02,
      Finset.sum_singleton]; norm_num [φ]
  have hq_const : q = fun _ ↦ 1 := by
    ext i; simp only [q, hcent, sub_zero, one_mul]; fin_cases i <;> norm_num [φ]
  have htop : IsTopKSubset Finset.univ S 2 (lmsrPrice Finset.univ 1 q) := by
    rw [isTopKSubset_lmsrPrice_iff zero_lt_one]
    exact ⟨Finset.subset_univ _, by decide, fun _ _ _ _ _ ↦ by rw [hq_const]⟩
  let r := Real.sqrt ((1 : ℕ) * Real.log (((Finset.univ : Finset (Fin 4)).card : ℝ) / (1 / 2)) /
    ((1 / 2 : ℝ) * (8 : ℕ)))
  let α := (1 / 2 : ℝ) * (r ^ 2 / (1 : ℕ))
  have hlog8_lt : Real.log 8 < 3 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h8 : (8 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    exact (Real.log_lt_log (by norm_num) h8).trans_eq (Real.log_exp 3)
  have hα_eq : α = Real.log 8 / 8 := by
    have hsq : r ^ 2 = Real.log 8 / 4 := by
      dsimp only [r]
      rw [show (1 : ℕ) * Real.log (((Finset.univ : Finset (Fin 4)).card : ℝ) / (1 / 2)) /
        ((1 / 2 : ℝ) * (8 : ℕ)) = Real.log 8 / 4 by norm_num [Finset.card_univ],
        Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
    dsimp only [α]; rw [hsq]; norm_num; ring
  have hmass : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      α ≤ ∑ i ∈ @Finset.filter (Fin 4) (fun i ↦ ‖φ j - φ i‖ ≤ r) (Classical.decPred _) Finset.univ,
        lmsrPrice Finset.univ 1 q i := fun j _ ↦ by
    let B := @Finset.filter (Fin 4) (fun i ↦ ‖φ j - φ i‖ ≤ r) (Classical.decPred _) Finset.univ
    let P : Finset (Fin 4) := if j.val < 2 then {0, 1} else {2, 3}
    have hP_card : P.card = 2 := by fin_cases j <;> decide
    have hP_sub : P ⊆ B := fun i hi ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, by
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        fin_cases j <;> fin_cases i <;> simp_all [P, φ]⟩
    have hsum_B : ∑ i ∈ B, lmsrPrice Finset.univ 1 q i = (B.card : ℝ) * (1 / 4) := by
      have hp : ∀ i : Fin 4, lmsrPrice Finset.univ 1 q i = 1 / 4 := fun i ↦ by
        rw [hq_const, lmsrPrice_const Finset.univ_nonempty]; norm_num [Finset.card_univ]
      rw [Finset.sum_congr rfl fun i _ ↦ hp i, Finset.sum_const, nsmul_eq_mul]
    have hcard_real : (2 : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast (hP_card ▸ Finset.card_le_card hP_sub)
    linarith [hα_eq, hlog8_lt]
  have hprob_pos : 0 < 1 - ((Finset.univ : Finset (Fin 4)).card : ℝ) * Real.exp (-(8 : ℕ) * α) := by
    rw [hα_eq, show ((Finset.univ : Finset (Fin 4)).card : ℝ) = 4 by norm_num,
      show -((8 : ℕ) : ℝ) * (Real.log 8 / 8) = -Real.log 8 by norm_num; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hprob := measure_coveringRadius_le_sqrt_log_div
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
    (K := 8) (d := 1) (by decide) (by decide) 1 q φ (by norm_num : (0 : ℝ) < 1 / 2)
    ⟨by norm_num, by norm_num⟩ hmass
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hprob
  refine ⟨φ, S, ⟨0, 2, by norm_num [φ]⟩, by linarith [hvar_univ], by linarith [hvar_univ, hvar_S],
    htop, hmass, hprob_pos, hprob⟩

end ProbabilisticCovering

end Papers.arxiv_2510_02456
