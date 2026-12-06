module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v1), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_14730.DistributionFamilies

/-!
# Expected Cost and Closed-Form Variance for Symmetric Noise Families

This module formalizes Proposition 3.5 (`prop:cost-var`) and its proof in Appendix B
(`proof:con-var`) of Gilani et al. (`arXiv:2504.14730v1`), establishing the expected cost
and closed-form quadratic variance formulas for both the continuous piecewise-constant PDF family
(Definition 3.3) and the discrete symmetric PMF family (Definition 3.4).

## Main declarations

- `Papers.arxiv_2504_14730.continuousBinAvg`, `continuousBinAvg_neg`, `continuousBinAvg_sq`:
  bin-average cost $A_i = \frac{1}{\Delta} \int_{I_i} c(z)\,dz$ and its quadratic closed form
  $\Delta^2 (i^2 + \frac{1}{12})$.
- `Papers.arxiv_2504_14730.expectedCost_continuousNoiseMeasure`,
  `Papers.arxiv_2504_14730.expectedCost_discreteNoiseMeasure`:
  Proposition 3.5 expected cost $\mathbb{E}[c(Z)] = p_0 A_0 + 2 \sum_{i=1}^{N-1} p_i A_i +
  2 p_N \sum_{k=0}^\infty r^k A_{k+N}$ for continuous and discrete distributions.
- `Papers.arxiv_2504_14730.integrable_pow_continuousNoiseMeasure`,
  `Papers.arxiv_2504_14730.integrable_pow_discreteNoiseMeasure`,
  `Papers.arxiv_2504_14730.integral_id_continuousNoiseMeasure`,
  `Papers.arxiv_2504_14730.integral_id_discreteNoiseMeasure`:
  polynomial moment integrability and zero mean $\mathbb{E}[Z] = 0$.
- `Papers.arxiv_2504_14730.tailSqMoment`, `Papers.arxiv_2504_14730.tsum_tail_sq`:
  closed-form tail moment $\sum_{i=N}^\infty r^{i-N} i^2 =
  \frac{r^2 (N - 1)^2 + N^2 (1 - 2r) + r (2N + 1)}{(1 - r)^3}$.
- `Papers.arxiv_2504_14730.variance_continuousNoiseMeasure`,
  `Papers.arxiv_2504_14730.variance_discreteNoiseMeasure`:
  Proposition 3.5 closed-form variance formulas (Eq. (22) `eq:var-cont`).
- `Papers.arxiv_2504_14730.exists_normalized_pos_variance_witness`:
  intended-domain non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2504.14730v1`):
- Proposition 3.5 (`prop:cost-var`, `main.tex:474-505`) & Appendix B
  (`proof:con-var`, `main.tex:1010-1043`):
  `continuousBinAvg`, `continuousBinAvg_sq`, `expectedCost_continuousNoiseMeasure`,
  `expectedCost_discreteNoiseMeasure`, `integral_id_continuousNoiseMeasure`,
  `integral_id_discreteNoiseMeasure`, `tailSqMoment`, `tsum_tail_sq`,
  `variance_continuousNoiseMeasure`, `variance_discreteNoiseMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_14730

section CostAndVariance

/-- Bin-average cost $A_i = \frac{1}{\Delta} \int_{I_i} c(z)\,dz$ over the open bin $I_i$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousBinAvg (Δ : ℝ) (c : ℝ → ℝ) (i : ℤ) : ℝ :=
  (1 / Δ) * ∫ z in binInterval Δ i, c z ∂volume

/-- Unfolding formula for `continuousBinAvg`. -/
lemma continuousBinAvg_def (Δ : ℝ) (c : ℝ → ℝ) (i : ℤ) :
    continuousBinAvg Δ c i = (1 / Δ) * ∫ z in binInterval Δ i, c z ∂volume := rfl

/-- Symmetry of bin averages when the cost function $c$ is even: $A_{-i} = A_i$. -/
lemma continuousBinAvg_neg (Δ : ℝ) {c : ℝ → ℝ} (hc_symm : ∀ z, c (-z) = c z) (i : ℤ) :
    continuousBinAvg Δ c (-i) = continuousBinAvg Δ c i := by
  rw [continuousBinAvg_def, continuousBinAvg_def]; congr 1
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg c (binInterval Δ (-i))
  rw [preimage_neg_binInterval, neg_neg] at h; rw [← h]
  exact setIntegral_congr_fun (measurableSet_binInterval Δ i) fun z _ ↦ hc_symm z

/-- Closed form of $A_i$ for quadratic cost $c(z) = z^2$: $A_i = \Delta^2 (i^2 + \frac{1}{12})$. -/
lemma continuousBinAvg_sq {Δ : ℝ} (hΔ : 0 < Δ) (i : ℤ) :
    continuousBinAvg Δ (fun z ↦ z ^ 2) i = Δ ^ 2 * ((i : ℝ) ^ 2 + 1 / 12) := by
  have hle : (i - 1 / 2 : ℝ) * Δ ≤ (i + 1 / 2 : ℝ) * Δ := by nlinarith
  have hint : ∫ z in binInterval Δ i, z ^ 2 ∂volume =
      ∫ z in ((i - 1 / 2 : ℝ) * Δ)..((i + 1 / 2 : ℝ) * Δ), z ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, binInterval_def, ← integral_Ioc_eq_integral_Ioo]
  rw [continuousBinAvg_def, hint, integral_pow]; field_simp [hΔ.ne']; ring

private lemma sum_pcWeight_mul_eq_of_hasSum {N : ℕ} (hN : 0 < N) {r : ℝ}
    {p : Fin (N + 1) → ℝ} {g : ℤ → ℝ} (hg_symm : ∀ i, g (-i) = g i) {L : ℝ}
    (hsum : HasSum (fun i : ℤ ↦ pcWeight N r p i * g i) L) :
    L = p ⟨0, Nat.zero_lt_succ N⟩ * g 0 +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * g (j.1 : ℤ)) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * g (k + N : ℕ) := by
  by_cases hpN : p ⟨N, Nat.lt_succ_self N⟩ = 0
  · let gT : ℤ → ℝ := fun i ↦ if i.natAbs < N then g i else 0
    have hgt0 : (fun k : ℕ ↦ r ^ k * gT (k + N : ℕ)) = fun _ ↦ 0 := funext fun k ↦ by
      have hn : ¬ (((k + N : ℕ) : ℤ)).natAbs < N := by rw [Int.natAbs_natCast]; omega
      dsimp only [gT]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, mul_zero]
    have htr := hasSum_pcWeight_mul hN p (g := gT) (fun i ↦ by
      dsimp only [gT]
      rw [Int.natAbs_neg, hg_symm]) (by rw [hgt0]; exact summable_zero)
    have hfin : (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * gT (j.1 : ℤ)) =
        ∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * g (j.1 : ℤ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.1 = 0
        · simp [hj]
        · simp [hj, gT, j.2]
    have hcongr : (fun i : ℤ ↦ pcWeight N r p i * gT i) = fun i : ℤ ↦ pcWeight N r p i * g i :=
      funext fun i ↦ by
        by_cases hi : i.natAbs < N
        · dsimp only [gT]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hi hn]
        · have hle : N ≤ i.natAbs := Nat.le_of_not_lt hi
          dsimp only [gT]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, pcWeight_of_le_natAbs r p hle, hpN,
            zero_mul, mul_zero, zero_mul]
    rw [hcongr, show gT 0 = g 0 by simp [gT, hN], hfin, hgt0, tsum_zero, mul_zero,
      add_zero] at htr
    rw [hsum.unique htr, hpN, mul_zero, zero_mul, add_zero]
  · have hnat : Summable (fun k : ℕ ↦ pcWeight N r p (k + N : ℕ) * g (k + N : ℕ)) :=
      hsum.summable.comp_injective (fun a b hab ↦ by omega)
    have hgs : Summable (fun k : ℕ ↦ r ^ k * g (k + N : ℕ)) := by
      refine (hnat.mul_left (p ⟨N, Nat.lt_succ_self N⟩)⁻¹).congr fun k ↦ ?_
      have hk : N ≤ (((k + N : ℕ) : ℤ)).natAbs := by rw [Int.natAbs_natCast]; omega
      rw [pcWeight_of_le_natAbs r p hk, Int.natAbs_natCast, Nat.add_sub_cancel]; field_simp [hpN]
    exact hsum.unique (hasSum_pcWeight_mul hN p hg_symm hgs)

/-- Continuous expected cost formula: for a symmetric integrable cost $c$ on $\mathbb{R}$,
$\mathbb{E}[c(Z)] = p_0 A_0 + 2 \sum_{i=1}^{N-1} p_i A_i +
2 p_N \sum_{k=0}^\infty r^k A_{k+N}$. -/
theorem expectedCost_continuousNoiseMeasure {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    {c : ℝ → ℝ} (hc_symm : ∀ z, c (-z) = c z)
    (hc_int : Integrable c (continuousNoiseMeasure N r Δ p)) :
    ∫ z, c z ∂continuousNoiseMeasure N r Δ p =
      p ⟨0, Nat.zero_lt_succ N⟩ * continuousBinAvg Δ c 0 +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * continuousBinAvg Δ c j.1) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * continuousBinAvg Δ c (k + N : ℕ) := by
  have hint_prod : Integrable (fun z ↦ pcPdf N r Δ p z * c z) volume := by
    simpa [smul_eq_mul] using (integrable_continuousNoiseMeasure_iff hr0 hΔ hp).mp hc_int
  rw [integral_continuousNoiseMeasure hr0 hΔ hp c]
  have hcover : ∫ z, pcPdf N r Δ p z • c z ∂volume =
      ∫ z in ⋃ i : ℤ, binInterval Δ i, pcPdf N r Δ p z * c z ∂volume := by
    have hset : (⋃ i : ℤ, binInterval Δ i) =ᵐ[volume] univ :=
      ae_eq_univ.mpr (ae_mem_iUnion_binInterval hΔ)
    rw [← setIntegral_univ]; simpa only [smul_eq_mul] using (setIntegral_congr_set hset).symm
  rw [hcover]
  have hbin : ∀ i : ℤ, ∫ z in binInterval Δ i, pcPdf N r Δ p z * c z ∂volume =
      pcWeight N r p i * continuousBinAvg Δ c i := fun i ↦ by
    have hc : EqOn (fun z ↦ pcPdf N r Δ p z * c z) (fun z ↦ (pcWeight N r p i / Δ) * c z)
        (binInterval Δ i) := fun z hz ↦ by
      dsimp only
      rw [pcPdf_of_mem_binInterval N r hΔ p hz]
    rw [setIntegral_congr_fun (measurableSet_binInterval Δ i) hc, integral_const_mul,
      continuousBinAvg_def]; ring
  exact sum_pcWeight_mul_eq_of_hasSum hN (continuousBinAvg_neg Δ hc_symm)
    ((hasSum_integral_iUnion (measurableSet_binInterval Δ) (pairwise_disjoint_binInterval hΔ)
      hint_prod.integrableOn).congr_fun fun i ↦ (hbin i).symm)

/-- Discrete expected cost formula: for a symmetric integrable cost $c$ on $\mathbb{Z}$,
$\mathbb{E}[c(Z)] = p_0 c(0) + 2 \sum_{i=1}^{N-1} p_i c(i) +
2 p_N \sum_{k=0}^\infty r^k c(k+N)$. -/
theorem expectedCost_discreteNoiseMeasure {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    {c : ℤ → ℝ} (hc_symm : ∀ i, c (-i) = c i)
    (hc_int : Integrable c (discreteNoiseMeasure N r p)) :
    ∫ i, c i ∂discreteNoiseMeasure N r p =
      p ⟨0, Nat.zero_lt_succ N⟩ * c 0 +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * c j.1) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * ∑' k : ℕ, r ^ k * c (k + N : ℕ) := by
  have hint_prod : Integrable (fun i : ℤ ↦ pcWeight N r p i * c i) Measure.count := by
    rw [discreteNoiseMeasure_def] at hc_int
    simpa [smul_eq_mul] using (integrable_withDensity_ofReal_iff (μ := Measure.count)
      measurable_from_top.aemeasurable (ae_of_all _ (pcWeight_nonneg hr0 hp))).mp hc_int
  have hint_eq : ∫ i, c i ∂discreteNoiseMeasure N r p = ∑' i : ℤ, pcWeight N r p i * c i := by
    rw [integral_countable hc_int]
    exact tsum_congr fun i ↦ by rw [discreteNoiseMeasure_real_singleton hr0 hp i, smul_eq_mul]
  rw [hint_eq]
  exact sum_pcWeight_mul_eq_of_hasSum hN hc_symm
    ((integrable_count_iff.mp hint_prod).of_norm).hasSum

private lemma summable_tail_pow {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ ((k + N : ℕ) : ℝ) ^ m * r ^ k) := by
  have hnorm : ‖r‖ < 1 := by simpa [abs_of_nonneg hr0] using hr1
  have hpow := summable_pow_mul_geometric_of_norm_lt_one m hnorm
  refine ((hpow.add (summable_geometric_of_lt_one hr0 hr1)).mul_left
    (((N + 1 : ℕ) : ℝ) ^ m)).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hmax : ((max k 1 : ℕ) : ℝ) ^ m * r ^ k ≤ (k : ℝ) ^ m * r ^ k + r ^ k := by
    rcases le_or_gt k 1 with hk | hk
    · rw [max_eq_right hk, Nat.cast_one, one_pow, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hk.le]
      exact le_add_of_nonneg_right (pow_nonneg hr0 k)
  have hbase_nat : k + N ≤ (N + 1) * max k 1 := by
    rcases le_or_gt k 1 with hk | hk
    · rw [max_eq_right hk]; omega
    · rw [max_eq_left hk.le]; nlinarith
  have hbase : ((k + N : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * ((max k 1 : ℕ) : ℝ) := by
    exact_mod_cast hbase_nat
  calc ((k + N : ℕ) : ℝ) ^ m * r ^ k
      ≤ (((N + 1 : ℕ) : ℝ) * ((max k 1 : ℕ) : ℝ)) ^ m * r ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase m) (pow_nonneg hr0 k)
    _ = ((N + 1 : ℕ) : ℝ) ^ m * (((max k 1 : ℕ) : ℝ) ^ m * r ^ k) := by rw [mul_pow, mul_assoc]
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ m * ((k : ℝ) ^ m * r ^ k + r ^ k) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma summable_pcWeight_mul_abs_pow {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (m : ℕ) (p : Fin (N + 1) → ℝ) :
    Summable (fun i : ℤ ↦ |pcWeight N r p i| * (i.natAbs : ℝ) ^ m) := by
  have hp_tail : Summable (fun k : ℕ ↦ r ^ k * ((k + N : ℕ) : ℝ) ^ m) :=
    (summable_tail_pow (N := N) hr0 hr1 m).congr fun k ↦ by ring
  have hpos_m : HasSum (fun n : ℕ ↦
      (fun i : ℤ ↦ pcWeight N r (fun j ↦ |p j|) i * (i.natAbs : ℝ) ^ m) (n + 1 : ℕ))
      ((∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else |p j.castSucc| * (j.1 : ℝ) ^ m) +
        |p ⟨N, Nat.lt_succ_self N⟩| * ∑' k : ℕ, r ^ k * ((k + N : ℕ) : ℝ) ^ m) :=
    (hasSum_pcWeight_tail_mul hN (fun j ↦ |p j|)
      (fun i : ℤ ↦ (i.natAbs : ℝ) ^ m) hp_tail.hasSum).congr_fun fun n ↦ by
      simp only [Int.natAbs_natCast]
  refine (hasSum_symm_nat_and_neg_add_one
    (fun i : ℤ ↦ pcWeight N r (fun j ↦ |p j|) i * (i.natAbs : ℝ) ^ m)
    (fun i ↦ by rw [pcWeight_neg, Int.natAbs_neg]) hpos_m).summable.congr fun i ↦ ?_
  rw [pcWeight_def, pcWeight_def]; split_ifs <;> simp [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]

private lemma integrableOn_binInterval_mul_pow {Δ : ℝ} (i : ℤ) (c : ℝ) (m : ℕ) :
    IntegrableOn (fun z : ℝ ↦ c * z ^ m) (binInterval Δ i) volume :=
  ((continuous_const.mul (continuous_id.pow m)).continuousOn.integrableOn_Icc
    (μ := (volume : Measure ℝ))).mono_set Ioo_subset_Icc_self

/-- Polynomial moments $z \mapsto z^m$ are integrable under `continuousNoiseMeasure` for
$N \ge 1$, $0 \le r < 1$, $\Delta > 0$, and $p \ge 0$. -/
theorem integrable_pow_continuousNoiseMeasure {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (m : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ m) (continuousNoiseMeasure N r Δ p) := by
  rw [integrable_continuousNoiseMeasure_iff hr0 hΔ hp]
  have hbin : ∀ i : ℤ, IntegrableOn (fun z : ℝ ↦ pcPdf N r Δ p z • z ^ m) (binInterval Δ i)
      volume := fun i ↦ (integrableOn_binInterval_mul_pow i (pcWeight N r p i / Δ) m).congr_fun
    (fun z hz ↦ by rw [smul_eq_mul, pcPdf_of_mem_binInterval N r hΔ p hz])
    (measurableSet_binInterval Δ i)
  have hbin_le : ∀ i : ℤ, ∫ z in binInterval Δ i, ‖pcPdf N r Δ p z • z ^ m‖ ∂volume ≤
      pcWeight N r p i * (((i.natAbs : ℝ) + 1) * Δ) ^ m := fun i ↦ by
    have hle := setIntegral_mono_on (hbin i).norm
      (integrableOn_const (C := (pcWeight N r p i / Δ) * (((i.natAbs : ℝ) + 1) * Δ) ^ m)
        (by rw [volume_binInterval Δ i]; exact ENNReal.ofReal_lt_top.ne))
      (measurableSet_binInterval Δ i) fun z hz ↦ by
        rw [smul_eq_mul, pcPdf_of_mem_binInterval N r hΔ p hz, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg (pcWeight_nonneg hr0 hp i) hΔ.le), abs_pow]
        have hi_abs : |(i : ℝ)| = (i.natAbs : ℝ) := by simp [Int.cast_abs]
        have hz_abs : |z| ≤ ((i.natAbs : ℝ) + 1) * Δ := by
          rw [mem_binInterval] at hz; rw [abs_le]
          exact ⟨by have := neg_abs_le (i : ℝ); rw [hi_abs] at this; nlinarith [hz.1],
            by have := le_abs_self (i : ℝ); rw [hi_abs] at this; nlinarith [hz.2]⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz_abs m)
          (div_nonneg (pcWeight_nonneg hr0 hp i) hΔ.le)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_binInterval Δ i,
      ENNReal.toReal_ofReal hΔ.le] at hle
    exact hle.trans_eq (by field_simp [hΔ.ne'])
  have hbound : Summable
      (fun i : ℤ ↦ ∫ z in binInterval Δ i, ‖pcPdf N r Δ p z • z ^ m‖ ∂volume) := by
    have hs1 := (summable_pcWeight_mul_abs_pow hN hr0 hr1 m p).mul_left ((2 * Δ) ^ m)
    have hs2 := (hasSum_pcWeight hN hr0 hr1 p).summable.mul_left ((2 * Δ) ^ m)
    refine ((hs1.add hs2).of_nonneg_of_le (fun i ↦ mul_nonneg (pcWeight_nonneg hr0 hp i)
      (by positivity)) fun i ↦ ?_).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦
        norm_nonneg _) hbin_le
    have hpow_le : (((i.natAbs : ℝ) + 1) * Δ) ^ m ≤ (2 * Δ) ^ m * ((i.natAbs : ℝ) ^ m + 1) := by
      rcases le_or_gt (i.natAbs : ℝ) 1 with h1 | h1
      · exact (pow_le_pow_left₀ (by positivity) (by nlinarith) m).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
      · calc (((i.natAbs : ℝ) + 1) * Δ) ^ m ≤ ((2 * Δ) * (i.natAbs : ℝ)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) m
          _ = (2 * Δ) ^ m * (i.natAbs : ℝ) ^ m := mul_pow _ _ _
          _ ≤ (2 * Δ) ^ m * ((i.natAbs : ℝ) ^ m + 1) := by gcongr; linarith
    have hw : |pcWeight N r p i| = pcWeight N r p i := abs_of_nonneg (pcWeight_nonneg hr0 hp i)
    calc pcWeight N r p i * (((i.natAbs : ℝ) + 1) * Δ) ^ m
        ≤ pcWeight N r p i * ((2 * Δ) ^ m * ((i.natAbs : ℝ) ^ m + 1)) :=
          mul_le_mul_of_nonneg_left hpow_le (pcWeight_nonneg hr0 hp i)
      _ = (2 * Δ) ^ m * (|pcWeight N r p i| * (i.natAbs : ℝ) ^ m) +
            (2 * Δ) ^ m * pcWeight N r p i := by rw [hw]; ring
  rw [← integrableOn_univ]
  exact (integrableOn_congr_set_ae (ae_eq_univ.mpr (ae_mem_iUnion_binInterval hΔ))).mp
    (integrableOn_iUnion_of_summable_integral_norm hbin hbound)

/-- Polynomial moments $i \mapsto (i : \mathbb{R})^m$ are integrable under `discreteNoiseMeasure`
for $N \ge 1$, $0 \le r < 1$, and $p \ge 0$. -/
theorem integrable_pow_discreteNoiseMeasure {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (m : ℕ) :
    Integrable (fun i : ℤ ↦ (i : ℝ) ^ m) (discreteNoiseMeasure N r p) := by
  rw [discreteNoiseMeasure_def, integrable_withDensity_ofReal_iff (μ := Measure.count)
    measurable_from_top.aemeasurable (ae_of_all _ (pcWeight_nonneg hr0 hp)), integrable_count_iff]
  refine (summable_pcWeight_mul_abs_pow hN hr0 hr1 m p).congr fun i ↦ ?_
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl

/-- Zero mean of the continuous distribution: $\mathbb{E}[Z] = 0$ for
$N \ge 1$, $0 \le r < 1$, $\Delta > 0$, and $p \ge 0$. -/
theorem integral_id_continuousNoiseMeasure {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∫ z : ℝ, z ∂continuousNoiseMeasure N r Δ p = 0 := by
  have hint : Integrable (fun z : ℝ ↦ z) (continuousNoiseMeasure N r Δ p) := by
    simpa only [pow_one] using integrable_pow_continuousNoiseMeasure hN hr0 hr1 hΔ hp 1
  have hneg : ∫ z : ℝ, -z ∂continuousNoiseMeasure N r Δ p =
      ∫ z : ℝ, z ∂continuousNoiseMeasure N r Δ p := by
    have h := integral_map (μ := continuousNoiseMeasure N r Δ p) (φ := (Neg.neg : ℝ → ℝ))
      measurable_neg.aemeasurable aestronglyMeasurable_id
    rw [← reflectMeasure_def, reflectMeasure_continuousNoiseMeasure N r hΔ p] at h; exact h.symm
  have hadd : ∫ z : ℝ, (z + -z) ∂continuousNoiseMeasure N r Δ p =
      ∫ z : ℝ, z ∂continuousNoiseMeasure N r Δ p +
        ∫ z : ℝ, -z ∂continuousNoiseMeasure N r Δ p :=
    integral_add hint hint.neg
  have hzero : ∫ z : ℝ, (z + -z) ∂continuousNoiseMeasure N r Δ p = 0 := by
    simp only [add_neg_cancel, integral_zero]
  linarith

/-- Zero mean of the discrete distribution: $\mathbb{E}[Z] = 0$ for
$N \ge 1$, $0 \le r < 1$, and $p \ge 0$. -/
theorem integral_id_discreteNoiseMeasure {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∫ i : ℤ, (i : ℝ) ∂discreteNoiseMeasure N r p = 0 := by
  have hint : Integrable (fun i : ℤ ↦ (i : ℝ)) (discreteNoiseMeasure N r p) := by
    simpa only [pow_one] using integrable_pow_discreteNoiseMeasure hN hr0 hr1 hp 1
  have hneg : ∫ i : ℤ, -(i : ℝ) ∂discreteNoiseMeasure N r p =
      ∫ i : ℤ, (i : ℝ) ∂discreteNoiseMeasure N r p := by
    have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
    have h := integral_map (μ := discreteNoiseMeasure N r p) (φ := (Neg.neg : ℤ → ℤ))
      measurable_neg.aemeasurable hcast.aestronglyMeasurable
    rw [← reflectMeasure_def, reflectMeasure_discreteNoiseMeasure N r p] at h
    simpa only [Int.cast_neg] using h.symm
  have hadd : ∫ i : ℤ, ((i : ℝ) + -(i : ℝ)) ∂discreteNoiseMeasure N r p =
      ∫ i : ℤ, (i : ℝ) ∂discreteNoiseMeasure N r p +
        ∫ i : ℤ, -(i : ℝ) ∂discreteNoiseMeasure N r p :=
    integral_add hint hint.neg
  have hzero : ∫ i : ℤ, ((i : ℝ) + -(i : ℝ)) ∂discreteNoiseMeasure N r p = 0 := by
    simp only [add_neg_cancel, integral_zero]
  linarith

/-- Closed-form algebraic expression for the geometric tail second moment:
$\frac{r^2 (N - 1)^2 + N^2 (1 - 2r) + r (2N + 1)}{(1 - r)^3}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tailSqMoment (N : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 * ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2 * (1 - 2 * r) + r * (2 * (N : ℝ) + 1)) /
    (1 - r) ^ 3

/-- Unfolding formula for `tailSqMoment`. -/
lemma tailSqMoment_def (N : ℕ) (r : ℝ) :
    tailSqMoment N r =
      (r ^ 2 * ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2 * (1 - 2 * r) + r * (2 * (N : ℝ) + 1)) /
        (1 - r) ^ 3 := rfl

/-- Tail geometric second-moment identity:
$\sum_{k=0}^{\infty} r^k (k + N)^2 =
\frac{r^2 (N - 1)^2 + N^2 (1 - 2r) + r (2N + 1)}{(1 - r)^3}$. -/
theorem tsum_tail_sq (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, r ^ k * ((k + N : ℕ) : ℝ) ^ 2) = tailSqMoment N r := by
  have hnorm : ‖r‖ < 1 := by simpa [abs_of_nonneg hr0] using hr1
  have hs2 : HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k) (r * (1 + r) / (1 - r) ^ 3) := by
    simpa [Nat.cast_pow] using hasSum_sq_mul_geometric_of_norm_lt_one hnorm
  have hcomb : HasSum (fun k : ℕ ↦ r ^ k * ((k + N : ℕ) : ℝ) ^ 2)
      ((r * (1 + r) / (1 - r) ^ 3) + (2 * (N : ℝ)) * (r / (1 - r) ^ 2) +
        (N : ℝ) ^ 2 * (1 - r)⁻¹) := by
    refine ((hs2.add ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left
      (2 * (N : ℝ)))).add ((hasSum_geometric_of_lt_one hr0 hr1).mul_left
        ((N : ℝ) ^ 2))).congr_fun fun k ↦ ?_; push_cast; ring
  rw [hcomb.tsum_eq, tailSqMoment_def]; field_simp [sub_ne_zero.mpr hr1.ne']; ring

/-- For $N \ge 1$ and $0 \le r < 1$, `tailSqMoment N r` is strictly positive ($\ge N^2 \ge 1$). -/
lemma tailSqMoment_pos {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < tailSqMoment N r := by
  rw [← tsum_tail_sq N hr0 hr1]
  have hs : Summable (fun k : ℕ ↦ r ^ k * ((k + N : ℕ) : ℝ) ^ 2) :=
    (summable_tail_pow (N := N) hr0 hr1 2).congr fun k ↦ by ring
  have h0 : 0 < (fun k : ℕ ↦ r ^ k * ((k + N : ℕ) : ℝ) ^ 2) 0 := by
    dsimp only
    rw [pow_zero, one_mul, zero_add]
    exact sq_pos_of_pos (Nat.cast_pos.mpr hN)
  exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun k _ ↦ by positivity)

/-- Closed-form variance of `continuousNoiseMeasure N r Δ p`:
$\mathrm{Var}(Z) = \frac{\Delta^2}{12} + 2 \Delta^2 \sum_{i=1}^{N-1} p_i i^2 +
2 p_N \Delta^2 \frac{r^2 (N - 1)^2 + N^2 (1 - 2r) + r (2N + 1)}{(1 - r)^3}$. -/
theorem variance_continuousNoiseMeasure {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_norm : IsNormalizedWeights N r p) :
    variance (id : ℝ → ℝ) (continuousNoiseMeasure N r Δ p) =
      Δ ^ 2 / 12 +
        2 * Δ ^ 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * Δ ^ 2 * tailSqMoment N r := by
  have hcost := expectedCost_continuousNoiseMeasure hN hr0 hΔ hp (c := fun z ↦ z ^ 2)
    (fun z ↦ by ring) (integrable_pow_continuousNoiseMeasure hN hr0 hr1 hΔ hp 2)
  rw [variance_of_integral_eq_zero aemeasurable_id
    (integral_id_continuousNoiseMeasure hN hr0 hr1 hΔ hp)]
  dsimp only [id_eq]; rw [hcost, continuousBinAvg_sq hΔ 0]
  have hbin_fin : (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else
      p j.castSucc * continuousBinAvg Δ (fun z ↦ z ^ 2) (j.1 : ℤ)) =
      Δ ^ 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        (Δ ^ 2 / 12) * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 = 0 <;> simp [hj, continuousBinAvg_sq hΔ (j.1 : ℤ)]; ring
  have htail_avg : (∑' k : ℕ, r ^ k * continuousBinAvg Δ (fun z ↦ z ^ 2) (k + N : ℕ)) =
      Δ ^ 2 * (∑' k : ℕ, r ^ k * ((k + N : ℕ) : ℝ) ^ 2) + (Δ ^ 2 / 12) * (1 - r)⁻¹ := by
    have hs_sq : Summable (fun k : ℕ ↦ r ^ k * ((k + N : ℕ) : ℝ) ^ 2) :=
      (summable_tail_pow (N := N) hr0 hr1 2).congr fun k ↦ by ring
    have hs_one : Summable (fun k : ℕ ↦ r ^ k * (1 : ℝ)) := by
      simpa using summable_geometric_of_lt_one hr0 hr1
    rw [show (fun k : ℕ ↦ r ^ k * continuousBinAvg Δ (fun z ↦ z ^ 2) (k + N : ℕ)) =
        fun k ↦ Δ ^ 2 * (r ^ k * ((k + N : ℕ) : ℝ) ^ 2) + (Δ ^ 2 / 12) * (r ^ k * 1) from
        funext fun k ↦ by rw [continuousBinAvg_sq hΔ (k + N : ℕ)]; push_cast; ring,
      Summable.tsum_add (hs_sq.mul_left _) (hs_one.mul_left _), tsum_mul_left, tsum_mul_left,
      show (∑' k : ℕ, r ^ k * (1 : ℝ)) = (1 - r)⁻¹ by
        simpa using tsum_geometric_of_lt_one hr0 hr1]
  rw [hbin_fin, htail_avg, tsum_tail_sq N hr0 hr1]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  rw [show p ⟨0, Nat.zero_lt_succ N⟩ * (Δ ^ 2 * (((0 : ℤ) : ℝ) ^ 2 + 1 / 12)) +
      2 * (Δ ^ 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        (Δ ^ 2 / 12) * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc)) +
      2 * p ⟨N, Nat.lt_succ_self N⟩ * (Δ ^ 2 * tailSqMoment N r +
        (Δ ^ 2 / 12) * (1 - r)⁻¹) = (Δ ^ 2 / 12) * (p ⟨0, Nat.zero_lt_succ N⟩ +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r)) +
        2 * Δ ^ 2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * Δ ^ 2 * tailSqMoment N r by
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      field_simp [h1r]; ring, isNormalizedWeights_iff.mp hp_norm, mul_one]

/-- Closed-form variance of `discreteNoiseMeasure N r p`:
$\mathrm{Var}(Z) = 2 \sum_{i=1}^{N-1} p_i i^2 +
2 p_N \frac{r^2 (N - 1)^2 + N^2 (1 - 2r) + r (2N + 1)}{(1 - r)^3}$. -/
theorem variance_discreteNoiseMeasure {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure N r p) =
      2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  rw [variance_of_integral_eq_zero hcast.aemeasurable
    (integral_id_discreteNoiseMeasure hN hr0 hr1 hp),
    expectedCost_discreteNoiseMeasure hN hr0 hp
      (c := fun i : ℤ ↦ (i : ℝ) ^ 2) (fun i ↦ by push_cast; ring)
      (integrable_pow_discreteNoiseMeasure hN hr0 hr1 hp 2)]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, Int.cast_natCast, tsum_tail_sq N hr0 hr1]

/-- Non-vacuity witness: for $N = 1$, $r = 1/2$, $\Delta = 1$, and strictly positive weights
$p_0 = 1/3$, $p_1 = 1/6$, both `continuousNoiseMeasure` and `discreteNoiseMeasure` are normalized
symmetric probability measures with exact variances $49/12$ and $4$. -/
lemma exists_normalized_pos_variance_witness :
    ∃ p : Fin 2 → ℝ,
      (∀ j, 0 < p j) ∧
      IsNormalizedWeights 1 (1 / 2) p ∧
      variance (id : ℝ → ℝ) (continuousNoiseMeasure 1 (1 / 2) 1 p) = 49 / 12 ∧
      variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure 1 (1 / 2) p) = 4 := by
  let p : Fin 2 → ℝ := ![1 / 3, 1 / 6]
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_nn : ∀ j : Fin 2, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have hp_norm : IsNormalizedWeights 1 (1 / 2) p := by
    rw [isNormalizedWeights_iff]
    simp [p]
    norm_num
  refine ⟨p, hp_pos, hp_norm, ?_, ?_⟩
  · rw [variance_continuousNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) zero_lt_one
      hp_nn hp_norm, tailSqMoment_def]
    simp [p]
    norm_num
  · rw [variance_discreteNoiseMeasure Nat.one_pos (by norm_num) (by norm_num) hp_nn,
      tailSqMoment_def]
    simp [p]
    norm_num

end CostAndVariance

end Papers.arxiv_2504_14730
