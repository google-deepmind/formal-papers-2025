module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
public import Papers.arxiv_2510_09904.ForwardGrowth

import Mathlib.Data.Nat.Log
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Stability of Transformers under Layer Normalization: Empirical Wasserstein Rates

This module formalizes the finite-sample empirical `L¹` partition discrepancy bounds, nested dyadic
hypercube multiscale partitions on `Matrix (Fin d) (Fin n) ℝ`, and Fournier-Guillin compact-domain
`1`-Wasserstein expectation rates underlying Appendix I (`arXiv:2510.09904v2`):

1. **Partition Cauchy-Schwarz empirical `L¹` bound
   (`integral_abs_empiricalMeasure_sub_le_sqrt`,
   `integral_sum_abs_empiricalMeasure_sub_le_sqrt`)**: expected total `ℓ¹` mass discrepancy of an
   `N`-sample empirical measure across a finite measurable pairwise-disjoint partition is bounded
   by `√(|κ| / N)` under standard Lean axioms.
2. **Dyadic cube multiscale partition and Fournier-Guillin expectation rates (`cubeSet`,
   `CubeSubtype`, `isMultiscalePartition_cubeCell`,
   `exists_integral_wassersteinEDist_empirical_le_of_three_le`,
   `exists_integral_wassersteinEDist_empirical_le_of_mul_eq_one`,
   `exists_integral_wassersteinEDist_empirical_le_of_mul_eq_two`)**: nested dyadic hypercube
   partitions on `Matrix (Fin d) (Fin n) ℝ` and compact-support `W_1` expectation rates
   `O(N ^ (-1 / (n * d)))` for `3 ≤ n * d`, `O(N ^ (-1 / 2))` for `n * d = 1`, and
   `O((1 + log N) * N ^ (-1 / 2))` for `n * d = 2`.

## Main declarations

- `Papers.«arxiv-2510.09904».integral_abs_empiricalMeasure_sub_le_sqrt`,
  `Papers.«arxiv-2510.09904».integral_sum_abs_empiricalMeasure_sub_le_sqrt`.
- `Papers.«arxiv-2510.09904».cubeSet`, `Papers.«arxiv-2510.09904».CubeSubtype`,
  `Papers.«arxiv-2510.09904».dyadicInterval`, `Papers.«arxiv-2510.09904».cubeCellIndex`,
  `Papers.«arxiv-2510.09904».cubeCell`, `Papers.«arxiv-2510.09904».cubeLevelRadius`,
  `Papers.«arxiv-2510.09904».isMultiscalePartition_cubeCell`,
  `Papers.«arxiv-2510.09904».subtype_comap_prob_and_map`,
  `Papers.«arxiv-2510.09904».exists_integral_wassersteinEDist_empirical_le_of_three_le`,
  `Papers.«arxiv-2510.09904».exists_integral_wassersteinEDist_empirical_le_of_mul_eq_one`,
  `Papers.«arxiv-2510.09904».exists_integral_wassersteinEDist_empirical_le_of_mul_eq_two`.

## Source correspondence

- Appendix I (`\label{eq:sample_complexity}`, `main.tex:1336-1340`): compact-domain empirical
  `1`-Wasserstein expectation rates of Fournier and Guillin (2015) across dimensions `3 ≤ n * d`,
  `n * d = 1`, and `n * d = 2`.

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open Function MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

local instance instBorelSpaceMatrixFrobenius (d n : ℕ) :
    @BorelSpace (Matrix (Fin d) (Fin n) ℝ)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  Matrix.instBorelSpaceOfCountableOfSecondCountableTopology (Fin d) (Fin n) ℝ

local instance instPolishSpaceMatrixFrobenius (d n : ℕ) :
    @PolishSpace (Matrix (Fin d) (Fin n) ℝ)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace :=
  inferInstanceAs (PolishSpace (Fin d → Fin n → ℝ))

/-! ### 1. Partition Cauchy-Schwarz Empirical `L¹` Bound -/

section PartitionEmpiricalL1

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : Integrable g P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    ∫ ω, |g ω| ∂P ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let m : ℝ := ∫ ω, |g ω| ∂P
  have hnn : 0 ≤ ∫ ω, (|g ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ ω, (|g ω| - m) ^ 2 = (g ω ^ 2 - 2 * m * |g ω|) + m ^ 2 := fun ω ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hpt] at hnn
  have hsub : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * |g ω|) P :=
    hg2.sub (hg.abs.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _), integral_sub hg2 (hg.abs.const_mul (2 * m)),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hnn
  exact Real.le_sqrt_of_sq_le (by dsimp only [m] at hnn ⊢; linarith)

private lemma empiricalMeasure_real_apply {α : Type*} [MeasurableSpace α]
    {N : ℕ} [NeZero N] {S : Set α} (hS : MeasurableSet S) (x : Fin N → α) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S =
      (N : ℝ)⁻¹ * ∑ j : Fin N, S.indicator (1 : α → ℝ) (x j) := by
  rw [Measure.real_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hS,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun j _ ↦ by by_cases hx : x j ∈ S <;> simp [hx]]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x j ∈ S <;> simp [hx]

private lemma integrable_abs_empiricalMeasure_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S)
    (N : ℕ) [NeZero N] :
    Integrable (fun x : Fin N → α ↦
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S - μ.real S|)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  have hm : Measurable fun x : Fin N → α ↦
      |((N : ℝ)⁻¹ * ∑ j : Fin N, S.indicator (1 : α → ℝ) (x j)) - μ.real S| :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const)
  have hrew : ∀ x : Fin N → α,
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S - μ.real S| =
        |((N : ℝ)⁻¹ * ∑ j : Fin N, S.indicator (1 : α → ℝ) (x j)) - μ.real S| :=
    fun x ↦ by rw [empiricalMeasure_real_apply hS x]
  refine (integrable_const (2 : ℝ)).mono'
    (by simpa only [hrew] using hm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have h1 : 0 ≤ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S :=
    measureReal_nonneg
  have h1' : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S ≤ 1 := by
    simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α))
        (subset_univ S)
  have h2 : 0 ≤ μ.real S := measureReal_nonneg
  have h2' : μ.real S ≤ 1 := by
    simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := μ) (subset_univ S)
  constructor <;> linarith

/-- Expected absolute deviation of the `N`-sample empirical measure of a measurable set `S` from
`μ.real S` under `Measure.pi (fun _ : Fin N ↦ μ)`, bounded by `√(μ.real S / N)`. -/
theorem integral_abs_empiricalMeasure_sub_le_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S)
    (N : ℕ) [NeZero N] :
    ∫ x : Fin N → α,
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S - μ.real S|
      ∂Measure.pi (fun _ : Fin N ↦ μ) ≤ Real.sqrt (μ.real S / N) := by
  let P : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ μ
  let p : ℝ := μ.real S
  let f : α → ℝ := fun y ↦ S.indicator 1 y - p
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa only [p, Measure.real_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := μ) (subset_univ S)
  have hf_meas : Measurable f := (measurable_const.indicator hS).sub measurable_const
  have hf_bd : ∀ y, |f y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · simp only [f, indicator_of_mem hy, Pi.one_apply, abs_le]; constructor <;> linarith
    · simpa only [f, indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hp0] using hp1
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bd y)
  have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_bd y) 2)
  have hind_int : Integrable (S.indicator (1 : α → ℝ)) μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const (hs := measure_ne_top μ S))
  have hf_mean : ∫ y, f y ∂μ = 0 := by
    rw [integral_sub hind_int (integrable_const p), integral_indicator_one hS, integral_const]
    simp [Measure.real_def, p]
  have hf_var_le : ∫ y, f y ^ 2 ∂μ ≤ p := by
    have hpt : ∀ y, f y ^ 2 = (1 - 2 * p) * S.indicator 1 y + p ^ 2 := fun y ↦ by
      by_cases hy : y ∈ S
      · simp [f, hy]; ring
      · simp [f, hy]
    simp_rw [hpt]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hS, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change (1 - 2 * p) * p + p ^ 2 ≤ p; nlinarith [sq_nonneg p]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let g : (Fin N → α) → ℝ := fun x ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, f (x j)
  have hg_eq : ∀ x : Fin N → α,
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real S - μ.real S = g x :=
    fun x ↦ by
      rw [empiricalMeasure_real_apply hS x]
      simp only [g, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, p]
      rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  simp_rw [hg_eq]
  have hg_int : Integrable g P :=
    (integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hf_int).const_mul _
  have hprod_int : ∀ j k : Fin N, Integrable (fun x : Fin N → α ↦ f (x j) * f (x k)) P :=
    fun j k ↦ (integrable_const (1 : ℝ)).mono'
      (((hf_meas.comp (measurable_pi_apply j)).mul
        (hf_meas.comp (measurable_pi_apply k))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using
          mul_le_mul (hf_bd (x j)) (hf_bd (x k)) (abs_nonneg _) zero_le_one)
  have hg_sq_eq : ∀ x : Fin N → α,
      g x ^ 2 = (N : ℝ)⁻¹ ^ 2 * ∑ j : Fin N, ∑ k : Fin N, f (x j) * f (x k) := fun x ↦ by
    dsimp only [g]; rw [mul_pow, sq, sq]; congr 1; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have hg_sq_int : Integrable (fun x : Fin N → α ↦ g x ^ 2) P := by
    simp_rw [hg_sq_eq]
    exact (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k).const_mul _
  have hcross : ∀ j k : Fin N, j ≠ k → ∫ x : Fin N → α, f (x j) * f (x k) ∂P = 0 :=
    fun j k hjk ↦ by
      let h : Fin N → α → ℝ := fun i y ↦ if i = j then f y else if i = k then f y else 1
      have hpt : ∀ x : Fin N → α, f (x j) * f (x k) = ∏ i : Fin N, h i (x i) := fun x ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _
            (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
        have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, h i (x i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp [h, (Finset.mem_erase.1 hi).1,
              (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
        simp [h, hjk.symm, hrest]
      simp_rw [hpt, P, integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hf_mean])
  have hg_var : ∫ x : Fin N → α, g x ^ 2 ∂P ≤ p / N := by
    simp_rw [hg_sq_eq]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k]
    have hsum : ∑ j : Fin N, ∫ x : Fin N → α, ∑ k : Fin N, f (x j) * f (x k) ∂P =
        ∑ _j : Fin N, ∫ y, f y ^ 2 ∂μ := Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
        Finset.sum_eq_single j (fun k _ hkj ↦ hcross j k hkj.symm) (by simp)]
      simp_rw [← sq]
      exact integral_comp_eval (μ := fun _ : Fin N ↦ μ) hf_sq_int.aestronglyMeasurable
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, show (N : ℝ)⁻¹ ^ 2 * N = (N : ℝ)⁻¹ by
        rw [sq, mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one],
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hf_var_le (inv_nonneg.2 hN_pos.le)
  exact (integral_abs_le_sqrt_integral_sq P hg_int hg_sq_int).trans (Real.sqrt_le_sqrt hg_var)

/-- Expected `ℓ¹` mass discrepancy of an `N`-sample empirical measure across a finite measurable
pairwise-disjoint partition `Q : κ → Set α` covering `Set.univ`, bounded by
`√((Fintype.card κ : ℝ) / N)`. -/
theorem integral_sum_abs_empiricalMeasure_sub_le_sqrt {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (μ : Measure α) [IsProbabilityMeasure μ]
    {Q : κ → Set α} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cover : (⋃ i, Q i) = Set.univ)
    (N : ℕ) [NeZero N] :
    ∫ x : Fin N → α,
        ∑ i : κ,
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real (Q i) -
            μ.real (Q i)|
      ∂Measure.pi (fun _ : Fin N ↦ μ) ≤ Real.sqrt ((Fintype.card κ : ℝ) / N) := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_abs_empiricalMeasure_sub μ (hQ_meas i) N]
  have hsum_p : ∑ i : κ, μ.real (Q i) = 1 := by
    simp_rw [Measure.real_def]
    rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (Q i),
      ← measure_biUnion_finset (fun i _ j _ hij ↦ hQ_disj hij) (fun i _ ↦ hQ_meas i)]
    have hunion : (⋃ i ∈ (Finset.univ : Finset κ), Q i) = Set.univ := by simpa using hQ_cover
    rw [hunion, measure_univ, ENNReal.toReal_one]
  calc
    ∑ i : κ, ∫ x : Fin N → α,
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real (Q i) -
          μ.real (Q i)| ∂Measure.pi (fun _ : Fin N ↦ μ)
      ≤ ∑ i : κ, Real.sqrt (μ.real (Q i) / N) :=
        Finset.sum_le_sum fun i _ ↦ integral_abs_empiricalMeasure_sub_le_sqrt μ (hQ_meas i) N
    _ ≤ Real.sqrt ((Fintype.card κ : ℝ) / N) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : κ ↦ (1 : ℝ)) (fun i : κ ↦ Real.sqrt (μ.real (Q i) / N))
      have h1 : ∑ i : κ, 1 * Real.sqrt (μ.real (Q i) / N) =
          ∑ i : κ, Real.sqrt (μ.real (Q i) / N) := by simp
      have h2 : ∑ _i : κ, (1 : ℝ) ^ 2 = (Fintype.card κ : ℝ) := by simp
      have h3 : ∑ i : κ, Real.sqrt (μ.real (Q i) / N) ^ 2 = 1 / (N : ℝ) := by
        have hsq : ∀ i : κ, Real.sqrt (μ.real (Q i) / N) ^ 2 = μ.real (Q i) / N :=
          fun i ↦ Real.sq_sqrt (div_nonneg measureReal_nonneg (Nat.cast_nonneg N))
        simp_rw [hsq, ← Finset.sum_div, hsum_p]
      rw [h1, h2, h3, mul_one_div] at hcs
      exact hcs

end PartitionEmpiricalL1

/-! ### 2. Dyadic Cube Multiscale Partition and Fournier-Guillin Expectation Rates -/

section DyadicCubeRates

/-- Closed `ℓ^∞` hypercube `{X | ∀ r j, |X r j| ≤ R}` in `Matrix (Fin d) (Fin n) ℝ`. -/
def cubeSet (d n : ℕ) (R : ℝ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {X | ∀ r j, |X r j| ≤ R}

lemma cubeSet_def (d n : ℕ) (R : ℝ) : cubeSet d n R = {X | ∀ r j, |X r j| ≤ R} := rfl

@[simp, grind =]
lemma mem_cubeSet_iff {d n : ℕ} {R : ℝ} {X : Matrix (Fin d) (Fin n) ℝ} :
    X ∈ cubeSet d n R ↔ ∀ r j, |X r j| ≤ R := Iff.rfl

/-- Subtype of matrices in `cubeSet d n R`. -/
abbrev CubeSubtype (d n : ℕ) (R : ℝ) : Type := ↥(cubeSet d n R)

/-- `cubeSet d n R` is closed in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem isClosed_cubeSet (d n : ℕ) (R : ℝ) : IsClosed (cubeSet d n R) := by
  have heq : cubeSet d n R =
      ⋂ r : Fin d, ⋂ j : Fin n, (fun X : Matrix (Fin d) (Fin n) ℝ ↦ |X r j|) ⁻¹' Set.Iic R := by
    ext X; simp [cubeSet_def]
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_iInter fun j ↦
    isClosed_Iic.preimage (continuous_abs.comp (continuous_apply_apply r j))

/-- `cubeSet d n R` is compact in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem isCompact_cubeSet (d n : ℕ) (R : ℝ) : IsCompact (cubeSet d n R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cubeSet d n R) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0 * Real.sqrt (n * d), fun X hX ↦ ?_⟩
  have hsq : ‖X‖ ^ 2 ≤ (max R 0 * Real.sqrt (n * d)) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d))]
    calc ∑ r : Fin d, ∑ j : Fin n, X r j ^ 2
        ≤ ∑ _r : Fin d, ∑ _j : Fin n, max R 0 ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have habs : |X r j| ≤ max R 0 := (hX r j).trans (le_max_left R 0)
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = max R 0 ^ 2 * ((n : ℝ) * (d : ℝ)) := by simp; ring
  exact le_of_sq_le_sq hsq (mul_nonneg (le_max_right R 0) (Real.sqrt_nonneg _))

private noncomputable def dyadicEndpt (R : ℝ) (k m : ℕ) : ℝ :=
  -R + (m : ℝ) * (2 * R / (2 : ℝ) ^ k)

private lemma dyadicEndpt_zero (R : ℝ) (k : ℕ) : dyadicEndpt R k 0 = -R := by simp [dyadicEndpt]

private lemma dyadicEndpt_pow_two (R : ℝ) (k : ℕ) : dyadicEndpt R k (2 ^ k) = R := by
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  simp only [dyadicEndpt, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ h2k]; ring

private lemma dyadicEndpt_mono {R : ℝ} (hR : 0 ≤ R) (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    dyadicEndpt R k m₁ ≤ dyadicEndpt R k m₂ := by
  dsimp only [dyadicEndpt]
  have hstep : 0 ≤ 2 * R / (2 : ℝ) ^ k := by positivity
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  linarith [mul_le_mul_of_nonneg_right hmR hstep]

private lemma dyadicEndpt_succ_two_mul (R : ℝ) (k m : ℕ) :
    dyadicEndpt R (k + 1) (2 * m) = dyadicEndpt R k m := by
  dsimp only [dyadicEndpt]; push_cast; rw [pow_succ']; ring

/-- The `t`-th dyadic subinterval of `[-R, R]` at scale `k`, half-open on `[endpt t, endpt (t+1))`
for `t.val + 1 < 2 ^ k` and closed `[endpt t, R]` on the rightmost bin `t.val + 1 = 2 ^ k`. -/
noncomputable def dyadicInterval (R : ℝ) (k : ℕ) (t : Fin (2 ^ k)) : Set ℝ :=
  if t.val + 1 < 2 ^ k then
    Set.Ico (-R + (t.val : ℝ) * (2 * R / (2 : ℝ) ^ k))
      (-R + ((t.val + 1 : ℕ) : ℝ) * (2 * R / (2 : ℝ) ^ k))
  else
    Set.Icc (-R + (t.val : ℝ) * (2 * R / (2 : ℝ) ^ k)) R

lemma dyadicInterval_def (R : ℝ) (k : ℕ) (t : Fin (2 ^ k)) :
    dyadicInterval R k t =
      if t.val + 1 < 2 ^ k then
        Set.Ico (-R + (t.val : ℝ) * (2 * R / (2 : ℝ) ^ k))
          (-R + ((t.val + 1 : ℕ) : ℝ) * (2 * R / (2 : ℝ) ^ k))
      else
        Set.Icc (-R + (t.val : ℝ) * (2 * R / (2 : ℝ) ^ k)) R := rfl

private lemma dyadicInterval_eq_endpt (R : ℝ) (k : ℕ) (t : Fin (2 ^ k)) :
    dyadicInterval R k t =
      if t.val + 1 < 2 ^ k then Set.Ico (dyadicEndpt R k t.val) (dyadicEndpt R k (t.val + 1))
      else Set.Icc (dyadicEndpt R k t.val) R := rfl

private lemma measurableSet_dyadicInterval (R : ℝ) (k : ℕ) (t : Fin (2 ^ k)) :
    MeasurableSet (dyadicInterval R k t) := by
  rw [dyadicInterval_eq_endpt]; split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private lemma mem_dyadicInterval_bounds {R : ℝ} (k : ℕ) (t : Fin (2 ^ k)) {x : ℝ}
    (hx : x ∈ dyadicInterval R k t) :
    dyadicEndpt R k t.val ≤ x ∧ x ≤ dyadicEndpt R k (t.val + 1) := by
  rw [dyadicInterval_eq_endpt] at hx; split_ifs at hx with hlt
  · exact ⟨hx.1, hx.2.le⟩
  · have hlast : t.val + 1 = 2 ^ k := by omega
    rwa [hlast, dyadicEndpt_pow_two]

private lemma pairwise_disjoint_dyadicInterval {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    Pairwise (Disjoint on dyadicInterval R k) := by
  intro t₁ t₂ hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  change Disjoint (dyadicInterval R k t₁) (dyadicInterval R k t₂)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have h12 : t₁.val + 1 ≤ t₂.val := hlt
  have h1_lt : t₁.val + 1 < 2 ^ k := h12.trans_lt t₂.isLt
  rw [dyadicInterval_eq_endpt, ite_eq_left_iff.mpr fun h ↦ absurd h1_lt h] at hx₁
  linarith [hx₁.2, (mem_dyadicInterval_bounds k t₂ hx₂).1, dyadicEndpt_mono hR k h12]

private lemma iUnion_dyadicInterval_eq_Icc {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (⋃ t : Fin (2 ^ k), dyadicInterval R k t) = Set.Icc (-R) R := by
  classical
  ext x; simp only [mem_iUnion, mem_Icc]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨hxL, hxU⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := mem_dyadicInterval_bounds k t ht
    exact ⟨(dyadicEndpt_zero R k).symm.le.trans ((dyadicEndpt_mono hR k (Nat.zero_le _)).trans h1),
      h2.trans ((dyadicEndpt_mono hR k t.isLt).trans (dyadicEndpt_pow_two R k).le)⟩
  · let upperOk : Fin (2 ^ k) → Prop := fun t ↦
      if t.val + 1 < 2 ^ k then x < dyadicEndpt R k (t.val + 1) else x ≤ R
    let S : Finset (Fin (2 ^ k)) := Finset.univ.filter upperOk
    let tLast : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (pow_pos zero_lt_two k) zero_lt_one⟩
    have hS_ne : S.Nonempty := by
      refine ⟨tLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hnot : ¬ (tLast.val + 1 < 2 ^ k) := by dsimp [tLast]; omega
      dsimp only [upperOk]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; exact hxU
    let t₀ : Fin (2 ^ k) := S.min' hS_ne
    have ht₀_up : upperOk t₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have ht₀_low : dyadicEndpt R k t₀.val ≤ x := by
      rcases Nat.eq_zero_or_pos t₀.val with h0 | hpos
      · rw [h0, dyadicEndpt_zero]; exact hxL
      · let t' : Fin (2 ^ k) := ⟨t₀.val - 1, by omega⟩
        have ht'_lt : t' < t₀ := by change t₀.val - 1 < t₀.val; omega
        have ht'_notUp : ¬ upperOk t' := fun hu ↦
          (Finset.min'_le S t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)).not_gt ht'_lt
        have ht'_succ : t'.val + 1 = t₀.val := by dsimp [t']; omega
        dsimp only [upperOk] at ht'_notUp
        rw [ht'_succ, ite_eq_left_iff.mpr fun h ↦ absurd t₀.isLt h] at ht'_notUp
        exact le_of_not_gt ht'_notUp
    refine ⟨t₀, ?_⟩
    rw [dyadicInterval_eq_endpt]; dsimp only [upperOk] at ht₀_up
    split_ifs at ht₀_up ⊢ <;> exact ⟨ht₀_low, ht₀_up⟩

private lemma div_two_lt_pow {k : ℕ} (t : Fin (2 ^ (k + 1))) : t.val / 2 < 2 ^ k := by
  let tv : ℕ := t.val
  have ht : tv < 2 ^ (k + 1) := t.isLt
  rw [pow_succ] at ht
  change tv / 2 < 2 ^ k
  omega

private lemma dyadicInterval_subset_parent {R : ℝ} (hR : 0 ≤ R) (k : ℕ)
    (t : Fin (2 ^ (k + 1))) :
    dyadicInterval R (k + 1) t ⊆ dyadicInterval R k ⟨t.val / 2, div_two_lt_pow t⟩ := by
  let tv : ℕ := t.val
  have htv : tv < 2 ^ k * 2 := by rw [← pow_succ]; exact t.isLt
  let p : Fin (2 ^ k) := ⟨tv / 2, div_two_lt_pow t⟩
  have hpv : p.val = tv / 2 := rfl
  intro x hx
  obtain ⟨hlow, hhigh⟩ := mem_dyadicInterval_bounds (k + 1) t hx
  have hp_low : dyadicEndpt R k p.val ≤ x := by
    rw [← dyadicEndpt_succ_two_mul]
    exact (dyadicEndpt_mono hR (k + 1) (by rw [hpv]; change 2 * (tv / 2) ≤ tv; omega)).trans hlow
  rw [dyadicInterval_eq_endpt]; split_ifs with hplt
  · rw [hpv] at hplt
    have ht_lt : t.val + 1 < 2 ^ (k + 1) := by
      change tv + 1 < 2 ^ (k + 1); rw [pow_succ]; omega
    rw [dyadicInterval_eq_endpt, ite_eq_left_iff.mpr fun h ↦ absurd ht_lt h] at hx
    refine ⟨hp_low, hx.2.trans_le ?_⟩
    rw [hpv, ← dyadicEndpt_succ_two_mul R k (tv / 2 + 1)]
    exact dyadicEndpt_mono hR (k + 1) (by change tv + 1 ≤ 2 * (tv / 2 + 1); omega)
  · exact ⟨hp_low, hhigh.trans ((dyadicEndpt_mono hR (k + 1) t.isLt).trans
      (dyadicEndpt_pow_two R (k + 1)).le)⟩

/-- Index type `(Fin d × Fin n) → Fin (2 ^ k)` of dyadic hypercube cells at level `k`. -/
abbrev cubeCellIndex (d n k : ℕ) : Type := (Fin d × Fin n) → Fin (2 ^ k)

/-- Dyadic hypercube cell in `CubeSubtype d n R` at level `k` and multi-index `idx`. -/
noncomputable def cubeCell (d n : ℕ) (R : ℝ) (k : ℕ) (idx : cubeCellIndex d n k) :
    Set (CubeSubtype d n R) :=
  {X | ∀ pos : Fin d × Fin n, X.1 pos.1 pos.2 ∈ dyadicInterval R k (idx pos)}

lemma cubeCell_def (d n : ℕ) (R : ℝ) (k : ℕ) (idx : cubeCellIndex d n k) :
    cubeCell d n R k idx =
      {X | ∀ pos : Fin d × Fin n, X.1 pos.1 pos.2 ∈ dyadicInterval R k (idx pos)} := rfl

@[simp, grind =]
lemma mem_cubeCell_iff {d n : ℕ} {R : ℝ} {k : ℕ} {idx : cubeCellIndex d n k}
    {X : CubeSubtype d n R} :
    X ∈ cubeCell d n R k idx ↔
      ∀ pos : Fin d × Fin n, X.1 pos.1 pos.2 ∈ dyadicInterval R k (idx pos) := Iff.rfl

/-- Frobenius diameter upper bound `2 * R * √(n * d) / 2 ^ k` for dyadic cube cells at level `k`. -/
noncomputable def cubeLevelRadius (d n : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  2 * R * Real.sqrt (n * d) / (2 : ℝ) ^ k

lemma cubeLevelRadius_def (d n : ℕ) (R : ℝ) (k : ℕ) :
    cubeLevelRadius d n R k = 2 * R * Real.sqrt (n * d) / (2 : ℝ) ^ k := rfl

@[simp, grind =]
lemma cubeLevelRadius_zero (d n : ℕ) (R : ℝ) :
    cubeLevelRadius d n R 0 = 2 * R * Real.sqrt (n * d) := by simp [cubeLevelRadius_def]

/-- For every `0 ≤ R` and depth `kStar : ℕ`, `cubeCell d n R` forms a
`MeasureTheory.IsMultiscalePartition` of `CubeSubtype d n R` with radii
`cubeLevelRadius d n R`. -/
theorem isMultiscalePartition_cubeCell (d n : ℕ) {R : ℝ} (hR : 0 ≤ R) (kStar : ℕ) :
    MeasureTheory.IsMultiscalePartition kStar (cubeCellIndex d n) (cubeCell d n R)
      (cubeLevelRadius d n R) where
  measurable_cell k _ idx := by
    have heq : cubeCell d n R k idx =
        ⋂ pos : Fin d × Fin n,
          (fun X : CubeSubtype d n R ↦ X.1 pos.1 pos.2) ⁻¹' dyadicInterval R k (idx pos) := by
      ext X; simp
    rw [heq]
    exact MeasurableSet.iInter fun pos ↦ (measurableSet_dyadicInterval R k (idx pos)).preimage
      (Matrix.measurable_apply.comp measurable_subtype_coe)
  pairwise_disjoint k _ idx₁ idx₂ hne := by
    obtain ⟨pos, hpos⟩ : ∃ pos : Fin d × Fin n, idx₁ pos ≠ idx₂ pos := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    change Disjoint (cubeCell d n R k idx₁) (cubeCell d n R k idx₂)
    rw [Set.disjoint_left]; intro X h₁ h₂
    exact (pairwise_disjoint_dyadicInterval hR k hpos).le_bot ⟨h₁ pos, h₂ pos⟩
  iUnion_eq_univ k _ := by
    classical
    ext X; simp only [mem_iUnion, mem_cubeCell_iff, mem_univ, iff_true]
    have hex : ∀ pos : Fin d × Fin n,
        ∃ t : Fin (2 ^ k), X.1 pos.1 pos.2 ∈ dyadicInterval R k t := fun pos ↦ by
      have hmem : X.1 pos.1 pos.2 ∈ Set.Icc (-R) R := abs_le.mp (X.2 pos.1 pos.2)
      rw [← iUnion_dyadicInterval_eq_Icc hR k] at hmem; exact mem_iUnion.mp hmem
    exact ⟨fun pos ↦ (hex pos).choose, fun pos ↦ (hex pos).choose_spec⟩
  level_zero_unique := by
    change Nonempty (Unique ((Fin d × Fin n) → Fin 1)); exact ⟨inferInstance⟩
  r_nonneg k _ := by rw [cubeLevelRadius_def]; positivity
  diam_le k _ idx := by
    refine Metric.ediam_le fun X hX Y hY ↦ ?_
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    change ‖X.1 - Y.1‖ ≤ cubeLevelRadius d n R k
    have hr_nn : 0 ≤ cubeLevelRadius d n R k := by rw [cubeLevelRadius_def]; positivity
    have hsq : ‖X.1 - Y.1‖ ^ 2 ≤ cubeLevelRadius d n R k ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, cubeLevelRadius_def, div_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d))]
      calc ∑ r : Fin d, ∑ j : Fin n, (X.1 - Y.1) r j ^ 2
          ≤ ∑ _r : Fin d, ∑ _j : Fin n, (2 * R / (2 : ℝ) ^ k) ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ by
              obtain ⟨hxL, hxU⟩ := mem_dyadicInterval_bounds k (idx (r, j)) (hX (r, j))
              obtain ⟨hyL, hyU⟩ := mem_dyadicInterval_bounds k (idx (r, j)) (hY (r, j))
              have hwidth : dyadicEndpt R k ((idx (r, j)).val + 1) -
                  dyadicEndpt R k (idx (r, j)).val = 2 * R / (2 : ℝ) ^ k := by
                dsimp only [dyadicEndpt]; push_cast; ring
              have habs : |X.1 r j - Y.1 r j| ≤ 2 * R / (2 : ℝ) ^ k :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              rw [Matrix.sub_apply]
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (2 * R) ^ 2 * ((n : ℝ) * (d : ℝ)) / ((2 : ℝ) ^ k) ^ 2 := by simp; ring
    exact le_of_sq_le_sq hsq hr_nn
  nested k _ idx j := by
    let pIdx : cubeCellIndex d n k := fun pos ↦ ⟨(idx pos).val / 2, div_two_lt_pow (idx pos)⟩
    have hsub : cubeCell d n R (k + 1) idx ⊆ cubeCell d n R k pIdx :=
      fun X hX pos ↦ dyadicInterval_subset_parent hR k (idx pos) (hX pos)
    by_cases hj : pIdx = j
    · exact Or.inl (hj ▸ hsub)
    · have hdisj : Disjoint (cubeCell d n R k pIdx) (cubeCell d n R k j) := by
        obtain ⟨pos, hpos⟩ : ∃ pos : Fin d × Fin n, pIdx pos ≠ j pos := by
          by_contra hall; push Not at hall; exact hj (funext hall)
        rw [Set.disjoint_left]; intro X h₁ h₂
        exact (pairwise_disjoint_dyadicInterval hR k hpos).le_bot ⟨h₁ pos, h₂ pos⟩
      exact Or.inr (hdisj.mono_left hsub)

/-- Lifting a probability measure `μ` supported on a measurable set `s` (`μ sᶜ = 0`) to `↥s` via
`Measure.comap Subtype.val μ` yields a probability measure pushing forward back to `μ`. -/
theorem subtype_comap_prob_and_map {α : Type*} [MeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) (μ : Measure α) [IsProbabilityMeasure μ]
    (hμ : μ sᶜ = 0) :
    IsProbabilityMeasure (Measure.comap (Subtype.val : ↥s → α) μ) ∧
      (Measure.comap (Subtype.val : ↥s → α) μ).map (Subtype.val : ↥s → α) = μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ s := by rw [ae_iff]; exact hμ
  refine ⟨⟨?_⟩, by rw [map_comap_subtype_coe hs μ, Measure.restrict_eq_self_of_ae_mem hae]⟩
  rw [comap_subtype_coe_apply hs μ Set.univ, Subtype.coe_image_univ,
    ← Measure.restrict_apply_univ s, Measure.restrict_eq_self_of_ae_mem hae, measure_univ]

private lemma integral_wassersteinEDist_cubeSet_le_multiscale {d n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ (cubeSet d n R)ᶜ = 0) (kStar : ℕ) (N : ℕ) [NeZero N] :
    ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
      ∂Measure.pi (fun _ : Fin N ↦ μ) ≤
      2 * R * Real.sqrt (n * d) / (2 : ℝ) ^ kStar +
        (2 * R * Real.sqrt (n * d) / Real.sqrt N) *
          ∑ k ∈ Finset.Icc 1 kStar, (Real.sqrt ((2 : ℝ) ^ (n * d)) / 2) ^ k := by
  let S : Set (Matrix (Fin d) (Fin n) ℝ) := cubeSet d n R
  have hS_meas : MeasurableSet S := (isClosed_cubeSet d n R).measurableSet
  obtain ⟨hμS_prob, hμS_map⟩ := subtype_comap_prob_and_map hS_meas μ hμ
  let μS : Measure ↥S := Measure.comap Subtype.val μ
  let PS : Measure (Fin N → ↥S) := Measure.pi fun _ : Fin N ↦ μS
  let P : Measure (Fin N → Matrix (Fin d) (Fin n) ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let emb : (Fin N → ↥S) → (Fin N → Matrix (Fin d) (Fin n) ℝ) := fun x j ↦ (x j : _)
  have hemb_meas : Measurable emb :=
    measurable_pi_iff.mpr fun j ↦ measurable_subtype_coe.comp (measurable_pi_apply j)
  have hP_map : PS.map emb = P := by
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin N ↦ μS)
      (f := fun _ : Fin N ↦ (Subtype.val : ↥S → Matrix (Fin d) (Fin n) ℝ))
      (fun _ ↦ measurable_subtype_coe.aemeasurable)
    dsimp only [μS] at hpi
    simp_rw [hμS_map] at hpi
    exact hpi
  have hW_eq : ∀ x : Fin N → ↥S,
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _)).toReal =
        (TauCeti.wassersteinEDist 1 μS
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S)).toReal := fun x ↦ by
    have hemp_map :
        ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S).map Subtype.val) =
          (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _) := by
      rw [← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype measurable_subtype_coe x]; rfl
    rw [← hμS_map, ← hemp_map,
      TauCeti.wassersteinEDist_map_eq (MeasurableEmbedding.subtype_coe hS_meas)
        (Isometry.of_dist_eq fun _ _ ↦ rfl)]
  have hP_part := isMultiscalePartition_cubeCell d n hR kStar
  have hP0 := isMultiscalePartition_cubeCell d n hR 0
  have hpt_bd0 : ∀ x : Fin N → ↥S,
      (TauCeti.wassersteinEDist 1 μS
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S)).toReal ≤
        2 * R * Real.sqrt (n * d) := fun x ↦ by
    have h0 := MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition
      (X := ↥S) measurable_edist zero_lt_one (by rw [measure_univ, measure_univ]) hP0
      (μ := μS) (ν := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S))
    simpa [cubeLevelRadius_zero] using h0
  have hW_meas_E : Measurable fun y : Fin N → Matrix (Fin d) (Fin n) ℝ ↦
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal :=
    MeasureTheory.measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ
  have hint_S : Integrable (fun x : Fin N → ↥S ↦
      (TauCeti.wassersteinEDist 1 μS
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S)).toReal) PS := by
    refine (integrable_const (2 * R * Real.sqrt (n * d))).mono'
      (by simpa only [Function.comp_def, ← hW_eq] using
        (hW_meas_E.comp hemb_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt_bd0 x
  have hint_eq : ∫ y : Fin N → Matrix (Fin d) (Fin n) ℝ,
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal ∂P =
      ∫ x : Fin N → ↥S,
        (TauCeti.wassersteinEDist 1 μS
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S)).toReal ∂PS := by
    rw [← hP_map, integral_map hemb_meas.aemeasurable hW_meas_E.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hW_eq)
  rw [hint_eq]
  have hpt : ∀ x : Fin N → ↥S,
      (TauCeti.wassersteinEDist 1 μS
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S)).toReal ≤
        cubeLevelRadius d n R kStar +
          2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, cubeLevelRadius d n R (k - 1) *
            ∑ i : cubeCellIndex d n k,
              |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S).real
                (cubeCell d n R k i) - μS.real (cubeCell d n R k i)| := fun x ↦ by
    have hm := MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition
      (X := ↥S) measurable_edist zero_lt_one (by rw [measure_univ, measure_univ]) hP_part
      (μ := μS) (ν := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S))
    simp only [ENNReal.ofReal_one, Real.rpow_one, measure_univ, ENNReal.toReal_one,
      mul_one, ← Measure.real_def] at hm
    refine hm.trans_eq ?_; congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  have hsum_int : ∀ k ∈ Finset.Icc 1 kStar,
      Integrable (fun x : Fin N → ↥S ↦
        cubeLevelRadius d n R (k - 1) *
          ∑ i : cubeCellIndex d n k,
            |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S).real
              (cubeCell d n R k i) - μS.real (cubeCell d n R k i)|) PS :=
    fun k hk ↦ (integrable_finsetSum _ fun i _ ↦
      integrable_abs_empiricalMeasure_sub μS
        (hP_part.measurable_cell k (Finset.mem_Icc.mp hk).2 i) N).const_mul _
  have hrhs_int : Integrable (fun x : Fin N → ↥S ↦
      cubeLevelRadius d n R kStar +
        2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, cubeLevelRadius d n R (k - 1) *
          ∑ i : cubeCellIndex d n k,
            |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S).real
              (cubeCell d n R k i) - μS.real (cubeCell d n R k i)|) PS :=
    (integrable_const _).add ((integrable_finsetSum _ hsum_int).const_mul _)
  calc
    ∫ x : Fin N → ↥S,
        (TauCeti.wassersteinEDist 1 μS
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S)).toReal ∂PS
      ≤ ∫ x : Fin N → ↥S,
          (cubeLevelRadius d n R kStar +
            2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, cubeLevelRadius d n R (k - 1) *
              ∑ i : cubeCellIndex d n k,
                |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S).real
                  (cubeCell d n R k i) - μS.real (cubeCell d n R k i)|) ∂PS :=
        integral_mono hint_S hrhs_int hpt
    _ = cubeLevelRadius d n R kStar +
          2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, cubeLevelRadius d n R (k - 1) *
            ∫ x : Fin N → ↥S,
              ∑ i : cubeCellIndex d n k,
                |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥S).real
                  (cubeCell d n R k i) - μS.real (cubeCell d n R k i)| ∂PS := by
        rw [integral_add (integrable_const _) ((integrable_finsetSum _ hsum_int).const_mul _),
          integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul, integral_finsetSum _ hsum_int]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ ≤ cubeLevelRadius d n R kStar +
          2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, cubeLevelRadius d n R (k - 1) *
            Real.sqrt ((Fintype.card (cubeCellIndex d n k) : ℝ) / N) := by
        gcongr with k hk
        · exact hP_part.r_nonneg (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega)
        · exact integral_sum_abs_empiricalMeasure_sub_le_sqrt μS
            (hP_part.measurable_cell k (Finset.mem_Icc.mp hk).2)
            (hP_part.pairwise_disjoint k (Finset.mem_Icc.mp hk).2)
            (hP_part.iUnion_eq_univ k (Finset.mem_Icc.mp hk).2) N
    _ = 2 * R * Real.sqrt (n * d) / (2 : ℝ) ^ kStar +
          (2 * R * Real.sqrt (n * d) / Real.sqrt N) *
            ∑ k ∈ Finset.Icc 1 kStar, (Real.sqrt ((2 : ℝ) ^ (n * d)) / 2) ^ k := by
        rw [cubeLevelRadius_def, Finset.mul_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hcard : (Fintype.card (cubeCellIndex d n k) : ℝ) = ((2 : ℝ) ^ (n * d)) ^ k := by
          simp only [cubeCellIndex, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
          push_cast; rw [← pow_mul, ← pow_mul, mul_comm d n, mul_comm k (n * d)]
        have hk_pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1]
          rw [pow_succ']
        have hsqrt_pow : Real.sqrt (((2 : ℝ) ^ (n * d)) ^ k) =
            (Real.sqrt ((2 : ℝ) ^ (n * d))) ^ k := by
          have hall : ∀ m : ℕ, Real.sqrt (((2 : ℝ) ^ (n * d)) ^ m) =
              (Real.sqrt ((2 : ℝ) ^ (n * d))) ^ m := fun m ↦ by
            induction m with
            | zero => simp
            | succ m' ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
          exact hall k
        rw [cubeLevelRadius_def, hcard, Real.sqrt_div (by positivity), hsqrt_pow, div_pow, hk_pow]
        ring

private lemma compact_subset_cubeSet {d n : ℕ} {Ω : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hΩ : IsCompact Ω) {μ : Measure (Matrix (Fin d) (Fin n) ℝ)} (hμ : μ Ωᶜ = 0) :
    ∃ R : ℝ, 1 ≤ R ∧ μ (cubeSet d n R)ᶜ = 0 := by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Matrix (Fin d) (Fin n) ℝ)
  refine ⟨max R₀ 1, le_max_right R₀ 1, measure_mono_null (compl_subset_compl.mpr ?_) hμ⟩
  intro X hX r j
  have hb := Metric.mem_closedBall.mp (hR₀ hX)
  rw [dist_zero_right] at hb
  have hentry : |X r j| ≤ ‖X‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm X r j
  exact hentry.trans (hb.trans (le_max_left R₀ 1))

/-- **Fournier-Guillin compact-domain `W_1` expectation rate (`3 ≤ n * d`)**: for any probability
measure `μ` on `Matrix (Fin d) (Fin n) ℝ` supported on a compact set `Ω` (`μ Ωᶜ = 0`) in dimension
`3 ≤ n * d`, there exists `C_bar > 0` such that `E[W_1(μ, μ̂_N)] ≤ C_bar * N ^ (-1 / (n * d))` for
every sample size `N ≥ 1`. -/
theorem exists_integral_wassersteinEDist_empirical_le_of_three_le {d n : ℕ} (hnd : 3 ≤ n * d)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N],
      ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
        ∂Measure.pi (fun _ : Fin N ↦ μ) ≤
        C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) := by
  obtain ⟨R, hR1, hμ_cube⟩ := compact_subset_cubeSet hΩ hμ
  let m : ℕ := n * d
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let q : ℝ := Real.sqrt ((2 : ℝ) ^ m) / 2
  have hq_gt_one : 1 < q := by
    dsimp only [q]
    have h8 : (4 : ℝ) < (2 : ℝ) ^ m :=
      (by norm_num : (4 : ℝ) < (2 : ℝ) ^ 3).trans_le (pow_le_pow_right₀ (by norm_num) hnd)
    have hsqrt : (2 : ℝ) < Real.sqrt ((2 : ℝ) ^ m) := calc
      (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ < Real.sqrt ((2 : ℝ) ^ m) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt_one
  let D0 : ℝ := 2 * R * Real.sqrt (n * d)
  have hD0_pos : 0 < D0 := by
    dsimp only [D0]
    have hndR : (0 : ℝ) < (n : ℝ) * (d : ℝ) := by exact_mod_cast hm_pos
    positivity
  let C_bar : ℝ := D0 * (2 + q / (q - 1))
  refine ⟨C_bar, by positivity, fun N _ ↦ ?_⟩
  let kStar : ℕ := Nat.log (2 ^ m) N
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hbase_gt : 1 < 2 ^ m :=
    (by decide : 1 < 2 ^ 3).trans_le (Nat.pow_le_pow_right zero_lt_two hnd)
  have hpow_le_N : ((2 : ℝ) ^ kStar) ^ m ≤ (N : ℝ) := by
    have hnat : (2 ^ kStar) ^ m ≤ N := by
      have hlog := Nat.pow_log_le_self (2 ^ m) hN_ne
      rwa [pow_right_comm 2 m kStar] at hlog
    exact_mod_cast hnat
  have hN_le_pow : (N : ℝ) ≤ (2 * (2 : ℝ) ^ kStar) ^ m := by
    have hnat : N ≤ (2 * 2 ^ kStar) ^ m := calc
      N ≤ (2 ^ m) ^ (kStar + 1) := (Nat.lt_pow_succ_log_self hbase_gt N).le
      _ = 2 ^ m * (2 ^ m) ^ kStar := pow_succ' _ _
      _ = 2 ^ m * (2 ^ kStar) ^ m := by rw [pow_right_comm 2 m kStar]
      _ = (2 * 2 ^ kStar) ^ m := (mul_pow 2 (2 ^ kStar) m).symm
    exact_mod_cast hnat
  have h2k_le : (2 : ℝ) ^ kStar ≤ (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) hpow_le_N (div_nonneg zero_le_one hmR_pos.le)
    rwa [← Real.rpow_natCast ((2 : ℝ) ^ kStar) m,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hmR_pos.ne', Real.rpow_one] at hr
  have hN_rpow_le : (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 * (2 : ℝ) ^ kStar := by
    have hr := Real.rpow_le_rpow hN_pos.le hN_le_pow (div_nonneg zero_le_one hmR_pos.le)
    rwa [← Real.rpow_natCast (2 * (2 : ℝ) ^ kStar) m,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hmR_pos.ne', Real.rpow_one] at hr
  have hinv_2k : 1 / (2 : ℝ) ^ kStar ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
    have hrpos : 0 < (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hN_pos _
    rw [neg_div, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) hrpos).mpr (by linarith)
  have hgeom : ∑ k ∈ Finset.Icc 1 kStar, q ^ k ≤ (q / (q - 1)) * q ^ kStar := by
    have htel : (q - 1) * ∑ k ∈ Finset.Icc 1 kStar, q ^ k ≤ q * q ^ kStar := by
      induction kStar with
      | zero => simp; linarith
      | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add]
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp; nlinarith
          · calc (q - 1) * ∑ j ∈ Finset.Icc 1 k, q ^ j + (q - 1) * q ^ (k + 1)
                ≤ q * q ^ k + (q - 1) * q ^ (k + 1) := add_le_add ih le_rfl
              _ = q * q ^ (k + 1) := by rw [pow_succ]; ring
    exact ((le_div_iff₀ hq_sub_pos).mpr
      (by simpa only [div_mul_eq_mul_div, mul_comm (q - 1)] using htel)).trans_eq (by ring)
  have hq_div_sqrt : q ^ kStar / Real.sqrt N ≤ (N : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
    have hq_sq : q ^ 2 = (2 : ℝ) ^ (m - 2) := by
      dsimp only [q]; rw [div_pow, Real.sq_sqrt (by positivity)]
      have hm2 : m = (m - 2) + 2 := by omega
      conv_lhs => rw [hm2, pow_add]
      norm_num
    have hsq_lhs : (q ^ kStar / Real.sqrt N) ^ 2 = ((2 : ℝ) ^ kStar) ^ (m - 2) / (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt hN_pos.le, ← pow_mul, mul_comm kStar 2, pow_mul, hq_sq,
        ← pow_mul, mul_comm (m - 2) kStar, pow_mul]
    have hsq_le : ((2 : ℝ) ^ kStar) ^ (m - 2) / (N : ℝ) ≤
        ((N : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) ^ 2 := by
      calc ((2 : ℝ) ^ kStar) ^ (m - 2) / (N : ℝ)
          ≤ ((N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ (m - 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2k_le _) hN_pos.le
        _ = (N : ℝ) ^ (((m - 2 : ℕ) : ℝ) / (m : ℝ)) * (N : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_natCast _ (m - 2), ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div,
              div_eq_mul_inv, Real.rpow_neg_one]
        _ = ((N : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) ^ 2 := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
            congr 1; rw [Nat.cast_sub (by omega)]; field_simp [hmR_pos.ne']; ring
    exact le_of_sq_le_sq (hsq_lhs ▸ hsq_le) (Real.rpow_nonneg hN_pos.le _)
  have hmult := integral_wassersteinEDist_cubeSet_le_multiscale (zero_le_one.trans hR1)
    μ hμ_cube kStar N
  calc
    ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
      ∂Measure.pi (fun _ : Fin N ↦ μ)
      ≤ D0 * (1 / (2 : ℝ) ^ kStar) + (D0 / Real.sqrt N) * ∑ k ∈ Finset.Icc 1 kStar, q ^ k := by
        simpa only [D0, q, m, mul_one_div] using hmult
    _ ≤ D0 * (2 * (N : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) +
          D0 * ((q / (q - 1)) * (q ^ kStar / Real.sqrt N)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hinv_2k hD0_pos.le) ?_
        calc (D0 / Real.sqrt N) * ∑ k ∈ Finset.Icc 1 kStar, q ^ k
            ≤ (D0 / Real.sqrt N) * ((q / (q - 1)) * q ^ kStar) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = D0 * ((q / (q - 1)) * (q ^ kStar / Real.sqrt N)) := by ring
    _ ≤ D0 * (2 * (N : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) +
          D0 * ((q / (q - 1)) * (N : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) := by gcongr
    _ = C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) := by
        dsimp only [C_bar, m]; rw [Nat.cast_mul n d]; ring

/-- **Companion compact-domain `W_1` expectation rate (`n * d = 1`)**: when `n * d = 1` and `μ` is
supported on a compact set `Ω` (`μ Ωᶜ = 0`), there exists `C_bar > 0` such that
`E[W_1(μ, μ̂_N)] ≤ C_bar * N ^ (-1 / 2)` for every `N ≥ 1`. -/
theorem exists_integral_wassersteinEDist_empirical_le_of_mul_eq_one {d n : ℕ} (hnd : n * d = 1)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N],
      ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
        ∂Measure.pi (fun _ : Fin N ↦ μ) ≤
        C_bar * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨R, hR1, hμ_cube⟩ := compact_subset_cubeSet hΩ hμ
  let q : ℝ := Real.sqrt 2 / 2
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    have hsqrt2 : Real.sqrt 2 < 2 := calc
      Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
    linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  let D0 : ℝ := 2 * R * Real.sqrt (n * d)
  have hD0_pos : 0 < D0 := by
    dsimp only [D0]; have h1 : (n : ℝ) * (d : ℝ) = 1 := by exact_mod_cast hnd
    rw [h1, Real.sqrt_one, mul_one]; positivity
  let C_bar : ℝ := D0 * (1 + 1 / (1 - q))
  refine ⟨C_bar, by positivity, fun N _ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hgeom : ∑ k ∈ Finset.Icc 1 N, q ^ k ≤ 1 / (1 - q) := by
    have htel : ∀ K : ℕ, (1 - q) * ∑ k ∈ Finset.Icc 1 K, q ^ k ≤ 1 := by
      have heq : ∀ K : ℕ, (1 - q) * ∑ k ∈ Finset.Icc 1 K, q ^ k =
          if K = 0 then 0 else q - q ^ (K + 1) := fun K ↦ by
        induction K with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add]
            rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · simp; ring
            · rw [ih, ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne',
                ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
                pow_succ (a := q) (m + 1)]; ring
      intro K; rw [heq K]; split_ifs <;> linarith [pow_nonneg hq_nn (K + 1)]
    exact (le_div_iff₀ h1q_pos).mpr (by simpa only [mul_comm (1 - q)] using htel N)
  have hsqrt_eq : (N : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt N := by
    rw [neg_div, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hinv_2N : 1 / (2 : ℝ) ^ N ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    have hle : Real.sqrt N ≤ (2 : ℝ) ^ N :=
      (Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith⟩).trans
        (by exact_mod_cast (Nat.lt_pow_self (a := 2) one_lt_two (n := N)).le)
    rw [hsqrt_eq]; exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN_pos) hle
  have hmult := integral_wassersteinEDist_cubeSet_le_multiscale (zero_le_one.trans hR1)
    μ hμ_cube N N
  have hq_eq : Real.sqrt ((2 : ℝ) ^ (n * d)) / 2 = q := by rw [hnd, pow_one]
  calc
    ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
      ∂Measure.pi (fun _ : Fin N ↦ μ)
      ≤ D0 * (1 / (2 : ℝ) ^ N) + (D0 / Real.sqrt N) * ∑ k ∈ Finset.Icc 1 N, q ^ k := by
        simpa only [D0, hq_eq, mul_one_div] using hmult
    _ ≤ D0 * (N : ℝ) ^ (-(1 : ℝ) / 2) + (D0 * (1 / Real.sqrt N)) * (1 / (1 - q)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hinv_2N hD0_pos.le) ?_
        rw [← mul_one_div D0]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_bar * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← hsqrt_eq]; dsimp only [C_bar]; ring

/-- **Companion compact-domain `W_1` expectation rate (`n * d = 2`)**: when `n * d = 2` and `μ` is
supported on a compact set `Ω` (`μ Ωᶜ = 0`), there exists `C_bar > 0` such that
`E[W_1(μ, μ̂_N)] ≤ C_bar * (1 + Real.log N) * N ^ (-1 / 2)` for every `N ≥ 1`. -/
theorem exists_integral_wassersteinEDist_empirical_le_of_mul_eq_two {d n : ℕ} (hnd : n * d = 2)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N],
      ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
        ∂Measure.pi (fun _ : Fin N ↦ μ) ≤
        C_bar * (1 + Real.log N) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨R, hR1, hμ_cube⟩ := compact_subset_cubeSet hΩ hμ
  let D0 : ℝ := 2 * R * Real.sqrt (n * d)
  have hD0_pos : 0 < D0 := by
    dsimp only [D0]
    have h2 : (n : ℝ) * (d : ℝ) = 2 := by exact_mod_cast hnd
    rw [h2]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_bar : ℝ := D0 * max 2 (1 / Real.log 2)
  refine ⟨C_bar, by positivity, fun N _ ↦ ?_⟩
  let kStar : ℕ := Nat.log 2 N
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsqrt_eq : (N : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt N := by
    rw [neg_div, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hinv_2k : 1 / (2 : ℝ) ^ kStar ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hlt : N < 2 * 2 ^ kStar := by
      simpa only [pow_succ'] using Nat.lt_pow_succ_log_self one_lt_two N
    have hle : Real.sqrt N ≤ 2 * (2 : ℝ) ^ kStar :=
      (Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith⟩).trans (by exact_mod_cast hlt.le)
    rw [hsqrt_eq, mul_one_div]
    exact (div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hN_pos)).mpr (by linarith)
  have hkStar_le : (kStar : ℝ) ≤ Real.log N / Real.log 2 := by
    have hpow_le : (2 : ℝ) ^ kStar ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN_ne
    have hlog_le := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_le; exact (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hq_eq : Real.sqrt ((2 : ℝ) ^ (n * d)) / 2 = 1 := by
    rw [hnd, Real.sqrt_sq zero_le_two, div_self two_ne_zero]
  have hsum_one : ∑ k ∈ Finset.Icc 1 kStar, (1 : ℝ) ^ k = (kStar : ℝ) := by simp [Nat.card_Icc]
  have hmult := integral_wassersteinEDist_cubeSet_le_multiscale (zero_le_one.trans hR1)
    μ hμ_cube kStar N
  have hM1 : 2 ≤ max 2 (1 / Real.log 2) := le_max_left _ _
  have hM2 : 1 / Real.log 2 ≤ max 2 (1 / Real.log 2) := le_max_right _ _
  calc
    ∫ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal
      ∂Measure.pi (fun _ : Fin N ↦ μ)
      ≤ D0 * (1 / (2 : ℝ) ^ kStar) + (D0 / Real.sqrt N) * (kStar : ℝ) := by
        simpa only [D0, hq_eq, hsum_one, mul_one_div] using hmult
    _ ≤ D0 * (2 * (N : ℝ) ^ (-(1 : ℝ) / 2)) +
          (D0 * (N : ℝ) ^ (-(1 : ℝ) / 2)) * (Real.log N / Real.log 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hinv_2k hD0_pos.le) ?_
        rw [hsqrt_eq, mul_one_div]; exact mul_le_mul_of_nonneg_left hkStar_le (by positivity)
    _ = (D0 * (2 * 1 + (1 / Real.log 2) * Real.log N)) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by ring
    _ ≤ (C_bar * (1 + Real.log N)) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
        have hmid : 2 * 1 + (1 / Real.log 2) * Real.log N ≤
            max 2 (1 / Real.log 2) * (1 + Real.log N) := by nlinarith
        dsimp only [C_bar]; nlinarith
    _ = C_bar * (1 + Real.log N) * (N : ℝ) ^ (-(1 : ℝ) / 2) := rfl

end DyadicCubeRates

end Papers.arxiv_2510_09904
