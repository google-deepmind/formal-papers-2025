module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Papers.arxiv_2505_21217.BoxCounting
public import Papers.arxiv_2505_21217.Correlation
public import Papers.arxiv_2505_21217.UpperCorrelation

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Probability.ProductMeasure

/-!
# Compact Self-Similar Cantor Sets of Arbitrary Dimension in $(0, 1)$

For every $t \in (0, 1)$, this module constructs a compact self-similar Cantor set
$E_0 \subseteq \mathbb{R}^1$ with contraction ratio $\lambda = 2^{-1/t} \in (0, 1/2)$ and proves
that its Hausdorff, upper correlation, and packing dimensions all equal $t$:
$$
  \dim_{\mathrm{H}} E_0 = \overline{\dim}_{\mathrm{C}} E_0 = \dim_{\mathrm{P}} E_0 = t.
$$

All results in this file are proved under standard Lean axioms.

## Main declarations

- `exists_compact_dimH_eq_packingDim_euclideanOne`: for every $t \in (0, 1)$, there exists a
  compact set $E_0 \subseteq \mathbb{R}^1$ whose Hausdorff, upper correlation, and packing
  dimensions all equal `ENNReal.ofReal t`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §3.2 (end of proof
of Proposition 3.3 `\label{propeq}`, lines 939–940).
-/

public section

namespace Papers.arxiv_2505_21217

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section SelfSimilarCantor

private noncomputable def cantorRatio (t : ℝ) : ℝ := (2 : ℝ) ^ (-t⁻¹)

private lemma cantorRatio_pos (t : ℝ) : 0 < cantorRatio t :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma cantorRatio_lt_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    cantorRatio t < 1 / 2 := by
  have hinv : (1 : ℝ) < t⁻¹ := one_lt_inv₀ ht0 |>.mpr ht1
  have hneg : -t⁻¹ < (-1 : ℝ) := by linarith
  calc cantorRatio t = (2 : ℝ) ^ (-t⁻¹) := rfl
    _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
    _ = 1 / 2 := by norm_num

private lemma cantorRatio_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    cantorRatio t < 1 :=
  (cantorRatio_lt_half ht0 ht1).trans (by norm_num)

private lemma cantorRatio_rpow_eq_half {t : ℝ} (ht0 : 0 < t) :
    cantorRatio t ^ t = (2 : ℝ)⁻¹ := by
  rw [cantorRatio, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul,
    inv_mul_cancel₀ ht0.ne', Real.rpow_neg_one]

private noncomputable def cantorTerm (t : ℝ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  (if ω n then 1 - cantorRatio t else 0) * cantorRatio t ^ n

private noncomputable def cantorReal (t : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, cantorTerm t ω n

private noncomputable def cantorPrefix (t : ℝ) (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range k, cantorTerm t ω n

private lemma cantorTerm_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ω : ℕ → Bool) (n : ℕ) :
    0 ≤ cantorTerm t ω n := by
  have hlt := cantorRatio_lt_one ht0 ht1
  have hpos := cantorRatio_pos t
  unfold cantorTerm
  split_ifs <;> positivity

private lemma cantorTerm_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ω : ℕ → Bool) (n : ℕ) :
    cantorTerm t ω n ≤ (1 - cantorRatio t) * cantorRatio t ^ n := by
  have hlt := cantorRatio_lt_one ht0 ht1
  have hpos := cantorRatio_pos t
  have h1 : 0 ≤ 1 - cantorRatio t := by linarith
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · rw [zero_mul]; positivity

private lemma summable_cantorTerm {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ω : ℕ → Bool) :
    Summable (cantorTerm t ω) := by
  have hgeom : Summable (fun n : ℕ ↦ (1 - cantorRatio t) * cantorRatio t ^ n) :=
    (summable_geometric_of_lt_one (cantorRatio_pos t).le (cantorRatio_lt_one ht0 ht1)).mul_left _
  exact Summable.of_nonneg_of_le (cantorTerm_nonneg ht0 ht1 ω) (cantorTerm_le ht0 ht1 ω) hgeom

private lemma continuous_cantorReal {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Continuous (cantorReal t) := by
  refine continuous_tsum
    (u := fun n : ℕ ↦ (1 - cantorRatio t) * cantorRatio t ^ n) ?_ ?_ ?_
  · intro n
    have hcont : Continuous (fun b : Bool ↦ (if b then 1 - cantorRatio t else 0 : ℝ)) :=
      continuous_of_discreteTopology
    exact (hcont.comp (continuous_apply n)).mul continuous_const
  · exact (summable_geometric_of_lt_one (cantorRatio_pos t).le
      (cantorRatio_lt_one ht0 ht1)).mul_left _
  · intro n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (cantorTerm_nonneg ht0 ht1 ω n)]
    exact cantorTerm_le ht0 ht1 ω n

private lemma cantorReal_sub_prefix_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ω : ℕ → Bool) (k : ℕ) :
    0 ≤ cantorReal t ω - cantorPrefix t ω k ∧
      cantorReal t ω - cantorPrefix t ω k ≤ cantorRatio t ^ k := by
  have hsum := summable_cantorTerm ht0 ht1 ω
  have hsplit : cantorReal t ω - cantorPrefix t ω k =
      ∑' m : ℕ, cantorTerm t ω (m + k) := by
    have h := hsum.sum_add_tsum_nat_add k
    change cantorPrefix t ω k + ∑' m : ℕ, cantorTerm t ω (m + k) = cantorReal t ω at h
    linarith
  rw [hsplit]
  have hpos := cantorRatio_pos t
  have hlt := cantorRatio_lt_one ht0 ht1
  have htail_sum : Summable (fun m : ℕ ↦ (1 - cantorRatio t) * cantorRatio t ^ (m + k)) := by
    have : (fun m : ℕ ↦ (1 - cantorRatio t) * cantorRatio t ^ (m + k)) =
        fun m : ℕ ↦ ((1 - cantorRatio t) * cantorRatio t ^ k) * cantorRatio t ^ m := by
      ext m; rw [pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one hpos.le hlt).mul_left _
  refine ⟨tsum_nonneg fun m ↦ cantorTerm_nonneg ht0 ht1 ω (m + k), ?_⟩
  calc ∑' m : ℕ, cantorTerm t ω (m + k)
      ≤ ∑' m : ℕ, (1 - cantorRatio t) * cantorRatio t ^ (m + k) :=
        (hsum.comp_injective (add_left_injective k)).tsum_le_tsum
          (fun m ↦ cantorTerm_le ht0 ht1 ω (m + k)) htail_sum
    _ = ((1 - cantorRatio t) * cantorRatio t ^ k) * ∑' m : ℕ, cantorRatio t ^ m := by
        rw [← tsum_mul_left]; congr 1; ext m; rw [pow_add]; ring
    _ = cantorRatio t ^ k := by
        rw [tsum_geometric_of_lt_one hpos.le hlt]
        have hne : (1 - cantorRatio t) ≠ 0 := by linarith
        field_simp [hne]

private lemma cantorReal_sep {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {ω ω' : ℕ → Bool} {k : ℕ} (hagree : ∀ i < k, ω i = ω' i) (hdiff : ω k ≠ ω' k) :
    (1 - 2 * cantorRatio t) * cantorRatio t ^ k ≤ |cantorReal t ω - cantorReal t ω'| := by
  have hpre : cantorPrefix t ω k = cantorPrefix t ω' k :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [cantorTerm, hagree i (Finset.mem_range.mp hi)]
  have hstep : ∀ σ : ℕ → Bool, cantorPrefix t σ (k + 1) =
      cantorPrefix t σ k + cantorTerm t σ k := fun σ ↦ by
    simp [cantorPrefix, Finset.sum_range_succ]
  have h1 := cantorReal_sub_prefix_bounds ht0 ht1 ω (k + 1)
  have h2 := cantorReal_sub_prefix_bounds ht0 ht1 ω' (k + 1)
  rw [hstep ω] at h1
  rw [hstep ω', ← hpre] at h2
  have hpow : cantorRatio t ^ (k + 1) = cantorRatio t * cantorRatio t ^ k := by
    rw [pow_succ']
  cases hωk : ω k <;> cases hω'k : ω' k
  · exact absurd (hωk.trans hω'k.symm) hdiff
  · have hterm1 : cantorTerm t ω k = 0 := by simp [cantorTerm, hωk]
    have hterm2 : cantorTerm t ω' k = (1 - cantorRatio t) * cantorRatio t ^ k := by
      simp [cantorTerm, hω'k]
    rw [hterm1] at h1; rw [hterm2] at h2
    have hle : (1 - 2 * cantorRatio t) * cantorRatio t ^ k ≤ cantorReal t ω' - cantorReal t ω := by
      nlinarith [h1.1, h1.2, h2.1, h2.2, hpow]
    exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hterm1 : cantorTerm t ω k = (1 - cantorRatio t) * cantorRatio t ^ k := by
      simp [cantorTerm, hωk]
    have hterm2 : cantorTerm t ω' k = 0 := by simp [cantorTerm, hω'k]
    rw [hterm1] at h1; rw [hterm2] at h2
    have hle : (1 - 2 * cantorRatio t) * cantorRatio t ^ k ≤ cantorReal t ω - cantorReal t ω' := by
      nlinarith [h1.1, h1.2, h2.1, h2.2, hpow]
    exact hle.trans (le_abs_self _)
  · exact absurd (hωk.trans hω'k.symm) hdiff

private lemma eq_on_le_of_dist_cantorReal_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {ω ω' : ℕ → Bool} {k : ℕ}
    (hdist : |cantorReal t ω - cantorReal t ω'| <
      (1 - 2 * cantorRatio t) * cantorRatio t ^ k) :
    ∀ i ≤ k, ω i = ω' i := by
  by_contra hnot
  push Not at hnot
  classical
  have hex : ∃ m : ℕ, ω m ≠ ω' m := let ⟨i, _, hi⟩ := hnot; ⟨i, hi⟩
  let m := Nat.find hex
  have hm_ne : ω m ≠ ω' m := Nat.find_spec hex
  have hm_min : ∀ i < m, ω i = ω' i := fun i hi ↦ of_not_not (Nat.find_min hex hi)
  have hm_le : m ≤ k := let ⟨i, hik, hi⟩ := hnot; (Nat.find_min' hex hi).trans hik
  have hsep := cantorReal_sep ht0 ht1 hm_min hm_ne
  have hgap : 0 < 1 - 2 * cantorRatio t := by linarith [cantorRatio_lt_half ht0 ht1]
  have hpow_le : cantorRatio t ^ k ≤ cantorRatio t ^ m :=
    pow_le_pow_of_le_one (cantorRatio_pos t).le (cantorRatio_lt_one ht0 ht1).le hm_le
  nlinarith

private noncomputable def eucOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

private lemma isometry_eucOne : Isometry eucOne :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp [eucOne, Real.dist_eq, Real.sqrt_sq_eq_abs]

private noncomputable def cantorSet (t : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range (fun ω : ℕ → Bool ↦ eucOne (cantorReal t ω))

private lemma isCompact_cantorSet {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsCompact (cantorSet t) :=
  isCompact_range (isometry_eucOne.continuous.comp (continuous_cantorReal ht0 ht1))

private lemma upperBoxDim_cantorSet_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    upperBoxDim (cantorSet t) ≤ ENNReal.ofReal t := by
  let tNN : ℝ≥0 := ⟨t, ht0.le⟩
  let C : ℝ≥0 := ⟨2, by norm_num⟩
  have hscaling : HasBoxScaling C tNN (cantorSet t) := by
    rw [hasBoxScaling_iff]
    refine ⟨(isCompact_cantorSet ht0 ht1).isBounded, fun ε hε0 hε1 ↦ ?_⟩
    have hlam0 := cantorRatio_pos t
    have hlam1 := cantorRatio_lt_one ht0 ht1
    have hpow_tend : Tendsto (fun k : ℕ ↦ cantorRatio t ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
    have hex : ∃ k : ℕ, cantorRatio t ^ k ≤ (ε : ℝ) :=
      (hpow_tend.eventually (ge_mem_nhds (NNReal.coe_pos.mpr hε0))).exists
    classical
    let k := Nat.find hex
    have hk_le : cantorRatio t ^ k ≤ (ε : ℝ) := Nat.find_spec hex
    have hk_prev : (ε : ℝ) ≤ cantorRatio t ^ (k - 1) := by
      cases hk : k with
      | zero =>
        simp only [Nat.zero_sub, pow_zero]
        exact_mod_cast hε1
      | succ m =>
        have hlt := Nat.find_min hex (show m < k by omega)
        simp only [Nat.add_sub_cancel]
        exact le_of_not_ge hlt
    let pad : (Fin k → Bool) → (ℕ → Bool) := fun p i ↦ if h : i < k then p ⟨i, h⟩ else false
    let f : (Fin k → Bool) → EuclideanSpace ℝ (Fin 1) := fun p ↦ eucOne (cantorReal t (pad p))
    let S : Finset (EuclideanSpace ℝ (Fin 1)) := Finset.univ.image f
    have hS_sub : (S : Set (EuclideanSpace ℝ (Fin 1))) ⊆ cantorSet t := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨p, _, rfl⟩
      exact ⟨pad p, rfl⟩
    have hS_cov : Metric.IsCover ε (cantorSet t) (S : Set (EuclideanSpace ℝ (Fin 1))) := by
      rintro _ ⟨ω, rfl⟩
      let p : Fin k → Bool := fun i ↦ ω i.1
      refine ⟨f p, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ p)), ?_⟩
      change edist (eucOne (cantorReal t ω)) (f p) ≤ (ε : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [isometry_eucOne.dist_eq, Real.dist_eq]
      have h1 := cantorReal_sub_prefix_bounds ht0 ht1 ω k
      have h2 := cantorReal_sub_prefix_bounds ht0 ht1 (pad p) k
      have hpeq : cantorPrefix t (pad p) k = cantorPrefix t ω k :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik := Finset.mem_range.mp hi
          simp [cantorTerm, pad, p, hik]
      rw [hpeq] at h2
      exact (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩).trans hk_le
    have hcov : Metric.coveringNumber ε (cantorSet t) ≤ ((2 ^ k : ℕ) : ℕ∞) := by
      calc Metric.coveringNumber ε (cantorSet t)
          ≤ (S : Set (EuclideanSpace ℝ (Fin 1))).encard := hS_cov.coveringNumber_le_encard hS_sub
        _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
        _ ≤ ((Finset.univ : Finset (Fin k → Bool)).card : ℕ∞) := by
            exact_mod_cast Finset.card_image_le
        _ = ((2 ^ k : ℕ) : ℕ∞) := by simp
    have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) * (ε : ℝ)⁻¹ ^ t := by
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
      have hlam_pow : (cantorRatio t ^ (k - 1)) ^ t = ((2 : ℝ)⁻¹) ^ (k - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, mul_comm,
          Real.rpow_mul hlam0.le, cantorRatio_rpow_eq_half ht0, Real.rpow_natCast]
      have hrpow_le : (ε : ℝ) ^ t ≤ ((2 : ℝ)⁻¹) ^ (k - 1) := by
        rw [← hlam_pow]
        exact Real.rpow_le_rpow hε_pos.le hk_prev ht0.le
      have hinv_le : (2 : ℝ) ^ (k - 1) ≤ (ε : ℝ)⁻¹ ^ t := by
        rw [Real.inv_rpow hε_pos.le]
        have hpos2 : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (k - 1) := by positivity
        have h1 := inv_anti₀ (Real.rpow_pos_of_pos hε_pos t) hrpow_le
        simpa [inv_pow] using h1
      have hpow_step : (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ (k - 1) := by
        cases k with
        | zero => norm_num
        | succ m => simp [pow_succ']
      calc ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
        _ ≤ 2 * (2 : ℝ) ^ (k - 1) := hpow_step
        _ ≤ 2 * (ε : ℝ)⁻¹ ^ t := mul_le_mul_of_nonneg_left hinv_le zero_le_two
    calc (Metric.coveringNumber ε (cantorSet t) : ℝ≥0∞)
        ≤ (((2 ^ k : ℕ) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hcov
      _ = ENNReal.ofReal ((2 ^ k : ℕ) : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) * (ε : ℝ)⁻¹ ^ t) := ENNReal.ofReal_le_ofReal h2k_le
      _ = ↑(C * ε⁻¹ ^ (tNN : ℝ)) := by
          rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hle := upperBoxDim_le_of_hasBoxScaling hscaling
  rwa [← ENNReal.ofReal_coe_nnreal] at hle

private noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def fairCoinProd : Measure (ℕ → Bool) :=
  let _ : ∀ _ : ℕ, IsProbabilityMeasure fairCoin := fun _ ↦ isProbabilityMeasure_fairCoin
  Measure.infinitePi (fun _ : ℕ ↦ fairCoin)

private lemma isProbabilityMeasure_fairCoinProd : IsProbabilityMeasure fairCoinProd := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure fairCoin := fun _ ↦ isProbabilityMeasure_fairCoin
  unfold fairCoinProd; infer_instance

private noncomputable def cantorMeasure (t : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  fairCoinProd.map (fun ω ↦ eucOne (cantorReal t ω))

private lemma isProbabilityMeasure_cantorMeasure {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsProbabilityMeasure (cantorMeasure t) := by
  let _ := isProbabilityMeasure_fairCoinProd
  have hm : Measurable (fun ω ↦ eucOne (cantorReal t ω)) :=
    (isometry_eucOne.continuous.comp (continuous_cantorReal ht0 ht1)).measurable
  exact ⟨by rw [cantorMeasure, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma fairCoinProd_prefix_eq (ω : ℕ → Bool) (m : ℕ) :
    fairCoinProd {ω' : ℕ → Bool | ∀ i < m, ω' i = ω i} = (2⁻¹ : ℝ≥0∞) ^ m := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have heq : {ω' : ℕ → Bool | ∀ i < m, ω' i = ω i} =
      Set.pi (Finset.range m : Set ℕ) (fun i ↦ {ω i}) := by ext ω'; simp
  rw [heq, fairCoinProd,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ fairCoin) (s := Finset.range m) (fun _ _ ↦ by simp)]
  have hterm : ∀ i ∈ Finset.range m, fairCoin {ω i} = (2⁻¹ : ℝ≥0∞) := fun i _ ↦ by
    cases ω i <;> simp [fairCoin]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

private lemma cantorMeasure_ball_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {ω : ℕ → Bool} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 - 2 * cantorRatio t) :
    cantorMeasure t (Metric.ball (eucOne (cantorReal t ω)) r) ≤
      ENNReal.ofReal ((1 - 2 * cantorRatio t) ^ (-t) * r ^ t) := by
  have hlam0 := cantorRatio_pos t
  have hlam1 := cantorRatio_lt_one ht0 ht1
  have hgap : 0 < 1 - 2 * cantorRatio t := by linarith [cantorRatio_lt_half ht0 ht1]
  have htend : Tendsto (fun m : ℕ ↦ (1 - 2 * cantorRatio t) * cantorRatio t ^ (m + 1))
      atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).comp
      (tendsto_add_atTop_nat 1)
    simpa using h0.const_mul (1 - 2 * cantorRatio t)
  have hex : ∃ m : ℕ, (1 - 2 * cantorRatio t) * cantorRatio t ^ (m + 1) ≤ r :=
    (htend.eventually (ge_mem_nhds hr0)).exists
  classical
  let k := Nat.find hex
  have hk_le : (1 - 2 * cantorRatio t) * cantorRatio t ^ (k + 1) ≤ r := Nat.find_spec hex
  have hr_lt : r < (1 - 2 * cantorRatio t) * cantorRatio t ^ k := by
    cases hk : k with
    | zero => simpa using hr1
    | succ m =>
      have hmin := Nat.find_min hex (show m < k by omega)
      exact lt_of_not_ge hmin
  have hm : Measurable (fun σ ↦ eucOne (cantorReal t σ)) :=
    (isometry_eucOne.continuous.comp (continuous_cantorReal ht0 ht1)).measurable
  rw [cantorMeasure, Measure.map_apply hm Metric.isOpen_ball.measurableSet]
  have hsub : (fun σ ↦ eucOne (cantorReal t σ)) ⁻¹'
      Metric.ball (eucOne (cantorReal t ω)) r ⊆
      {ω' : ℕ → Bool | ∀ i < k + 1, ω' i = ω i} := by
    intro ω' hω'
    rw [Set.mem_preimage, Metric.mem_ball, isometry_eucOne.dist_eq, Real.dist_eq,
      abs_sub_comm] at hω'
    have hagree := eq_on_le_of_dist_cantorReal_lt ht0 ht1 (hω'.trans hr_lt)
    intro i hi
    exact (hagree i (Nat.lt_succ_iff.mp hi)).symm
  calc fairCoinProd ((fun σ ↦ eucOne (cantorReal t σ)) ⁻¹'
          Metric.ball (eucOne (cantorReal t ω)) r)
      ≤ fairCoinProd {ω' : ℕ → Bool | ∀ i < k + 1, ω' i = ω i} := measure_mono hsub
    _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fairCoinProd_prefix_eq ω (k + 1)
    _ = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((1 - 2 * cantorRatio t) ^ (-t) * r ^ t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hhalf : ((2 : ℝ)⁻¹) ^ (k + 1) = (cantorRatio t ^ (k + 1)) ^ t := by
          rw [← Real.rpow_natCast (cantorRatio t), ← Real.rpow_mul hlam0.le, mul_comm,
            Real.rpow_mul hlam0.le, cantorRatio_rpow_eq_half ht0, Real.rpow_natCast]
        have hbound : cantorRatio t ^ (k + 1) ≤ r / (1 - 2 * cantorRatio t) :=
          (le_div_iff₀ hgap).mpr (by linarith)
        rw [hhalf]
        calc (cantorRatio t ^ (k + 1)) ^ t
            ≤ (r / (1 - 2 * cantorRatio t)) ^ t :=
              Real.rpow_le_rpow (by positivity) hbound ht0.le
          _ = (1 - 2 * cantorRatio t) ^ (-t) * r ^ t := by
              rw [div_eq_mul_inv, Real.mul_rpow hr0.le (inv_nonneg.mpr hgap.le),
                Real.inv_rpow hgap.le, ← Real.rpow_neg hgap.le, mul_comm]

private lemma ofReal_le_dimH_cantorSet {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal t ≤ dimH (cantorSet t) := by
  let _ := isProbabilityMeasure_cantorMeasure ht0 ht1
  have hm : Measurable (fun ω ↦ eucOne (cantorReal t ω)) :=
    (isometry_eucOne.continuous.comp (continuous_cantorReal ht0 ht1)).measurable
  have hμE_pos : 0 < cantorMeasure t (cantorSet t) := by
    have h1 : cantorMeasure t (cantorSet t) = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [cantorMeasure, Measure.map_apply hm (isCompact_cantorSet ht0 ht1).isClosed.measurableSet]
      have hpre : (fun ω ↦ eucOne (cantorReal t ω)) ⁻¹' cantorSet t = Set.univ := by
        ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨ω, rfl⟩⟩
      rw [hpre]
      let _ := isProbabilityMeasure_fairCoinProd
      rw [measure_univ]
    rw [h1]; exact zero_lt_one
  have hgap : 0 < 1 - 2 * cantorRatio t := by linarith [cantorRatio_lt_half ht0 ht1]
  refine MeasureTheory.ofReal_le_dimH_of_forall_le_lowerPointwiseDim hμE_pos ?_
  rintro _ ⟨ω, rfl⟩
  refine MeasureTheory.ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow
    (C := (1 - 2 * cantorRatio t) ^ (-t)) ?_
  filter_upwards [Ioo_mem_nhdsGT hgap] with r ⟨hr0, hr1⟩
  exact cantorMeasure_ball_le ht0 ht1 hr0 hr1

private lemma upperCorrelationDimSet_le_upperBoxDim_euc {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    upperCorrelationDimSet E ≤ upperBoxDim E := by
  rw [upperBoxDim_eq_limsup_iInf_ballCorrelation E, upperCorrelationDimSet_def]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [upperCorrelationDim_def]
  refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  exact scaleLogRatio_anti_left (iInf_le_of_le μ (iInf_le _ hμ)) hr0 hr1

end SelfSimilarCantor

/-- For every $t \in (0, 1)$, there exists a compact self-similar Cantor set
$E_0 \subseteq \mathbb{R}^1$ whose Hausdorff, upper correlation, and packing dimensions all
equal `ENNReal.ofReal t`. -/
theorem exists_compact_dimH_eq_packingDim_euclideanOne {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ E₀ : Set (EuclideanSpace ℝ (Fin 1)), IsCompact E₀ ∧
      dimH E₀ = ENNReal.ofReal t ∧
      upperCorrelationDimSet E₀ = ENNReal.ofReal t ∧
      Metric.packingDim E₀ = ENNReal.ofReal t := by
  let E₀ := cantorSet t
  have hcomp : IsCompact E₀ := isCompact_cantorSet ht0 ht1
  have hdimH_ge : ENNReal.ofReal t ≤ dimH E₀ := ofReal_le_dimH_cantorSet ht0 ht1
  have hub_le : upperBoxDim E₀ ≤ ENNReal.ofReal t := upperBoxDim_cantorSet_le ht0 ht1
  have hdimH_le_ub : dimH E₀ ≤ upperBoxDim E₀ := Metric.dimH_le_upperBoxDim E₀
  have hdimH_eq : dimH E₀ = ENNReal.ofReal t := le_antisymm (hdimH_le_ub.trans hub_le) hdimH_ge
  have hucd_ge : ENNReal.ofReal t ≤ upperCorrelationDimSet E₀ := by
    calc ENNReal.ofReal t = dimH E₀ := hdimH_eq.symm
      _ = lowerCorrelationDimSet E₀ := dimH_eq_lowerCorrelationDimSet hcomp.isClosed.measurableSet
      _ ≤ upperCorrelationDimSet E₀ := lowerCorrelationDimSet_le_upperCorrelationDimSet E₀
  have hucd_le : upperCorrelationDimSet E₀ ≤ ENNReal.ofReal t :=
    (upperCorrelationDimSet_le_upperBoxDim_euc E₀).trans hub_le
  have hpk_ge : ENNReal.ofReal t ≤ Metric.packingDim E₀ :=
    hdimH_ge.trans (Metric.dimH_le_packingDim E₀)
  have hpk_le : Metric.packingDim E₀ ≤ ENNReal.ofReal t :=
    (Metric.packingDim_le_upperBoxDim E₀).trans hub_le
  exact ⟨E₀, hcomp, hdimH_eq, le_antisymm hucd_le hucd_ge, le_antisymm hpk_le hpk_ge⟩

end Papers.arxiv_2505_21217

end
