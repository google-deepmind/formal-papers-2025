module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2510_00999.FluxDerivative

import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Flux-Integrability and Derivability under Dimensional-Null Discontinuities

This module formalizes $d$-null sets in $\mathbb{R}^n$, their equivalence with Hausdorff
$d$-measure zero, stability of $d$-null sets under Lipschitz images and maximal-rank $C^1$
preimages, flux-integrability of locally bounded differential forms with $k$-null discontinuity
sets, vanishing flux exterior derivative for locally bounded almost-constant forms with $k$-null
discontinuities, and the point-discontinuity $1$-form witness on $\mathbb{R}^2$.

## Main declarations

- `IsDimNull`, `isDimNull_iff`, `IsDimNull.mono`, `IsDimNull.iUnion`,
  `isDimNull_iff_hausdorffMeasure_zero`: $d$-null sets via summable ball-radius covers and
  equivalence with vanishing Hausdorff $d$-measure $\mu_H^d(S) = 0$ for $d > 0$.
- `isDimNull_image_of_lipschitzOnWith`, `isDimNull_image_of_lipschitzWith`,
  `isDimNull_preimage_maximalRank_of_contDiffOn`: preservation of $d$-null sets under Lipschitz
  maps and under $C^1$ preimages along injective-derivative loci.
- `IsLocallyBoundedOn`, `isLocallyBoundedOn_iff`,
  `isFluxIntegrableAt_of_locallyBounded_isDimNull`: flux-integrability around every point for
  locally bounded $k$-forms with $k$-null discontinuity locus ($k > 0$).
- `boundaryBlockIntegral_eq_zero_of_almostConstant_isDimNull`,
  `hasFluxExtDerivAt_zero_of_almostConstant_isDimNull`,
  `hasFluxExtDerivAt_zero_of_almostConstant_isClosed_isDimNull`,
  `point_discontinuity_oneForm_derivable`: vanishing boundary integrals and derivability with zero
  exterior derivative for locally bounded almost-constant forms outside $k$-null sets, and the
  explicit discontinuous $1$-form witness at the origin in $\mathbb{R}^2$.

## Source correspondence

Corresponds to `sections/exterior-derivative.tex`:
- Remark 4 (`sections/exterior-derivative.tex:103–157`): `IsDimNull`,
  `isDimNull_iff_hausdorffMeasure_zero`, `isDimNull_image_of_lipschitzOnWith`,
  `isDimNull_preimage_maximalRank_of_contDiffOn`, `IsLocallyBoundedOn`,
  `isFluxIntegrableAt_of_locallyBounded_isDimNull`.
- Point-discontinuity remark (`sections/exterior-derivative.tex:190–197`):
  `point_discontinuity_oneForm_derivable`.
- Example 2 (`sections/exterior-derivative.tex:200–223`):
  `boundaryBlockIntegral_eq_zero_of_almostConstant_isDimNull`,
  `hasFluxExtDerivAt_zero_of_almostConstant_isDimNull`,
  `hasFluxExtDerivAt_zero_of_almostConstant_isClosed_isDimNull`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Dimensional-Null Sets and Hausdorff Measure Equivalence -/

section DimNull

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin n)` is **`d`-null** if for every `ε > 0` there exists a
countable family of open Euclidean balls `Metric.ball (x i) (r i)` with `0 < r i` covering `S`
such that `fun i ↦ r i ^ d` is summable and `∑' i, r i ^ d < ε`. -/
def IsDimNull {n : ℕ} (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ε > 0, ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
    (∀ i, 0 < r i) ∧ S ⊆ ⋃ i, Metric.ball (x i) (r i) ∧
    Summable (fun i ↦ r i ^ d) ∧ ∑' i, r i ^ d < ε

/-- Unfolding equivalence for `IsDimNull`. -/
theorem isDimNull_iff {n : ℕ} {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsDimNull d S ↔ ∀ ε > 0, ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
      (∀ i, 0 < r i) ∧ S ⊆ ⋃ i, Metric.ball (x i) (r i) ∧
      Summable (fun i ↦ r i ^ d) ∧ ∑' i, r i ^ d < ε := Iff.rfl

/-- `IsDimNull` is monotone under set inclusion. -/
theorem IsDimNull.mono {n d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : IsDimNull d T) (hST : S ⊆ T) : IsDimNull d S := fun ε hε ↦ by
  obtain ⟨x, r, hr, hcov, hsum, hlt⟩ := hT ε hε
  exact ⟨x, r, hr, hST.trans hcov, hsum, hlt⟩

/-- For positive integer dimension `d > 0`, `IsDimNull d S` is equivalent to vanishing Hausdorff
`d`-measure `μH[d] S = 0` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isDimNull_iff_hausdorffMeasure_zero {n d : ℕ} (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsDimNull d S ↔
      (MeasureTheory.Measure.hausdorffMeasure (d : ℝ) :
        Measure (EuclideanSpace ℝ (Fin n))) S = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · intro hS
    choose xm rm hrm_pos hcovm hsumm hltm using fun m : ℕ ↦
      hS (1 / ((m : ℝ) + 1)) (by positivity)
    let ρ : ℕ → ℝ≥0∞ := fun m ↦ 2 * ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ (d : ℝ)⁻¹)
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / ((m : ℝ) + 1)) ^ (d : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (inv_pos.mpr hd_pos).ne'] using
          (Real.continuousAt_rpow_const 0 (d : ℝ)⁻¹ (Or.inr (inv_pos.mpr hd_pos).le)).tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
      rw [Function.comp_def, ENNReal.ofReal_zero] at h3
      simpa only [ρ, mul_zero] using
        ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤))
    have hediam (m i : ℕ) : ediam (Metric.ball (xm m i) (rm m i)) ≤ 2 * ENNReal.ofReal (rm m i) :=
      (congrArg ediam (Metric.eball_ofReal)).symm.le.trans Metric.ediam_eball_le
    have ht_diam : ∀ᶠ m in atTop, ∀ i, ediam (Metric.ball (xm m i) (rm m i)) ≤ ρ m :=
      Eventually.of_forall fun m i ↦ (hediam m i).trans <| by
        dsimp only [ρ]; gcongr
        have hpow_lt : rm m i ^ d < 1 / ((m : ℝ) + 1) :=
          (Summable.le_tsum (hsumm m) i fun j _ ↦ pow_nonneg (hrm_pos m j).le d).trans_lt (hltm m)
        exact (Real.pow_rpow_inv_natCast (hrm_pos m i).le hd.ne').symm.le.trans
          (Real.rpow_le_rpow (pow_nonneg (hrm_pos m i).le d) hpow_lt.le (inv_pos.mpr hd_pos).le)
    have hlim := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) S ρ hρ_tendsto
      (fun m i ↦ Metric.ball (xm m i) (rm m i)) ht_diam (Eventually.of_forall hcovm)
    have htsum_le (m : ℕ) : (∑' i, ediam (Metric.ball (xm m i) (rm m i)) ^ (d : ℝ)) ≤
        (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
      calc ∑' i, ediam (Metric.ball (xm m i) (rm m i)) ^ (d : ℝ)
          ≤ ∑' i, (2 * ENNReal.ofReal (rm m i)) ^ (d : ℝ) :=
            tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (hediam m i) hd_pos.le
        _ = ∑' i, (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (rm m i ^ d) := tsum_congr fun i ↦ by
            rw [ENNReal.rpow_natCast, mul_pow, ENNReal.ofReal_pow (hrm_pos m i).le d]
        _ = (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (∑' i, rm m i ^ d) := by
            rw [ENNReal.tsum_mul_left,
              ENNReal.ofReal_tsum_of_nonneg (fun i ↦ pow_nonneg (hrm_pos m i).le d) (hsumm m)]
        _ ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by gcongr; exact (hltm m).le
    have hbound_zero : Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / ((m : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1
        (Or.inr (ENNReal.pow_ne_top (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)))
    exact nonpos_iff_eq_zero.mp (hlim.trans <|
      (liminf_le_liminf (Eventually.of_forall htsum_le)).trans_eq hbound_zero.liminf_eq)
  · intro hzero ε hε
    rw [MeasureTheory.Measure.hausdorffMeasure_apply] at hzero
    have hlt_eps : (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : S ⊆ ⋃ i, t i)
        (_ : ∀ i, ediam (t i) ≤ 1), ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (d : ℝ)) <
        ENNReal.ofReal (ε / (2 * (2 : ℝ) ^ (2 * d))) := by
      rw [nonpos_iff_eq_zero.mp ((le_iSup₂ (1 : ℝ≥0∞) zero_lt_one).trans hzero.le)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨t, hSt, ht1, htsum_lt⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt_eps
    obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable
      (ENNReal.ofReal_pos.mpr (show 0 < ε / (2 * (2 : ℝ) ^ d) by positivity)).ne' ℕ
    classical
    let x : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ if h : (t i).Nonempty then h.some else 0
    let r : ℕ → ℝ := fun i ↦ 2 * (ediam (t i)).toReal + (δ i : ℝ) ^ (d : ℝ)⁻¹
    have hr_pos (i : ℕ) : 0 < r i := add_pos_of_nonneg_of_pos (by positivity)
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hδ_pos i)) _)
    have hcov : S ⊆ ⋃ i, Metric.ball (x i) (r i) := fun y hy ↦ by
      obtain ⟨i, hyi⟩ := mem_iUnion.mp (hSt hy)
      have hne : (t i).Nonempty := ⟨y, hyi⟩
      have hx_mem : x i ∈ t i := by simp only [x, dite_eq_left hne]; exact hne.some_mem
      have hdist : dist y (x i) ≤ (ediam (t i)).toReal := by
        rw [dist_edist]
        exact ENNReal.toReal_mono ((ht1 i).trans_lt ENNReal.one_lt_top).ne
          (Metric.edist_le_ediam_of_mem hyi hx_mem)
      refine mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
      have hδr : 0 < (δ i : ℝ) ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hδ_pos i)) _
      dsimp only [r]; linarith [ENNReal.toReal_nonneg (a := ediam (t i))]
    have hterm_le (i : ℕ) : ENNReal.ofReal (r i ^ d) ≤
        (2 : ℝ≥0∞) ^ (2 * d) * (⨆ _ : (t i).Nonempty, ediam (t i) ^ (d : ℝ)) +
          (2 : ℝ≥0∞) ^ d * (δ i : ℝ≥0∞) := by
      have hpow_bound : r i ^ d ≤ (2 : ℝ) ^ d * ((2 * (ediam (t i)).toReal) ^ d +
          ((δ i : ℝ) ^ (d : ℝ)⁻¹) ^ d) := by
        have hmax : r i ≤ 2 * max (2 * (ediam (t i)).toReal) ((δ i : ℝ) ^ (d : ℝ)⁻¹) := by
          dsimp only [r]
          linarith [le_max_left (2 * (ediam (t i)).toReal) ((δ i : ℝ) ^ (d : ℝ)⁻¹),
            le_max_right (2 * (ediam (t i)).toReal) ((δ i : ℝ) ^ (d : ℝ)⁻¹)]
        refine (pow_le_pow_left₀ (hr_pos i).le hmax d).trans ?_
        rw [mul_pow]; gcongr
        rcases le_total (2 * (ediam (t i)).toReal) ((δ i : ℝ) ^ (d : ℝ)⁻¹) with h | h
        · rw [max_eq_right h]
          linarith [pow_nonneg (by positivity : 0 ≤ 2 * (ediam (t i)).toReal) d]
        · rw [max_eq_left h]; linarith [pow_nonneg (by positivity : 0 ≤ (δ i : ℝ) ^ (d : ℝ)⁻¹) d]
      rw [Real.rpow_inv_natCast_pow (NNReal.coe_nonneg (δ i)) hd.ne', mul_pow, mul_add,
        ← mul_assoc, ← pow_add, ← two_mul] at hpow_bound
      have hofReal : ENNReal.ofReal (r i ^ d) ≤
          (2 : ℝ≥0∞) ^ (2 * d) * ENNReal.ofReal ((ediam (t i)).toReal ^ d) +
            (2 : ℝ≥0∞) ^ d * (δ i : ℝ≥0∞) := by
        refine (ENNReal.ofReal_le_ofReal hpow_bound).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      refine hofReal.trans (add_le_add_left ?_ _)
      gcongr
      by_cases hne : (t i).Nonempty
      · simp only [hne, ciSup_pos, ENNReal.rpow_natCast]
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg d,
          ENNReal.ofReal_toReal ((ht1 i).trans_lt ENNReal.one_lt_top).ne]
      · simp [Set.not_nonempty_iff_eq_empty.mp hne, zero_pow hd.ne']
    have hmul_half (k : ℕ) {S₀ : ℝ≥0∞} (hS₀ : S₀ < ENNReal.ofReal (ε / (2 * (2 : ℝ) ^ k))) :
        (2 : ℝ≥0∞) ^ k * S₀ < ENNReal.ofReal (ε / 2) :=
      (ENNReal.mul_lt_mul_right (by positivity)
        (ENNReal.pow_ne_top (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)) hS₀).trans_eq <| by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
    have htsum_ennreal : (∑' i, ENNReal.ofReal (r i ^ d)) < ENNReal.ofReal ε :=
      calc ∑' i, ENNReal.ofReal (r i ^ d)
          ≤ ∑' i, ((2 : ℝ≥0∞) ^ (2 * d) * (⨆ _ : (t i).Nonempty, ediam (t i) ^ (d : ℝ)) +
              (2 : ℝ≥0∞) ^ d * (δ i : ℝ≥0∞)) := tsum_le_tsum hterm_le
        _ = (2 : ℝ≥0∞) ^ (2 * d) * (∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (d : ℝ)) +
              (2 : ℝ≥0∞) ^ d * (∑' i, (δ i : ℝ≥0∞)) := by
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add (hmul_half (2 * d) htsum_lt) (hmul_half d hδ_sum)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    have hsumm : Summable (fun i ↦ r i ^ d) := by
      simpa only [ENNReal.toReal_ofReal (pow_nonneg (hr_pos _).le d)] using
        ENNReal.summable_toReal (htsum_ennreal.trans_le le_top).ne
    exact ⟨x, r, hr_pos, hcov, hsumm, (ENNReal.ofReal_lt_ofReal_iff hε).mp <| by
      rwa [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ pow_nonneg (hr_pos i).le d) hsumm]⟩

/-- Countable unions of `d`-null sets (for `0 < d`) are `d`-null. -/
theorem IsDimNull.iUnion {ι : Sort*} [Countable ι] {n d : ℕ} (hd : 0 < d)
    {S : ι → Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ i, IsDimNull d (S i)) :
    IsDimNull d (⋃ i, S i) := by
  rw [isDimNull_iff_hausdorffMeasure_zero hd]
  exact MeasureTheory.measure_iUnion_null_iff.mpr fun i ↦
    (isDimNull_iff_hausdorffMeasure_zero hd).mp (hS i)

/-! ### Lipschitz Images and Maximal-Rank $C^1$ Preimages -/

/-- Images of `d`-null sets (`0 < d`) under Lipschitz maps on a subset are `d`-null. -/
theorem isDimNull_image_of_lipschitzOnWith {m n d : ℕ} (hd : 0 < d) {K : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith K f E) (hE : IsDimNull d E) :
    IsDimNull d (f '' E) := by
  rw [isDimNull_iff_hausdorffMeasure_zero hd]
  have hle := hf.hausdorffMeasure_image_le (Nat.cast_nonneg d)
  rw [(isDimNull_iff_hausdorffMeasure_zero hd).mp hE, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Images of `d`-null sets (`0 < d`) under globally Lipschitz maps are `d`-null. -/
theorem isDimNull_image_of_lipschitzWith {m n d : ℕ} (hd : 0 < d) {K : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith K f) (hE : IsDimNull d E) :
    IsDimNull d (f '' E) :=
  isDimNull_image_of_lipschitzOnWith hd hf.lipschitzOnWith hE

/-- If `0 < k`, `A ⊆ EuclideanSpace ℝ (Fin k)` is open, `f : ℝ^k → ℝ^n` is `C^1` on `A`,
`K ⊆ A`, and `T ⊆ ℝ^n` is `k`-null, then the preimage `f ⁻¹' T ∩ R` inside the maximal-rank
locus `R = {x ∈ K | Function.Injective (fderiv ℝ f x)}` is `k`-null. -/
theorem isDimNull_preimage_maximalRank_of_contDiffOn {k n : ℕ} (hk : 0 < k)
    {A K : Set (EuclideanSpace ℝ (Fin k))} (hA : IsOpen A) (hKA : K ⊆ A)
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f A)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsDimNull k T) :
    IsDimNull k (f ⁻¹' T ∩ {x ∈ K | Function.Injective (fderiv ℝ f x)}) := by
  let R : Set (EuclideanSpace ℝ (Fin k)) := {x ∈ K | Function.Injective (fderiv ℝ f x)}
  have hT0 := (isDimNull_iff_hausdorffMeasure_zero hk).mp hT
  have hdf_cont : ContinuousOn (fderiv ℝ f) A := hf.continuousOn_fderiv_of_isOpen hA le_rfl
  have hloc : ∀ x : R, ∃ r > 0,
      (MeasureTheory.Measure.hausdorffMeasure (k : ℝ) :
        Measure (EuclideanSpace ℝ (Fin k))) (f ⁻¹' T ∩ Metric.ball x.1 r) = 0 := by
    rintro ⟨x, hxK, hinj⟩
    obtain ⟨C, hC_pos, hC_anti⟩ := (fderiv ℝ f x).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.mpr hinj)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hA x (hKA hxK)
    obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.continuousAt_iff.mp
      (hdf_cont.continuousAt (hA.mem_nhds (hKA hxK)))
      ((2 * (C : ℝ))⁻¹) (inv_pos.mpr (by positivity))
    let r : ℝ := min r₁ r₂
    have hball_A : Metric.ball x r ⊆ A := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
    have hanti_ball : AntilipschitzWith (2 * C) ((Metric.ball x r).domRestrict f) := by
      refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
      have hmvt : ‖f v.1 - f u.1 - fderiv ℝ f x (v.1 - u.1)‖ ≤ (2 * (C : ℝ))⁻¹ * ‖v.1 - u.1‖ :=
        (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
          (fun z hz ↦ (hf.differentiableOn one_ne_zero z (hball_A hz)).differentiableAt
            (hA.mem_nhds (hball_A hz)))
          (fun z hz ↦ (dist_eq_norm _ _).symm.le.trans
            (hr₂_bound ((Metric.ball_subset_ball (min_le_right _ _)) hz)).le) u.2 v.2
      have hlin : (C : ℝ)⁻¹ * ‖v.1 - u.1‖ ≤ ‖fderiv ℝ f x (v.1 - u.1)‖ := by
        simpa only [NNReal.coe_inv, dist_eq_norm, ContinuousLinearMap.coe_coe, map_sub] using
          hC_anti.mul_le_dist v.1 u.1
      have htri : ‖fderiv ℝ f x (v.1 - u.1)‖ - ‖f v.1 - f u.1 - fderiv ℝ f x (v.1 - u.1)‖ ≤
          ‖f v.1 - f u.1‖ := by
        have h := norm_sub_norm_le (fderiv ℝ f x (v.1 - u.1))
          (fderiv ℝ f x (v.1 - u.1) - (f v.1 - f u.1))
        rw [norm_sub_rev (fderiv ℝ f x (v.1 - u.1)) (f v.1 - f u.1)] at h
        simpa only [sub_sub_cancel] using h
      have hhalf : (2 * (C : ℝ))⁻¹ * ‖v.1 - u.1‖ ≤ ‖f v.1 - f u.1‖ := by
        have hC_ne : (C : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hC_pos).ne'
        have hid : (C : ℝ)⁻¹ * ‖v.1 - u.1‖ - (2 * (C : ℝ))⁻¹ * ‖v.1 - u.1‖ =
            (2 * (C : ℝ))⁻¹ * ‖v.1 - u.1‖ := by field_simp; ring
        linarith
      change dist u.1 v.1 ≤ (2 * (C : ℝ)) * dist (f u.1) (f v.1)
      rw [dist_comm u.1 v.1, dist_comm (f u.1) (f v.1), dist_eq_norm, dist_eq_norm]
      exact (show ‖v.1 - u.1‖ = (2 * (C : ℝ)) * ((2 * (C : ℝ))⁻¹ * ‖v.1 - u.1‖) by
        field_simp).le.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
    refine ⟨r, lt_min hr₁_pos hr₂_pos, ?_⟩
    let Ssub : Set (Metric.ball x r) := ((↑) : Metric.ball x r → EuclideanSpace ℝ (Fin k)) ⁻¹'
      (f ⁻¹' T)
    have himg : ((↑) : Metric.ball x r → EuclideanSpace ℝ (Fin k)) '' Ssub =
        f ⁻¹' T ∩ Metric.ball x r := by ext z; simp [Ssub, and_comm]
    have hisom : Isometry ((↑) : Metric.ball x r → EuclideanSpace ℝ (Fin k)) := fun _ _ ↦ rfl
    rw [← himg, hisom.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k))]
    have hle := hanti_ball.hausdorffMeasure_preimage_le (d := (k : ℝ)) (Nat.cast_nonneg k) T
    rw [hT0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  choose rx hrx_pos hrx_null using hloc
  obtain ⟨J, hJ_cnt, hJ_union⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : R ↦ Metric.ball x.1 (rx x)) fun _ ↦ Metric.isOpen_ball
  have hsub : f ⁻¹' T ∩ R ⊆ ⋃ x : J, f ⁻¹' T ∩ Metric.ball x.1.1 (rx x.1) :=
    fun y ⟨hyT, hyR⟩ ↦ by
      have hy_mem : y ∈ ⋃ x : R, Metric.ball x.1 (rx x) :=
        mem_iUnion.mpr ⟨⟨y, hyR⟩, Metric.mem_ball_self (hrx_pos ⟨y, hyR⟩)⟩
      rw [← hJ_union] at hy_mem
      obtain ⟨x, hxJ, hyB⟩ := mem_iUnion₂.mp hy_mem
      exact mem_iUnion.mpr ⟨⟨x, hxJ⟩, hyT, hyB⟩
  have : Countable J := hJ_cnt.to_subtype
  rw [isDimNull_iff_hausdorffMeasure_zero hk]
  exact measure_mono_null hsub (MeasureTheory.measure_iUnion_null_iff.mpr fun x ↦ hrx_null x.1)

end DimNull

/-! ### Locally Bounded Forms and Flux-Integrability -/

section LocallyBoundedFlux

/-- A differential `k`-form `ω` on `U ⊆ EuclideanSpace ℝ (Fin n)` is **locally bounded on `U`**
if every point `x ∈ U` admits a ball `Metric.ball x r` (`r > 0`) on which `‖ω y‖` is bounded on
`U ∩ Metric.ball x r`. -/
def IsLocallyBoundedOn {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ∃ M : ℝ, ∀ y ∈ U ∩ Metric.ball x r, ‖ω y‖ ≤ M

/-- Unfolding equivalence for `IsLocallyBoundedOn`. -/
theorem isLocallyBoundedOn_iff {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ} :
    IsLocallyBoundedOn U ω ↔
      ∀ x ∈ U, ∃ r > 0, ∃ M : ℝ, ∀ y ∈ U ∩ Metric.ball x r, ‖ω y‖ ≤ M := Iff.rfl

/-- Every locally bounded form on `U` is bounded on any compact subset `K ⊆ U`. -/
private lemma exists_norm_le_of_isCompact_of_isLocallyBoundedOn {n k : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsLocallyBoundedOn U ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ‖ω y‖ ≤ M := by
  classical
  choose rx hrx_pos Mx hMx using fun x : K ↦ hω x.1 (hKU x.2)
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Metric.ball x.1 (rx x)) (fun _ ↦ Metric.isOpen_ball)
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrx_pos ⟨y, hy⟩)⟩
  refine ⟨∑ x ∈ s, max (Mx x) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hyB⟩ := mem_iUnion₂.mp (hs_cov hy)
  exact ((hMx x y (mem_inter (hKU hy) hyB)).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (f := fun z : K ↦ max (Mx z) 0) (fun z _ ↦ le_max_right (Mx z) 0) hxs)

/-- Converting a `k`-null subset `E ⊆ EuclideanSpace ℝ (Fin k)` (`0 < k`) along `WithLp.ofLp`
yields a Lebesgue-null set in `Fin k → ℝ`. -/
private lemma volume_image_ofLp_eq_zero_of_isDimNull {k : ℕ} (hk : 0 < k)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : IsDimNull k E) :
    (volume : Measure (Fin k → ℝ)) (WithLp.ofLp '' E) = 0 := by
  have hlip : LipschitzWith 1 (@WithLp.ofLp 2 (Fin k → ℝ)) :=
    PiLp.lipschitzWith_ofLp 2 fun _ : Fin k ↦ ℝ
  have hle := hlip.hausdorffMeasure_image_le (d := (Fintype.card (Fin k) : ℝ)) (by positivity) E
  rw [MeasureTheory.hausdorffMeasure_pi_real, Fintype.card_fin,
    (isDimNull_iff_hausdorffMeasure_zero hk).mp hE, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- If a continuous linear map `L : EuclideanSpace ℝ (Fin k) →L[ℝ] F` maps the standard basis to a
linearly independent family, then `L` is injective. -/
private lemma injective_of_linearIndependent_basisFun {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : EuclideanSpace ℝ (Fin k) →L[ℝ] F}
    (hli : LinearIndependent ℝ (fun r ↦ L (EuclideanSpace.basisFun (Fin k) ℝ r))) :
    Function.Injective L := by
  change Function.Injective L.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  by_contra hker_ne
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hv_sum : ∑ r : Fin k, b.repr v r • b r = v := b.sum_repr v
  have hzero_comb : ∑ r : Fin k, b.repr v r • L (b r) = 0 := by
    have hmap : L (∑ r : Fin k, b.repr v r • b r) = ∑ r : Fin k, b.repr v r • L (b r) := by
      simp only [map_sum, map_smul]
    rw [← hmap, hv_sum]; exact LinearMap.mem_ker.mp hv_ker
  have hall_zero := Fintype.linearIndependent_iff.mp hli (b.repr v) hzero_comb
  exact hv_ne (hv_sum ▸ Finset.sum_eq_zero fun r _ ↦ by simp [hall_zero r])

/-- Core face analysis for a locally bounded `k`-form (`0 < k`): for an open set `W ⊆ ℝ^k`, a `C^1`
map `c : W → U` with `boxIccEuc F ⊆ W`, and a `k`-null set `S ⊆ U` containing all discontinuities
of `ω` on `U`, `eucTopFormCoeff (formPullback c ω)` vanishes outside the maximal-rank locus
`R = {t ∈ boxIccEuc F | Injective (fderiv ℝ c t)}`, is continuous a.e. on `Box.Icc F`, and is
Riemann integrable on `F`. -/
private lemma face_pullback_riemann_integrable_of_isDimNull {n k : ℕ} (hk : 0 < k)
    {U : Set (EuclideanSpace ℝ (Fin n))} {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W)
    {F : BoxIntegral.Box (Fin k)} (hFW : boxIccEuc F ⊆ W)
    {c : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiffOn ℝ 1 c W) (hcU : MapsTo c W U)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_bdd : IsLocallyBoundedOn U ω)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_null : IsDimNull k S)
    (hω_cont : ∀ y ∈ U \ S, ContinuousAt ω y) :
    BlockFormIntegrable F (formPullback c ω) ∧
      (∀ x ∈ BoxIntegral.Box.Icc F,
        ¬ Function.Injective (fderiv ℝ c (WithLp.toLp 2 x)) →
          eucTopFormCoeff (formPullback c ω) x = 0) ∧
      (volume : Measure (Fin k → ℝ))
        (WithLp.ofLp '' (c ⁻¹' S ∩ {t ∈ boxIccEuc F | Function.Injective (fderiv ℝ c t)})) = 0 := by
  let h : (Fin k → ℝ) → ℝ := eucTopFormCoeff (formPullback c ω)
  let R : Set (EuclideanSpace ℝ (Fin k)) := {t ∈ boxIccEuc F | Function.Injective (fderiv ℝ c t)}
  have hc_cont : ContinuousOn c W := hc.continuousOn
  have hdc_cont : ContinuousOn (fderiv ℝ c) W := hc.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨Mω, hMω_nn, hMω⟩ := exists_norm_le_of_isCompact_of_isLocallyBoundedOn
    ((isCompact_boxIccEuc F).image_of_continuousOn (hc_cont.mono hFW))
    (hcU.mono_left hFW).image_subset hω_bdd
  obtain ⟨Mc, hMc⟩ := (isCompact_boxIccEuc F).exists_bound_of_continuousOn (hdc_cont.mono hFW)
  have hbound : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc F, ‖h x‖ ≤ C := by
    refine ⟨Mω * (max Mc 0) ^ k, fun x hx ↦ ?_⟩
    have htF : WithLp.toLp 2 x ∈ boxIccEuc F := toLp_mem_boxIccEuc_iff.mpr hx
    have h1 : ‖h x‖ ≤ ‖formPullback c ω (WithLp.toLp 2 x)‖ := by
      dsimp only [h]; rw [eucTopFormCoeff_apply]
      refine ((formPullback c ω (WithLp.toLp 2 x)).le_opNorm
        (EuclideanSpace.basisFun (Fin k) ℝ)).trans_eq ?_
      rw [Finset.prod_eq_one fun r _ ↦ (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 r, mul_one]
    rw [formPullback_def] at h1
    refine h1.trans (((ω (c (WithLp.toLp 2 x))).norm_compContinuousLinearMap_le _).trans ?_)
    rw [Fintype.card_fin]
    exact mul_le_mul (hMω _ (mem_image_of_mem c htF))
      (pow_le_pow_left₀ (norm_nonneg _) ((hMc _ htF).trans (le_max_left _ _)) k)
      (pow_nonneg (norm_nonneg _) k) hMω_nn
  have hvanish : ∀ x ∈ BoxIntegral.Box.Icc F,
      ¬ Function.Injective (fderiv ℝ c (WithLp.toLp 2 x)) → h x = 0 := fun x _ hnot_inj ↦ by
    dsimp only [h]; rw [eucTopFormCoeff_apply, formPullback_apply]
    exact (ω (c (WithLp.toLp 2 x))).toAlternatingMap.map_linearDependent _ fun hli ↦
      hnot_inj (injective_of_linearIndependent_basisFun hli)
  have hnull : (volume : Measure (Fin k → ℝ)) (WithLp.ofLp '' (c ⁻¹' S ∩ R)) = 0 :=
    volume_image_ofLp_eq_zero_of_isDimNull hk
      (isDimNull_preimage_maximalRank_of_contDiffOn hk hW hFW hc hS_null)
  have hcont_out : ∀ x ∈ BoxIntegral.Box.Icc F,
      x ∉ WithLp.ofLp '' (c ⁻¹' S ∩ R) → ContinuousAt h x := fun x hx hnot_mem ↦ by
    let t : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
    have htF : t ∈ boxIccEuc F := toLp_mem_boxIccEuc_iff.mpr hx
    have htW : t ∈ W := hFW htF
    have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous
    have hc_at : ContinuousAt c t := hc_cont.continuousAt (hW.mem_nhds htW)
    have hdc_at : ContinuousAt (fderiv ℝ c) t := hdc_cont.continuousAt (hW.mem_nhds htW)
    by_cases hinj : Function.Injective (fderiv ℝ c t)
    · have hnotS : c t ∉ S := fun hctS ↦ hnot_mem ⟨t, ⟨hctS, htF, hinj⟩, rfl⟩
      have hpb_at : ContinuousAt (formPullback c ω) t := by
        rw [formPullback_fun_def]
        exact (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp
          hdc_at).clm_apply ((hω_cont (c t) ⟨hcU htW, hnotS⟩).comp hc_at)
      have hh_eq : h = fun y ↦ (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin k)) ℝ
          (EuclideanSpace.basisFun (Fin k) ℝ)) (formPullback c ω (WithLp.toLp 2 y)) := by
        funext y; simp [h, eucTopFormCoeff_apply]
      rw [hh_eq]
      exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin k)) ℝ
        (EuclideanSpace.basisFun (Fin k) ℝ)).continuous.continuousAt.comp
        (hpb_at.comp htoLp_cont.continuousAt)
    · obtain ⟨ry, hry_pos, My, hMy⟩ := hω_bdd (c t) (hcU htW)
      have hev_W := htoLp_cont.continuousAt.eventually (hW.mem_nhds htW)
      have hev_ball := (hc_at.comp htoLp_cont.continuousAt).eventually
        (Metric.ball_mem_nhds (c t) hry_pos)
      let e_k := EuclideanSpace.basisFun (Fin k) ℝ
      let e_n := EuclideanSpace.basisFun (Fin n) ℝ
      have hexp : h = fun y : Fin k → ℝ ↦ ∑ I : Fin k ↪o Fin n,
          coordWedgeForm I (fun r ↦ fderiv ℝ c (WithLp.toLp 2 y) (e_k r)) *
            ω (c (WithLp.toLp 2 y)) (fun r ↦ e_n (I r)) := by
        funext y; dsimp only [h]; rw [eucTopFormCoeff_apply, formPullback_apply]
        conv_lhs => rw [form_eq_sum_coordWedgeForm (ω (c (WithLp.toLp 2 y)))]
        simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, mul_comm]; rfl
      have hterm_tendsto (I : Fin k ↪o Fin n) : Tendsto (fun y : Fin k → ℝ ↦
          coordWedgeForm I (fun r ↦ fderiv ℝ c (WithLp.toLp 2 y) (e_k r)) *
            ω (c (WithLp.toLp 2 y)) (fun r ↦ e_n (I r))) (𝓝 x) (𝓝 0) := by
        have hdet_cont : ContinuousAt (fun y : Fin k → ℝ ↦
            coordWedgeForm I (fun r ↦ fderiv ℝ c (WithLp.toLp 2 y) (e_k r))) x :=
          (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin k)) ℝ
            e_k).continuous.continuousAt.comp <|
            (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp
              (hdc_at.comp htoLp_cont.continuousAt)).clm_apply continuousAt_const
        have hdet_zero : coordWedgeForm I (fun r ↦ fderiv ℝ c t (e_k r)) = 0 :=
          (coordWedgeForm I).toAlternatingMap.map_linearDependent _ fun hli ↦
            hinj (injective_of_linearIndependent_basisFun hli)
        have hdet0 : Tendsto (fun y : Fin k → ℝ ↦
            coordWedgeForm I (fun r ↦ fderiv ℝ c (WithLp.toLp 2 y) (e_k r))) (𝓝 x) (𝓝 0) := by
          have ht0 := hdet_cont.tendsto
          rwa [show (fun r ↦ fderiv ℝ c (WithLp.toLp 2 x) (e_k r)) =
            (fun r ↦ fderiv ℝ c t (e_k r)) from rfl, hdet_zero] at ht0
        have hbdd_I : IsBoundedUnder (· ≤ ·) (𝓝 x)
            ((fun z : ℝ ↦ ‖z‖) ∘ fun y : Fin k → ℝ ↦
              ω (c (WithLp.toLp 2 y)) (fun r ↦ e_n (I r))) := by
          refine ⟨max My 0, eventually_map.mpr ?_⟩
          filter_upwards [hev_W, hev_ball] with y hyW hyB
          have h1 := (ω (c (WithLp.toLp 2 y))).le_opNorm (fun r ↦ e_n (I r))
          rw [Finset.prod_eq_one fun r _ ↦ e_n.orthonormal.1 (I r), mul_one] at h1
          exact h1.trans ((hMy _ (mem_inter (hcU hyW) hyB)).trans (le_max_left _ _))
        exact hdet0.zero_mul_isBoundedUnder_le hbdd_I
      rw [ContinuousAt, hvanish x hx hinj, hexp]
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun I _ ↦ hterm_tendsto I
  have hae : ∀ᵐ x ∂(volume.restrict (BoxIntegral.Box.Icc F)),
      ContinuousWithinAt h (BoxIntegral.Box.Icc F) x := by
    rw [ae_iff, Measure.restrict_apply' F.measurableSet_Icc]
    refine measure_mono_null (fun x ⟨hx_not, hx_Icc⟩ ↦ ?_) hnull
    by_contra hx_out
    exact hx_not (hcont_out x hx_Icc hx_out).continuousWithinAt
  refine ⟨?_, hvanish, hnull⟩
  rw [blockFormIntegrable_def]
  exact BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
    BoxIntegral.IntegrationParams.Riemann hbound volume hae

/-- Pullback of `formPullbackWithin A φ η` along `faceInsertionMap B i j` agrees on `B.face i`
with `formPullback (φ ∘ faceInsertionMap B i j) η` when `φ` is `C^1` on open `A ⊇ boxIccEuc B`. -/
private lemma formPullback_comp_faceInsertionMap_eqOn {n k r : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hA : IsOpen A)
    {B : BoxIntegral.Box (Fin (k + 1))} (hBA : boxIccEuc B ⊆ A)
    {φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ A)
    (i : Fin (k + 1)) (j : Fin 2)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ) :
    EqOn (formPullback (φ ∘ faceInsertionMap B i j) η)
      (formPullback (faceInsertionMap B i j) (formPullbackWithin A φ η))
      (boxIccEuc (B.face i)) := fun t ht ↦ by
  have htA : faceInsertionMap B i j t ∈ A := hBA (mapsTo_faceInsertionMap B i j ht)
  have hdiff_φ : DifferentiableAt ℝ φ (faceInsertionMap B i j t) :=
    (hφ.differentiableOn one_ne_zero _ htA).differentiableAt (hA.mem_nhds htA)
  have hdiff_f : DifferentiableAt ℝ (faceInsertionMap B i j) t :=
    (hasFDerivAt_faceInsertionMap B i j t).differentiableAt
  ext v
  rw [formPullback_apply, formPullback_apply,
    formPullbackWithin_eq_formPullback_of_mem_nhds (hA.mem_nhds htA), formPullback_apply]
  simp only [Function.comp_apply, fderiv_comp t hdiff_φ hdiff_f, ContinuousLinearMap.comp_apply]

/-- Any locally bounded `k`-form (`0 < k`) on a subset `U ⊆ ℝ^n` whose set of discontinuities in
`U` is `k`-null is flux-integrable around every point of `U`. -/
theorem isFluxIntegrableAt_of_locallyBounded_isDimNull {n k : ℕ} (hk : 0 < k)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_bdd : IsLocallyBoundedOn U ω)
    (hω_null : IsDimNull k {x ∈ U | ¬ ContinuousAt ω x}) :
    ∀ x ∈ U, IsFluxIntegrableAt U ω x := by
  intro x _
  rw [isFluxIntegrableAt_iff]
  intro A hA φ hφ hφU p _ _ B hBA _
  rw [boundaryBlockIntegrable_def]
  intro i j
  let f_ij := faceInsertionMap B i j
  let W : Set (EuclideanSpace ℝ (Fin k)) := f_ij ⁻¹' A
  have hW : IsOpen W := hA.preimage (contDiff_faceInsertionMap (r := 1) B i j).continuous
  have hFW : boxIccEuc (B.face i) ⊆ W := (mapsTo_faceInsertionMap B i j).mono_right hBA
  have hc_cd : ContDiffOn ℝ 1 (φ ∘ f_ij) W :=
    hφ.comp (contDiff_faceInsertionMap (r := 1) B i j).contDiffOn (mapsTo_preimage f_ij A)
  have hface := (face_pullback_riemann_integrable_of_isDimNull hk hW hFW hc_cd
    (hφU.comp (mapsTo_preimage f_ij A)) hω_bdd hω_null
    fun y ⟨hyU, hy_not⟩ ↦ by_contra fun hnc ↦ hy_not ⟨hyU, hnc⟩).1
  exact (blockFormIntegral_congr (formPullback_comp_faceInsertionMap_eqOn hA hBA hφ i j ω)).1.mp
    hface

end LocallyBoundedFlux

/-! ### Almost-Constant Forms with Null Discontinuities and Point-Discontinuity Witness -/

section AlmostConstantForms

private lemma boundaryBlockIntegral_pullback_eq_zero_of_almostConstant {n k : ℕ} (hk : 0 < k)
    {U S : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUS : IsOpen (U \ S))
    (hS_null : IsDimNull k S)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_bdd : IsLocallyBoundedOn U ω)
    (hω_const : ∃ ω₀ : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ, ∀ x ∈ U \ S, ω x = ω₀)
    {A : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hA : IsOpen A)
    {φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ A)
    (hφU : MapsTo φ A U) {B : BoxIntegral.Box (Fin (k + 1))} (hBA : boxIccEuc B ⊆ A) :
    boundaryBlockIntegrable B (formPullbackWithin A φ ω) ∧
      boundaryBlockIntegral B (formPullbackWithin A φ ω) = 0 := by
  obtain ⟨ω₀, hω₀⟩ := hω_const
  let ωc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ := fun _ ↦ ω₀
  have hcont_US : ∀ y ∈ U \ S, ContinuousAt ω y := fun y hy ↦
    (continuousAt_const : ContinuousAt ωc y).congr_of_eventuallyEq
      (Eventually.mono (hUS.mem_nhds hy) fun z hz ↦ hω₀ z hz)
  have hflux_int := isFluxIntegrableAt_of_locallyBounded_isDimNull hk hω_bdd
    (hS_null.mono fun y ⟨hyU, hnc⟩ ↦ by_contra fun hyS ↦ hnc (hcont_US y ⟨hyU, hyS⟩))
  have hωc_bdd : IsLocallyBoundedOn U ωc := fun _ _ ↦ ⟨1, zero_lt_one, ‖ω₀‖, fun _ _ ↦ le_rfl⟩
  let p₀ : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 B.lower
  have hp₀B : p₀ ∈ boxIccEuc B := toLp_mem_boxIccEuc_iff.mpr B.lower_mem_Icc
  have hbi : boundaryBlockIntegrable B (formPullbackWithin A φ ω) :=
    (isFluxIntegrableAt_iff _ _ _).mp (hflux_int (φ p₀) (hφU (hBA hp₀B)))
      A hA φ hφ hφU p₀ (hBA hp₀B) rfl B hBA hp₀B
  refine ⟨hbi, ?_⟩
  have hbnd_eq : boundaryBlockIntegral B (formPullbackWithin A φ ω) =
      boundaryBlockIntegral B (formPullbackWithin A φ ωc) := by
    rw [boundaryBlockIntegral_def, boundaryBlockIntegral_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    let f_ij := faceInsertionMap B i j
    let W : Set (EuclideanSpace ℝ (Fin k)) := f_ij ⁻¹' A
    have hW : IsOpen W := hA.preimage (contDiff_faceInsertionMap (r := 1) B i j).continuous
    have hFW : boxIccEuc (B.face i) ⊆ W := (mapsTo_faceInsertionMap B i j).mono_right hBA
    have hc_cd : ContDiffOn ℝ 1 (φ ∘ f_ij) W :=
      hφ.comp (contDiff_faceInsertionMap (r := 1) B i j).contDiffOn (mapsTo_preimage f_ij A)
    have hcU : MapsTo (φ ∘ f_ij) W U := hφU.comp (mapsTo_preimage f_ij A)
    have hf_ω := face_pullback_riemann_integrable_of_isDimNull hk hW hFW hc_cd hcU hω_bdd
      hS_null hcont_US
    have hf_ωc := face_pullback_riemann_integrable_of_isDimNull hk hW hFW hc_cd hcU hωc_bdd
      hS_null fun _ _ ↦ continuousAt_const
    rw [← (blockFormIntegral_congr (formPullback_comp_faceInsertionMap_eqOn hA hBA hφ i j ω)).2,
      ← (blockFormIntegral_congr (formPullback_comp_faceInsertionMap_eqOn hA hBA hφ i j ωc)).2,
      blockFormIntegral_def, blockFormIntegral_def]
    have hae_eq : eucTopFormCoeff (formPullback (φ ∘ f_ij) ω) =ᵐ[volume.restrict (B.face i)]
        eucTopFormCoeff (formPullback (φ ∘ f_ij) ωc) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff,
        Measure.restrict_apply' (B.face i).measurableSet_coe]
      refine measure_mono_null (fun z ⟨hne, hz_coe⟩ ↦ ?_) hf_ω.2.2
      have hz_Icc := BoxIntegral.Box.coe_subset_Icc hz_coe
      let tz : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 z
      have htzF : tz ∈ boxIccEuc (B.face i) := toLp_mem_boxIccEuc_iff.mpr hz_Icc
      by_cases hinj : Function.Injective (fderiv ℝ (φ ∘ f_ij) tz)
      · refine ⟨tz, ⟨?_, htzF, hinj⟩, rfl⟩
        by_contra hnotS
        exact hne <| by
          rw [eucTopFormCoeff_apply, eucTopFormCoeff_apply, formPullback_apply,
            formPullback_apply, hω₀ _ ⟨hcU (hFW htzF), hnotS⟩]
      · exact absurd ((hf_ω.2.1 z hz_Icc hinj).trans (hf_ωc.2.1 z hz_Icc hinj).symm) hne
    have hgp₁ := ((blockFormIntegrable_def _ _).mp hf_ω.1).hasIntegral.mono
      BoxIntegral.IntegrationParams.gp_le
    have hgp₂ := ((blockFormIntegrable_def _ _).mp hf_ωc.1).hasIntegral.mono
      BoxIntegral.IntegrationParams.gp_le
    exact (hgp₁.congr_ae hae_eq rfl).unique hgp₂
  have hstokes := (stokes_c1_open_pullback_riemann hU hA hBA hφ hφU
    (ω := ωc) contDiffOn_const).2.2
  have hdωc : extDeriv ωc = 0 := by
    ext y w; rw [extDeriv_apply (differentiableAt_const ω₀) w]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    change (-1 : ℤ) ^ r.val • (fderiv ℝ (fun _ ↦ ω₀ (r.removeNth w)) y) (w r) = 0; simp
  let zeroTop : EuclideanSpace ℝ (Fin (k + 1)) →
      EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℝ := 0
  have hpb_zero : EqOn (formPullbackWithin A φ (0 : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ)) zeroTop (boxIccEuc B) :=
    fun _ _ ↦ by ext w; simp [zeroTop]
  have hint_zero : blockFormIntegral B zeroTop = 0 := by
    rw [blockFormIntegral_def]
    have hcoeff0 : eucTopFormCoeff zeroTop = fun _ ↦ (0 : ℝ) := by
      funext z; simp [zeroTop, eucTopFormCoeff_apply]
    rw [hcoeff0]; exact BoxIntegral.integral_zero
  rw [hbnd_eq, hstokes, hdωc, (blockFormIntegral_congr hpb_zero).2, hint_zero]

/-- If `0 < k`, `U ⊆ ℝ^{k+1}` and `U \ S` are open, `S` is `k`-null, and `ω` is locally bounded on
`U` and equal to a constant form on `U \ S`, then `ω` is boundary-integrable with zero boundary
integral on every `(k + 1)`-box `B` satisfying `boxIccEuc B ⊆ U`. -/
theorem boundaryBlockIntegral_eq_zero_of_almostConstant_isDimNull {k : ℕ} (hk : 0 < k)
    {U S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hU : IsOpen U) (hUS : IsOpen (U \ S))
    (hS_null : IsDimNull k S)
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_bdd : IsLocallyBoundedOn U ω)
    (hω_const : ∃ ω₀ : EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ, ∀ x ∈ U \ S, ω x = ω₀)
    {B : BoxIntegral.Box (Fin (k + 1))} (hBU : boxIccEuc B ⊆ U) :
    boundaryBlockIntegrable B ω ∧ boundaryBlockIntegral B ω = 0 := by
  have hpb := boundaryBlockIntegral_pullback_eq_zero_of_almostConstant hk hU hUS hS_null hω_bdd
    hω_const hU contDiffOn_id (mapsTo_id U) hBU
  have hEq : EqOn (formPullbackWithin U id ω) ω (boxIccEuc B) := fun y hy ↦ by
    ext v; simp [formPullbackWithin_apply, fderivWithin_of_isOpen hU (hBU hy)]
  have hc := boundaryBlockIntegral_congr hEq
  exact ⟨hc.1.mp hpb.1, hc.2.symm.trans hpb.2⟩

/-- **Almost-constant forms with `k`-null discontinuities**: if `0 < k`, `U ⊆ ℝ^n` is open,
`U \ S` is open, `S` is `k`-null, and `ω` is locally bounded on `U` and equal to a constant form
`ω₀` on `U \ S`, then `ω` is derivable everywhere on `U` with `fluxExtDeriv U ω x = 0`. -/
theorem hasFluxExtDerivAt_zero_of_almostConstant_isDimNull {n k : ℕ} (hk : 0 < k)
    {U S : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUS : IsOpen (U \ S))
    (hS_null : IsDimNull k S)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_bdd : IsLocallyBoundedOn U ω)
    (hω_const : ∃ ω₀ : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ, ∀ x ∈ U \ S, ω x = ω₀) :
    ∀ x ∈ U, HasFluxExtDerivAt U ω 0 x ∧ fluxExtDeriv U ω x = 0 := by
  intro x hxU
  have hhas : HasFluxExtDerivAt U ω 0 x := by
    rw [hasFluxExtDerivAt_iff]
    refine ⟨(isFluxIntegrableAt_iff _ _ _).mpr fun A hA φ hφ hφU _ _ _ B hBA _ ↦
        (boundaryBlockIntegral_pullback_eq_zero_of_almostConstant hk hU hUS hS_null hω_bdd
          hω_const hA hφ hφU hBA).1,
      fun _ A hA φ hφ hφU _ _ _ _ ε hε _ _ ↦ ⟨1, zero_lt_one, fun B hBA _ _ _ ↦ by
        rw [(boundaryBlockIntegral_pullback_eq_zero_of_almostConstant hk hU hUS hS_null hω_bdd
          hω_const hA hφ hφU hBA).2]; simpa using hε⟩⟩
  exact ⟨hhas, hhas.fluxExtDeriv_eq hU hxU⟩

/-- Closed-set specialization of `hasFluxExtDerivAt_zero_of_almostConstant_isDimNull`: when `S`
is closed and `k`-null (`0 < k`), any locally bounded `k`-form constant on `U \ S` is derivable
everywhere on `U` with zero flux exterior derivative. -/
theorem hasFluxExtDerivAt_zero_of_almostConstant_isClosed_isDimNull {n k : ℕ} (hk : 0 < k)
    {U S : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hS_closed : IsClosed S)
    (hS_null : IsDimNull k S)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_bdd : IsLocallyBoundedOn U ω)
    (hω_const : ∃ ω₀ : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ, ∀ x ∈ U \ S, ω x = ω₀) :
    ∀ x ∈ U, HasFluxExtDerivAt U ω 0 x ∧ fluxExtDeriv U ω x = 0 :=
  hasFluxExtDerivAt_zero_of_almostConstant_isDimNull hk hU (hU.sdiff hS_closed) hS_null
    hω_bdd hω_const

/-- **Point-discontinuity witness on `ℝ²`**: the `1`-form `ω p = (if p = 0 then 1 else 0) dx¹`
on `EuclideanSpace ℝ (Fin 2)` is discontinuous at `0`, yet is derivable at every point of `ℝ²`
with `fluxExtDeriv Set.univ ω x = 0`. -/
theorem point_discontinuity_oneForm_derivable :
    let I₀ : Fin 1 ↪o Fin 2 :=
      ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        by intro a b; simp [Subsingleton.elim a b]⟩
    let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ := by
      classical exact fun p ↦ (if p = 0 then (1 : ℝ) else 0) • coordWedgeForm I₀
    ¬ ContinuousAt ω 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        HasFluxExtDerivAt Set.univ ω 0 x ∧ fluxExtDeriv Set.univ ω x = 0 := by
  classical
  intro I₀ ω
  refine ⟨fun hcont ↦ ?_, fun x ↦ ?_⟩
  · have hval0 : ω 0 (fun r ↦ EuclideanSpace.basisFun (Fin 2) ℝ (I₀ r)) = 1 := by
      simpa only [ω, ↓reduceIte, one_smul] using coordWedgeForm_basisFun_self I₀
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((continuousAt_iff_basisFun.mp hcont) (fun r ↦ I₀ r)) (1 / 2) (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) := (δ / 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hp_ne : p ≠ 0 := fun hp0 ↦ by
      have h0 : p 0 = 0 := by simp [hp0]
      simp only [p, PiLp.smul_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at h0; linarith
    have hp_dist : dist p 0 < δ := by
      rw [dist_zero_right]
      simp only [p, norm_smul, Real.norm_of_nonneg (half_pos hδ).le,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one]
      exact half_lt_self hδ
    have hlt := hball hp_dist
    rw [Real.dist_eq, show ω p (fun r ↦ EuclideanSpace.basisFun (Fin 2) ℝ (I₀ r)) = 0 by
      simp [ω, hp_ne], hval0] at hlt
    norm_num at hlt
  · have hnull : IsDimNull 1
        ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) := fun ε hε ↦
      ⟨fun _ ↦ 0, fun i ↦ (ε / 4) * (1 / 2) ^ i, fun _ ↦ by positivity,
        fun y hy ↦ by
          rw [mem_singleton_iff.mp hy]
          exact mem_iUnion.mpr ⟨0, Metric.mem_ball_self (by positivity)⟩,
        by simpa only [pow_one] using summable_geometric_two.mul_left (ε / 4),
        by simp only [pow_one, tsum_mul_left, tsum_geometric_two]; linarith⟩
    have hbdd : IsLocallyBoundedOn Set.univ ω := fun _ _ ↦
      ⟨1, zero_lt_one, ‖coordWedgeForm I₀‖, fun _ _ ↦ by dsimp only [ω]; split_ifs <;> simp⟩
    have hconst : ∃ ω₀, ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0}, ω z = ω₀ :=
      ⟨0, fun z hz ↦ by simp [ω, show z ≠ 0 from hz.2]⟩
    exact hasFluxExtDerivAt_zero_of_almostConstant_isClosed_isDimNull one_pos isOpen_univ
      isClosed_singleton hnull hbdd hconst x (mem_univ x)

end AlmostConstantForms

end Papers.arxiv_2510_00999

end
