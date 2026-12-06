module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_04780.OrbitsAndRank
public import Papers.arxiv_2507_04780.PrefixCodes

import Mathlib.Algebra.Order.Round

/-!
# Nearest-Neighbor Density Reconstruction and Outlier Complexity Bounds

Formalization of Approach 2 (nearest-neighbor-based retrodiction) and the algorithmic-information
outlier analysis from Sections VI.A–VI.B of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and
Houman Owhadi, *Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach*,
`arXiv:2507.04780v2` (`main_PhysD_revision.tex`), under standard Lean axioms.

## Main declarations

* Nearest-neighbor distance and unique recovery (Section VI.A):
  `Papers.arxiv_2507_04780.nnDist`,
  `Papers.arxiv_2507_04780.exists_mem_erase_nnDist_eq`,
  `Papers.arxiv_2507_04780.nnDist_pos`,
  `Papers.arxiv_2507_04780.dist_lt_dist_of_dist_lt_nnDist_half`,
  `Papers.arxiv_2507_04780.eq_of_forall_dist_le_of_dist_lt_nnDist_half`,
  `Papers.arxiv_2507_04780.dyadicRound`,
  `Papers.arxiv_2507_04780.dyadicQuantize`,
  `Papers.arxiv_2507_04780.dist_dyadicQuantize_le`,
  `Papers.arxiv_2507_04780.dist_dyadicQuantize_lt_dist_of_lt`,
  `Papers.arxiv_2507_04780.dyadicCellCode`,
  `Papers.arxiv_2507_04780.dyadicCellCenter`,
  `Papers.arxiv_2507_04780.injOn_dyadicCellCode_of_lt_nnDist_half`.
* Nearest-neighbor density weight, posterior, code length, and ranking equivalence (Section VI.A):
  `Papers.arxiv_2507_04780.nnWeight`,
  `Papers.arxiv_2507_04780.nnPosterior`,
  `Papers.arxiv_2507_04780.sum_nnPosterior_eq_one`,
  `Papers.arxiv_2507_04780.densityCodeLength_nnWeight_eq`,
  `Papers.arxiv_2507_04780.exists_isPrefixFreeCode_nnWeight`,
  `Papers.arxiv_2507_04780.nnDist_gt_iff_inv_rpow_lt`,
  `Papers.arxiv_2507_04780.strictRank_neg_nnDist_eq_densityCodeLength`,
  `Papers.arxiv_2507_04780.tieBrokenRank_neg_nnDist_eq_densityCodeLength`.
* Kolmogorov complexity and outlier analysis (Section VI.B, Eqs. 29–30):
  `Papers.arxiv_2507_04780.outlierWord`,
  `Papers.arxiv_2507_04780.outlierItemComplexity`,
  `Papers.arxiv_2507_04780.prefixComplexityNat_le_logb_add_two_logb`,
  `Papers.arxiv_2507_04780.outlierItemComplexity_le_of_code`,
  `Papers.arxiv_2507_04780.outlierItemComplexity_le_of_computable`,
  `Papers.arxiv_2507_04780.outlierItemComplexity_le_logb_of_code`,
  `Papers.arxiv_2507_04780.outlierItemComplexity_le_logb_of_computable`.
* Non-converse counterexample (Section VI.B):
  `Papers.arxiv_2507_04780.nonConverseSet`,
  `Papers.arxiv_2507_04780.nnDist_nonConverseSet_zero`,
  `Papers.arxiv_2507_04780.nnDist_nonConverseSet_ten`,
  `Papers.arxiv_2507_04780.strictRank_nonConverseSet_zero`,
  `Papers.arxiv_2507_04780.exists_nonConverse_lowComplexity_nonOutlier`.

## Source correspondence

In `main_PhysD_revision.tex` (`arXiv:2507.04780v2`, Section VI):
* Section VI.A (lines 1051–1076): nearest-neighbor distance $S^i$, spatial density estimate
  $\rho(x^i) \propto (S^i)^{-d}$, crude quantization $\hat{x}$ with unique nearest-neighbor
  recovery inside $B(x, S^i / 2)$ and $\approx \log_2(1/S^i)$ bits per dimension, posterior
  $p_{x^r} = c^{-1}(S^r)^d$, code length $d \log_2(1/S^1) + \log_2 c$, and rank ordering.
* Section VI.B (lines 1089–1108), Eqs. (29)–(30): outlier-rank complexity bound
  $K(s^i) \le K(h(s^i)) + K(S) + O(1)$, logarithmic approximation $K(s^i) \lesssim \log_2 h(s^i)$,
  and non-converse counterexamples of low-complexity non-outliers.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

open Computability InformationTheory Set
open scoped BigOperators

section NearestNeighborDistance

noncomputable section

/-- Nearest-neighbor distance from `x` to `C \ {x}` in a pseudometric space (returning `0` when
`C \ {x}` is empty). -/
@[nolint defsWithUnderscore]
def nnDist {E : Type*} [PseudoMetricSpace E] (C : Finset E) (x : E) : ℝ := by
  classical exact if h : (C.erase x).Nonempty then (C.erase x).inf' h (fun z ↦ dist x z) else 0

/-- Definitional unfolding of `nnDist`. -/
lemma nnDist_def {E : Type*} [PseudoMetricSpace E] (C : Finset E) (x : E) :
    nnDist C x =
      by classical exact
        if h : (C.erase x).Nonempty then (C.erase x).inf' h (fun z ↦ dist x z) else 0 := by rfl

/-- `nnDist` is always nonnegative. -/
lemma nnDist_nonneg {E : Type*} [PseudoMetricSpace E] (C : Finset E) (x : E) :
    0 ≤ nnDist C x := by
  classical
  rw [nnDist_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun _ _ ↦ dist_nonneg
  · exact le_rfl

/-- At a singleton `{x}`, `nnDist {x} x = 0`. -/
@[simp] lemma nnDist_singleton {E : Type*} [PseudoMetricSpace E] (x : E) :
    nnDist ({x} : Finset E) x = 0 := by
  classical
  rw [nnDist_def]
  simp

/-- For any other point `z ∈ C` (`z ≠ x`), `nnDist C x ≤ dist x z`. -/
lemma nnDist_le_dist {E : Type*} [PseudoMetricSpace E] {C : Finset E} {x z : E}
    (hz : z ∈ C) (hne : z ≠ x) : nnDist C x ≤ dist x z := by
  classical
  have hmem : z ∈ C.erase x := Finset.mem_erase.mpr ⟨hne, hz⟩
  have hne_set : (C.erase x).Nonempty := ⟨z, hmem⟩
  simp only [nnDist_def, hne_set, ↓reduceDIte]
  exact Finset.inf'_le (fun w ↦ dist x w) hmem

/-- When `x ∈ C` and `2 ≤ C.card`, `nnDist C x` is attained by some `z ∈ C` with `z ≠ x`. -/
theorem exists_mem_erase_nnDist_eq {E : Type*} [PseudoMetricSpace E] {C : Finset E} {x : E}
    (hx : x ∈ C) (hcard : 2 ≤ C.card) : ∃ z ∈ C, z ≠ x ∧ nnDist C x = dist x z := by
  classical
  have hpos : 0 < (C.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  have hne : (C.erase x).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨z, hz_mem, hz_eq⟩ := Finset.exists_mem_eq_inf' hne (fun w ↦ dist x w)
  rcases Finset.mem_erase.mp hz_mem with ⟨hzne, hzC⟩
  refine ⟨z, hzC, hzne, ?_⟩
  simp only [nnDist_def, hne, ↓reduceDIte, hz_eq]

/-- In a metric space, `0 < nnDist C x` whenever `x ∈ C` and `2 ≤ C.card`. -/
theorem nnDist_pos {E : Type*} [MetricSpace E] {C : Finset E} {x : E}
    (hx : x ∈ C) (hcard : 2 ≤ C.card) : 0 < nnDist C x := by
  obtain ⟨z, _, hzne, hdist⟩ := exists_mem_erase_nnDist_eq hx hcard
  rw [hdist]
  exact dist_pos.mpr hzne.symm

/-- Crude-approximation separation: if `dist xHat x < nnDist C x / 2`, then `x` is strictly closer
to `xHat` than every other point `z ∈ C \ {x}`. -/
theorem dist_lt_dist_of_dist_lt_nnDist_half {E : Type*} [PseudoMetricSpace E] {C : Finset E}
    {x xHat z : E} (happrox : dist xHat x < nnDist C x / 2) (hz : z ∈ C) (hne : z ≠ x) :
    dist xHat x < dist xHat z := by
  have hnn : nnDist C x ≤ dist x z := nnDist_le_dist hz hne
  have htri : dist x z ≤ dist xHat x + dist xHat z := by
    simpa [dist_comm] using dist_triangle x xHat z
  linarith

/-- Unique nearest-neighbor identification: if `x ∈ C` and `dist xHat x < nnDist C x / 2`, then
`x` is the unique minimizer of `dist xHat ·` over `C`. -/
theorem eq_of_forall_dist_le_of_dist_lt_nnDist_half {E : Type*} [PseudoMetricSpace E]
    {C : Finset E} {x xHat y : E} (hx : x ∈ C) (happrox : dist xHat x < nnDist C x / 2)
    (hy : y ∈ C) (hmin : ∀ z ∈ C, dist xHat y ≤ dist xHat z) : y = x := by
  by_contra hne
  have hlt := dist_lt_dist_of_dist_lt_nnDist_half happrox hy hne
  have hle := hmin x hx
  linarith

/-- Rounding a real number `t` to the nearest dyadic grid point in `2⁻ᵏ ℤ`. -/
@[nolint defsWithUnderscore] def dyadicRound (k : ℕ) (t : ℝ) : ℝ :=
  (round (t * (2 : ℝ) ^ k) : ℝ) * (2 : ℝ)⁻¹ ^ k

/-- Definitional unfolding of `dyadicRound`. -/
lemma dyadicRound_def (k : ℕ) (t : ℝ) :
    dyadicRound k t = (round (t * (2 : ℝ) ^ k) : ℝ) * (2 : ℝ)⁻¹ ^ k := by rfl

/-- Coordinatewise dyadic rounding error is at most `2⁻¹ ^ (k + 1)`. -/
theorem abs_dyadicRound_sub_le (k : ℕ) (t : ℝ) :
    |dyadicRound k t - t| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  have hpow : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hsub : dyadicRound k t - t = ((round (t * (2 : ℝ) ^ k) : ℝ) - t * (2 : ℝ) ^ k) *
      (2 : ℝ)⁻¹ ^ k := by
    rw [dyadicRound_def, sub_mul, mul_assoc, hpow, mul_one]
  have hround : |(round (t * (2 : ℝ) ^ k) : ℝ) - t * (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) := by
    simpa [abs_sub_comm] using abs_sub_round (t * (2 : ℝ) ^ k)
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
  calc
    |(round (t * (2 : ℝ) ^ k) : ℝ) - t * (2 : ℝ) ^ k| * (2 : ℝ)⁻¹ ^ k
      ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right hround (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ', one_div]

/-- Dyadic grid quantization in `EuclideanSpace ℝ (Fin d)` at precision `k` bits per coordinate. -/
@[nolint defsWithUnderscore] def dyadicQuantize {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ dyadicRound k (x i)

/-- Definitional unfolding of `dyadicQuantize`. -/
lemma dyadicQuantize_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuantize k x = (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ dyadicRound k (x i) := by
  rfl

/-- Coordinate evaluation of `dyadicQuantize`. -/
@[simp, grind =] lemma dyadicQuantize_apply {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : dyadicQuantize k x i = dyadicRound k (x i) := by
  simp [dyadicQuantize_def]

/-- Euclidean quantization error bound: `dist (dyadicQuantize k x) x ≤ √d * 2⁻¹ ^ (k + 1)`. -/
theorem dist_dyadicQuantize_le {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dist (dyadicQuantize k x) x ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (dyadicQuantize k x i) (x i) ^ 2 ≤
      (d : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
    calc
      ∑ i : Fin d, dist (dyadicQuantize k x i) (x i) ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [dyadicQuantize_apply, Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_dyadicRound_sub_le k (x i)) 2
      _ = (d : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc
    Real.sqrt (∑ i : Fin d, dist (dyadicQuantize k x i) (x i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

/-- Unique recovery of `x ∈ C` in `EuclideanSpace ℝ (Fin d)` from its dyadic quantization at any
grid precision `k` satisfying `√d * 2⁻¹ ^ (k + 1) < nnDist C x / 2`. -/
theorem dist_dyadicQuantize_lt_dist_of_lt {d : ℕ} (k : ℕ)
    {C : Finset (EuclideanSpace ℝ (Fin d))} {x z : EuclideanSpace ℝ (Fin d)}
    (hprec : Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) < nnDist C x / 2)
    (hz : z ∈ C) (hne : z ≠ x) :
    dist (dyadicQuantize k x) x < dist (dyadicQuantize k x) z :=
  dist_lt_dist_of_dist_lt_nnDist_half ((dist_dyadicQuantize_le k x).trans_lt hprec) hz hne

/-- Precision equivalence: `√d * 2⁻¹ ^ (k + 1) < s / 2` iff
`log₂(1 / s) + (1 / 2) log₂ d < k` (for `0 < d` and `0 < s`). -/
theorem dyadicQuantize_threshold_iff {d k : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) < s / 2 ↔
      Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d < (k : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlhs : Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) = (Real.sqrt d / (2 : ℝ) ^ k) / 2 := by
    rw [pow_succ', inv_pow]; ring
  have hratio_pos : 0 < Real.sqrt d / s := div_pos hsq_pos hs
  have hstep1 : (Real.sqrt d / (2 : ℝ) ^ k) / 2 < s / 2 ↔ Real.sqrt d / s < (2 : ℝ) ^ k := by
    rw [div_lt_div_iff_of_pos_right zero_lt_two, div_lt_iff₀ h2k_pos, div_lt_iff₀ hs, mul_comm s]
  have hstep2 : Real.sqrt d / s < (2 : ℝ) ^ k ↔ Real.logb 2 (Real.sqrt d / s) < (k : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.logb_lt_iff_lt_rpow (by norm_num) hratio_pos]
  have hlog : Real.logb 2 (Real.sqrt d / s) =
      Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d := by
    rw [div_eq_mul_inv, mul_comm, ← one_div, Real.logb_mul (one_div_pos.mpr hs).ne' hsq_pos.ne',
      Real.sqrt_eq_rpow]
    simp only [Real.logb, Real.log_rpow hd_pos, mul_div_assoc]
  rw [hlhs, hstep1, hstep2, hlog]

/-- Existence of a dyadic precision `k` achieving `√d * 2⁻¹ ^ (k + 1) < s / 2` with
`k ≤ max 0 (log₂(1 / s) + (1 / 2) log₂ d) + 1`. -/
theorem exists_dyadicPrecision_le {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ k : ℕ, Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) < s / 2 ∧
      (k : ℝ) ≤ max 0 (Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d) + 1 := by
  let t : ℝ := max 0 (Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d)
  let k : ℕ := Nat.floor t + 1
  have hk_gt : Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d < (k : ℝ) := by
    have hlt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hle : Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d ≤ t := le_max_right 0 _
    push_cast [k]
    linarith
  have hk_le : (k : ℝ) ≤ t + 1 := by
    push_cast [k]
    linarith [Nat.floor_le (le_max_left 0 (Real.logb 2 (1 / s) + (1 / 2 : ℝ) * Real.logb 2 d))]
  exact ⟨k, (dyadicQuantize_threshold_iff hd hs).mpr hk_gt, hk_le⟩

/-- `d * k`-bit cell code `(Fin d → Fin (2 ^ k))` of a point `x : EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def dyadicCellCode {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin (2 ^ k) :=
  fun i ↦ ⟨min (Nat.floor (x i * (2 : ℝ) ^ k)) (2 ^ k - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt Nat.one_le_two_pow zero_lt_one)⟩

/-- Definitional unfolding of `dyadicCellCode`. -/
lemma dyadicCellCode_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (dyadicCellCode k x i : ℕ) = min (Nat.floor (x i * (2 : ℝ) ^ k)) (2 ^ k - 1) := by rfl

private lemma card_dyadicCellCode_space (d k : ℕ) :
    Fintype.card (Fin d → Fin (2 ^ k)) = 2 ^ (d * k) := by
  simp [Fintype.card_fin, pow_mul']

/-- Cell-center reconstruction in `EuclideanSpace ℝ (Fin d)` from a `d * k`-bit code. -/
@[nolint defsWithUnderscore] def dyadicCellCenter {d : ℕ} (k : ℕ) (code : Fin d → Fin (2 ^ k)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ ((code i : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ k

/-- Definitional unfolding of `dyadicCellCenter`. -/
lemma dyadicCellCenter_def {d : ℕ} (k : ℕ) (code : Fin d → Fin (2 ^ k)) (i : Fin d) :
    dyadicCellCenter k code i = ((code i : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ k := by
  simp [dyadicCellCenter]

/-- On `[0, 1)^d`, reconstructing `x` via its `d * k`-bit cell center incurs Euclidean error at
most `√d * 2⁻¹ ^ (k + 1)`. -/
theorem dist_dyadicCellCenter_dyadicCellCode_le {d : ℕ} (k : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, 0 ≤ x i ∧ x i < 1) :
    dist (dyadicCellCenter k (dyadicCellCode k x)) x ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) := by
  rw [EuclideanSpace.dist_eq]
  have hpow : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hcoord : ∀ i : Fin d,
      |dyadicCellCenter k (dyadicCellCode k x) i - x i| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
    intro i
    have hmul_nonneg : 0 ≤ x i * (2 : ℝ) ^ k := mul_nonneg (hx i).1 (by positivity)
    have hmul_lt : x i * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_right (hx i).2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
    have hfloor_lt : Nat.floor (x i * (2 : ℝ) ^ k) < 2 ^ k := (Nat.floor_lt hmul_nonneg).mpr hmul_lt
    have hcode_eq : (dyadicCellCode k x i : ℕ) = Nat.floor (x i * (2 : ℝ) ^ k) := by
      rw [dyadicCellCode_def]
      exact min_eq_left (Nat.le_pred_of_lt hfloor_lt)
    have hle_fl : ((Nat.floor (x i * (2 : ℝ) ^ k) : ℕ) : ℝ) ≤ x i * (2 : ℝ) ^ k :=
      Nat.floor_le hmul_nonneg
    have hlt_fl : x i * (2 : ℝ) ^ k < ((Nat.floor (x i * (2 : ℝ) ^ k) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsub : dyadicCellCenter k (dyadicCellCode k x) i - x i =
        (((dyadicCellCode k x i : ℕ) : ℝ) + 1 / 2 - x i * (2 : ℝ) ^ k) * (2 : ℝ)⁻¹ ^ k := by
      rw [dyadicCellCenter_def, sub_mul, mul_assoc, hpow, mul_one]
    have habs : |((dyadicCellCode k x i : ℕ) : ℝ) + 1 / 2 - x i * (2 : ℝ) ^ k| ≤ 1 / 2 := by
      rw [hcode_eq, abs_le]
      constructor <;> linarith
    rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
    calc
      |((dyadicCellCode k x i : ℕ) : ℝ) + 1 / 2 - x i * (2 : ℝ) ^ k| * (2 : ℝ)⁻¹ ^ k
        ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right habs (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ', one_div]
  have hsum : ∑ i : Fin d, dist (dyadicCellCenter k (dyadicCellCode k x) i) (x i) ^ 2 ≤
      (d : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
    calc
      ∑ i : Fin d, dist (dyadicCellCenter k (dyadicCellCode k x) i) (x i) ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc
    Real.sqrt (∑ i : Fin d, dist (dyadicCellCenter k (dyadicCellCode k x) i) (x i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

/-- On `[0, 1)^d`, if `√d * 2⁻¹ ^ (k + 1) < nnDist C x / 2` for every `x ∈ C`, then the
`d * k`-bit cell code `dyadicCellCode k` is injective on `C` and its decoded cell center uniquely
identifies each `x ∈ C` as the nearest neighbor in `C`. -/
theorem injOn_dyadicCellCode_of_lt_nnDist_half {d : ℕ} (k : ℕ)
    {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hcube : ∀ x ∈ C, ∀ i : Fin d, 0 ≤ x i ∧ x i < 1)
    (hprec : ∀ x ∈ C, Real.sqrt d * (2 : ℝ)⁻¹ ^ (k + 1) < nnDist C x / 2) :
    Set.InjOn (dyadicCellCode k) (C : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ x ∈ C, ∀ z ∈ C, z ≠ x →
        dist (dyadicCellCenter k (dyadicCellCode k x)) x <
          dist (dyadicCellCenter k (dyadicCellCode k x)) z := by
  have huniq : ∀ x ∈ C, ∀ z ∈ C, z ≠ x →
      dist (dyadicCellCenter k (dyadicCellCode k x)) x <
        dist (dyadicCellCenter k (dyadicCellCode k x)) z := by
    intro x hx z hz hne
    have happrox : dist (dyadicCellCenter k (dyadicCellCode k x)) x < nnDist C x / 2 :=
      (dist_dyadicCellCenter_dyadicCellCode_le k (hcube x hx)).trans_lt (hprec x hx)
    exact dist_lt_dist_of_dist_lt_nnDist_half happrox hz hne
  refine ⟨fun x hx y hy heq ↦ ?_, huniq⟩
  by_contra hne
  have h1 := huniq x hx y hy (Ne.symm hne)
  have h2 := huniq y hy x hx hne
  rw [heq] at h1
  linarith

end

end NearestNeighborDistance

section NearestNeighborDensity

noncomputable section

/-- Nearest-neighbor unnormalized weight `(nnDist C x) ^ d` (inverse to estimated spatial density
`(nnDist C x)⁻¹ ^ d`). -/
@[nolint defsWithUnderscore]
def nnWeight {E : Type*} [PseudoMetricSpace E] (d : ℝ) (C : Finset E) (x : E) : ℝ :=
  (nnDist C x) ^ d

/-- Definitional unfolding of `nnWeight`. -/
lemma nnWeight_def {E : Type*} [PseudoMetricSpace E] (d : ℝ) (C : Finset E) (x : E) :
    nnWeight d C x = (nnDist C x) ^ d := by rfl

/-- Normalized nearest-neighbor posterior probability
`p_x = (nnDist C x) ^ d / ∑_{z ∈ C} (nnDist C z) ^ d`. -/
@[nolint defsWithUnderscore]
def nnPosterior {E : Type*} [PseudoMetricSpace E] (d : ℝ) (C : Finset E) (x : E) : ℝ :=
  densityPosterior C (nnWeight d C) x

/-- Definitional unfolding of `nnPosterior`. -/
lemma nnPosterior_def {E : Type*} [PseudoMetricSpace E] (d : ℝ) (C : Finset E) (x : E) :
    nnPosterior d C x = densityPosterior C (nnWeight d C) x := by rfl

/-- On a metric space with `2 ≤ C.card`, `nnWeight d C x > 0` for every `x ∈ C`. -/
lemma nnWeight_pos {E : Type*} [MetricSpace E] {C : Finset E} (hcard : 2 ≤ C.card)
    (d : ℝ) {x : E} (hx : x ∈ C) : 0 < nnWeight d C x := by
  rw [nnWeight_def]
  exact Real.rpow_pos_of_pos (nnDist_pos hx hcard) d

/-- On a metric space with `2 ≤ C.card`, `nnPosterior d C x > 0` for every `x ∈ C`. -/
lemma nnPosterior_pos_of_mem {E : Type*} [MetricSpace E] {C : Finset E} (hcard : 2 ≤ C.card)
    (d : ℝ) {x : E} (hx : x ∈ C) : 0 < nnPosterior d C x :=
  densityPosterior_pos_of_mem (fun _ hz ↦ nnWeight_pos hcard d hz) hx

/-- Normalization of `nnPosterior`: on a metric space with `2 ≤ C.card`,
`∑ x ∈ C, nnPosterior d C x = 1`. -/
theorem sum_nnPosterior_eq_one {E : Type*} [MetricSpace E] {C : Finset E} (hcard : 2 ≤ C.card)
    (d : ℝ) : ∑ x ∈ C, nnPosterior d C x = 1 := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  exact sum_densityPosterior_eq_one hne fun _ hz ↦ nnWeight_pos hcard d hz

/-- Exact nearest-neighbor density code length formula:
`densityCodeLength C (nnWeight d C) x =`
`d * log₂(1 / nnDist C x) + log₂(∑ z ∈ C, (nnDist C z) ^ d)`. -/
theorem densityCodeLength_nnWeight_eq {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) (d : ℝ) {x : E} (hx : x ∈ C) :
    densityCodeLength C (nnWeight d C) x =
      d * Real.logb 2 (1 / nnDist C x) + Real.logb 2 (∑ z ∈ C, (nnDist C z) ^ d) := by
  have hS_pos : 0 < nnDist C x := nnDist_pos hx hcard
  have hw_pos : ∀ z ∈ C, 0 < nnWeight d C z := fun _ hz ↦ nnWeight_pos hcard d hz
  have hsum_pos : 0 < ∑ z ∈ C, nnWeight d C z := Finset.sum_pos hw_pos ⟨x, hx⟩
  have hinv_eq : (nnWeight d C x)⁻¹ = (1 / nnDist C x) ^ d := by
    rw [nnWeight_def, ← Real.inv_rpow hS_pos.le, one_div]
  have hsum_eq : ∑ z ∈ C, nnWeight d C z = ∑ z ∈ C, (nnDist C z) ^ d := rfl
  rw [densityCodeLength_def, densityPosterior_of_mem _ hx, inv_div, div_eq_mul_inv, mul_comm,
    hinv_eq, Real.logb_mul (Real.rpow_pos_of_pos (one_div_pos.mpr hS_pos) d).ne' hsum_pos.ne',
    hsum_eq]
  simp only [Real.logb, Real.log_rpow (one_div_pos.mpr hS_pos), mul_div_assoc]

/-- Existence of an injective prefix-free binary code on `↥C` realizing ceiling lengths
`⌈densityCodeLength C (nnWeight d C) x⌉₊` with `< 1` bit rounding loss at every candidate. -/
theorem exists_isPrefixFreeCode_nnWeight {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) (d : ℝ) :
    ∃ c : ↥C → List Bool, IsPrefixFreeCode c ∧
      ∀ x : ↥C,
        (c x).length = ⌈densityCodeLength C (nnWeight d C) x.1⌉₊ ∧
          ((c x).length : ℝ) < densityCodeLength C (nnWeight d C) x.1 + 1 :=
  exists_isPrefixFreeCode_densityCodeLength (Finset.card_pos.mp (by omega))
    fun _ hz ↦ nnWeight_pos hcard d hz

/-- For `d > 0` and `x, y ∈ C` (`2 ≤ C.card`), larger nearest-neighbor distance corresponds
bijectively to strictly smaller spatial density `(nnDist C ·)⁻¹ ^ d`. -/
theorem nnDist_gt_iff_inv_rpow_lt {E : Type*} [MetricSpace E] {C : Finset E} (hcard : 2 ≤ C.card)
    {d : ℝ} (hd : 0 < d) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    nnDist C y < nnDist C x ↔ (nnDist C x)⁻¹ ^ d < (nnDist C y)⁻¹ ^ d := by
  have hx_pos : 0 < nnDist C x := nnDist_pos hx hcard
  have hy_pos : 0 < nnDist C y := nnDist_pos hy hcard
  rw [Real.rpow_lt_rpow_iff (inv_pos.mpr hx_pos).le (inv_pos.mpr hy_pos).le hd,
    inv_lt_inv₀ hx_pos hy_pos]

/-- For `d > 0` and `x, y ∈ C` (`2 ≤ C.card`), strictly smaller spatial density corresponds to
strictly smaller nearest-neighbor density code length. -/
theorem inv_rpow_lt_iff_densityCodeLength_nnWeight_lt {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    (nnDist C x)⁻¹ ^ d < (nnDist C y)⁻¹ ^ d ↔
      densityCodeLength C (nnWeight d C) x < densityCodeLength C (nnWeight d C) y := by
  have hx_pos : 0 < nnDist C x := nnDist_pos hx hcard
  have hy_pos : 0 < nnDist C y := nnDist_pos hy hcard
  rw [densityCodeLength_nnWeight_eq hcard d hx, densityCodeLength_nnWeight_eq hcard d hy,
    add_lt_add_iff_right, mul_lt_mul_iff_right₀ hd,
    Real.logb_lt_logb_iff (by norm_num) (one_div_pos.mpr hx_pos) (one_div_pos.mpr hy_pos),
    one_div, one_div, inv_lt_inv₀ hx_pos hy_pos,
    Real.rpow_lt_rpow_iff (inv_pos.mpr hx_pos).le (inv_pos.mpr hy_pos).le hd,
    inv_lt_inv₀ hx_pos hy_pos]

/-- For `d > 0` and `x, y ∈ C` (`2 ≤ C.card`), larger nearest-neighbor distance corresponds
equivalently to smaller density code length. -/
theorem nnDist_gt_iff_densityCodeLength_nnWeight_lt {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    nnDist C y < nnDist C x ↔
      densityCodeLength C (nnWeight d C) x < densityCodeLength C (nnWeight d C) y :=
  (nnDist_gt_iff_inv_rpow_lt hcard hd hx hy).trans
    (inv_rpow_lt_iff_densityCodeLength_nnWeight_lt hcard hd hx hy)

/-- `strictRank` under decreasing nearest-neighbor distance equals `strictRank` under estimated
spatial density `(nnDist C ·)⁻¹ ^ d`. -/
theorem strictRank_neg_nnDist_eq_inv_rpow {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x : E} (hx : x ∈ C) :
    strictRank C (fun z ↦ -nnDist C z) x = strictRank C (fun z ↦ (nnDist C z)⁻¹ ^ d) x := by
  classical
  rw [strictRank_def, strictRank_def]
  congr 2
  ext z
  simp only [Finset.mem_filter, neg_lt_neg_iff]
  exact and_congr_right fun hz ↦ nnDist_gt_iff_inv_rpow_lt hcard hd hz hx

/-- `strictRank` under decreasing nearest-neighbor distance equals `strictRank` under density
code length `densityCodeLength C (nnWeight d C)`. -/
theorem strictRank_neg_nnDist_eq_densityCodeLength {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x : E} (hx : x ∈ C) :
    strictRank C (fun z ↦ -nnDist C z) x =
      strictRank C (densityCodeLength C (nnWeight d C)) x := by
  classical
  rw [strictRank_def, strictRank_def]
  congr 2
  ext z
  simp only [Finset.mem_filter, neg_lt_neg_iff]
  exact and_congr_right fun hz ↦ nnDist_gt_iff_densityCodeLength_nnWeight_lt hcard hd hz hx

private lemma nnDist_eq_iff_inv_rpow_eq {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    -nnDist C x = -nnDist C y ↔ (nnDist C x)⁻¹ ^ d = (nnDist C y)⁻¹ ^ d := by
  constructor
  · intro h
    have heq : nnDist C x = nnDist C y := neg_inj.mp h
    rw [heq]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne (fun hxy ↦ hne (congrArg Neg.neg hxy)) with hlt | hgt
    · exact ((nnDist_gt_iff_inv_rpow_lt hcard hd hy hx).mp hlt).ne' h
    · exact ((nnDist_gt_iff_inv_rpow_lt hcard hd hx hy).mp hgt).ne h

private lemma nnDist_eq_iff_densityCodeLength_eq {E : Type*} [MetricSpace E] {C : Finset E}
    (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    -nnDist C x = -nnDist C y ↔
      densityCodeLength C (nnWeight d C) x = densityCodeLength C (nnWeight d C) y := by
  constructor
  · intro h
    have heq : nnDist C x = nnDist C y := neg_inj.mp h
    rw [densityCodeLength_nnWeight_eq hcard d hx, densityCodeLength_nnWeight_eq hcard d hy, heq]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne (fun hxy ↦ hne (congrArg Neg.neg hxy)) with hlt | hgt
    · exact ((nnDist_gt_iff_densityCodeLength_nnWeight_lt hcard hd hy hx).mp hlt).ne' h
    · exact ((nnDist_gt_iff_densityCodeLength_nnWeight_lt hcard hd hx hy).mp hgt).ne h

/-- `tieBrokenRank` under decreasing nearest-neighbor distance equals `tieBrokenRank` under
estimated spatial density `(nnDist C ·)⁻¹ ^ d`. -/
theorem tieBrokenRank_neg_nnDist_eq_inv_rpow {E : Type*} [LinearOrder E] [MetricSpace E]
    {C : Finset E} (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x : E} (hx : x ∈ C) :
    tieBrokenRank C (fun z ↦ -nnDist C z) x =
      tieBrokenRank C (fun z ↦ (nnDist C z)⁻¹ ^ d) x := by
  classical
  rw [tieBrokenRank_def, tieBrokenRank_def]
  congr 2
  ext z
  simp only [Finset.mem_filter, neg_lt_neg_iff]
  refine and_congr_right fun hz ↦ ?_
  rw [nnDist_gt_iff_inv_rpow_lt hcard hd hz hx, nnDist_eq_iff_inv_rpow_eq hcard hd hz hx]

/-- `tieBrokenRank` under decreasing nearest-neighbor distance equals `tieBrokenRank` under
nearest-neighbor density code length `densityCodeLength C (nnWeight d C)`. -/
theorem tieBrokenRank_neg_nnDist_eq_densityCodeLength {E : Type*} [LinearOrder E] [MetricSpace E]
    {C : Finset E} (hcard : 2 ≤ C.card) {d : ℝ} (hd : 0 < d) {x : E} (hx : x ∈ C) :
    tieBrokenRank C (fun z ↦ -nnDist C z) x =
      tieBrokenRank C (densityCodeLength C (nnWeight d C)) x := by
  classical
  rw [tieBrokenRank_def, tieBrokenRank_def]
  congr 2
  ext z
  simp only [Finset.mem_filter, neg_lt_neg_iff]
  refine and_congr_right fun hz ↦ ?_
  rw [nnDist_gt_iff_densityCodeLength_nnWeight_lt hcard hd hz hx,
    nnDist_eq_iff_densityCodeLength_eq hcard hd hz hx]

end

end NearestNeighborDensity

section OutlierComplexity

/-- Canonical binary-word encoding of an encodable object `x : α` via `binaryWordEquiv`. -/
@[nolint defsWithUnderscore] def outlierWord {α : Type*} [Encodable α] (x : α) : List Bool :=
  binaryWordEquiv (Encodable.encode x)

/-- Definitional unfolding of `outlierWord`. -/
lemma outlierWord_def {α : Type*} [Encodable α] (x : α) :
    outlierWord x = binaryWordEquiv (Encodable.encode x) := by rfl

/-- `outlierWord` is injective. -/
lemma outlierWord_injective {α : Type*} [Encodable α] :
    Function.Injective (outlierWord (α := α)) :=
  binaryWordEquiv.injective.comp Encodable.encode_injective

/-- Injectivity characterization for `outlierWord`. -/
@[simp, grind =] lemma outlierWord_inj {α : Type*} [Encodable α] {x y : α} :
    outlierWord x = outlierWord y ↔ x = y :=
  outlierWord_injective.eq_iff

/-- Over any `Primcodable` type `α`, `outlierWord` is primitive recursive. -/
lemma primrec_outlierWord {α : Type*} [Primcodable α] : Primrec (outlierWord (α := α)) :=
  primrec_binaryWordEquiv.comp Primrec.encode

/-- Prefix-free Kolmogorov complexity of an encodable object `x : α` under `outlierWord`. -/
@[nolint defsWithUnderscore]
noncomputable def outlierItemComplexity {α : Type*} [Encodable α] (x : α) : ℕ :=
  prefixComplexity (outlierWord x)

/-- Definitional unfolding of `outlierItemComplexity`. -/
lemma outlierItemComplexity_def {α : Type*} [Encodable α] (x : α) :
    outlierItemComplexity x = prefixComplexity (outlierWord x) := by rfl

/-- For `n : ℕ`, unary `prefixComplexityNat n` is bounded above by `outlierItemComplexity n + c`. -/
theorem exists_prefixComplexityNat_le_outlierItemComplexity :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityNat n ≤ outlierItemComplexity n + c := by
  have hf : Computable (fun s : List Bool ↦ natAsString (binaryWordEquiv.symm s)) :=
    computable_natAsString.comp computable_binaryWordEquiv_symm
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  refine ⟨c, fun n ↦ ?_⟩
  rw [prefixComplexityNat_def, outlierItemComplexity_def, outlierWord_def, Encodable.encode_nat]
  simpa using hc (binaryWordEquiv n)

/-- For `n : ℕ`, `outlierItemComplexity n` is bounded above by `prefixComplexityNat n + c`. -/
theorem exists_outlierItemComplexity_le_prefixComplexityNat :
    ∃ c : ℕ, ∀ n : ℕ, outlierItemComplexity n ≤ prefixComplexityNat n + c := by
  have hf : Computable (fun s : List Bool ↦ binaryWordEquiv s.length) :=
    computable_binaryWordEquiv.comp Primrec.list_length.to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  refine ⟨c, fun n ↦ ?_⟩
  rw [outlierItemComplexity_def, outlierWord_def, Encodable.encode_nat, prefixComplexityNat_def]
  simpa [length_natAsString] using hc (natAsString n)

/-- Sharp logarithmic upper bound on `prefixComplexityNat r` for `1 ≤ r`:
`prefixComplexityNat r ≤ log₂ r + 2 log₂(log₂ r + 2) + c`. -/
theorem prefixComplexityNat_le_logb_add_two_logb :
    ∃ c : ℕ, ∀ r : ℕ, 1 ≤ r →
      (prefixComplexityNat r : ℝ) ≤
        Real.logb 2 r + 2 * Real.logb 2 (Real.logb 2 r + 2) + c := by
  have hf : Computable (fun s : List Bool ↦ natAsString (ofBits s)) :=
    (primrec_natAsString.comp primrec_ofBits).to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₁ + c₂ + 1, fun r hr ↦ ?_⟩
  have hr_ne : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hK : prefixComplexityNat r ≤ r.bits.length + 2 * Nat.log2 r.bits.length + c₂ + c₁ := by
    have h1 : prefixComplexityNat r ≤ prefixComplexity r.bits + c₁ := by
      rw [prefixComplexityNat_def]
      simpa [ofBits_bits] using hc₁ r.bits
    have h2 := hc₂ r.bits
    omega
  have hlog2_le : (Nat.log2 r : ℝ) ≤ Real.logb 2 r := by
    have hpow : (2 : ℝ) ^ Nat.log2 r ≤ r := by exact_mod_cast Nat.log2_self_le hr_ne
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hbits_le : (r.bits.length : ℝ) ≤ Real.logb 2 r + 1 := by
    have hlen : (r.bits.length : ℝ) ≤ (Nat.log2 r : ℝ) + 1 := by
      exact_mod_cast length_bits_le_log2_add_one r
    linarith
  have hlogr_nn : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr_ge1
  have hlog_log_le : (Nat.log2 r.bits.length : ℝ) ≤ Real.logb 2 (Real.logb 2 r + 2) := by
    by_cases hlen0 : r.bits.length = 0
    · rw [hlen0, Nat.log2_zero, Nat.cast_zero]
      exact Real.logb_nonneg (by norm_num) (by linarith)
    · have hlen_pos : (0 : ℝ) < r.bits.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen0)
      have hpow : (2 : ℝ) ^ Nat.log2 r.bits.length ≤ r.bits.length := by
        exact_mod_cast Nat.log2_self_le hlen0
      have h1 : (Nat.log2 r.bits.length : ℝ) ≤ Real.logb 2 r.bits.length := by
        have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      have h2 : Real.logb 2 r.bits.length ≤ Real.logb 2 (Real.logb 2 r + 2) :=
        Real.logb_le_logb_of_le (by norm_num) hlen_pos (by linarith)
      exact h1.trans h2
  have hcast : (prefixComplexityNat r : ℝ) ≤
      (r.bits.length : ℝ) + 2 * (Nat.log2 r.bits.length : ℝ) + ((c₁ + c₂ : ℕ) : ℝ) := by
    exact_mod_cast hK.trans (by omega)
  push_cast at hcast ⊢
  linarith

/-- Self-delimiting unpairing inverse to `Computability.pairStrings` (defaulting to `([], [])`). -/
@[nolint defsWithUnderscore] def unpairStringsTotal (w : List Bool) : List Bool × List Bool :=
  match decodeWithIndex w with
  | none => ([], [])
  | some (n, t) => (t.take n, t.drop n)

@[simp] private lemma unpairStringsTotal_pairStrings (a b : List Bool) :
    unpairStringsTotal (pairStrings a b) = (a, b) := by
  rw [unpairStringsTotal, pairStrings_def, decodeWithIndex_encodeWithIndex]
  simp

private lemma primrec_unpairStringsTotal : Primrec unpairStringsTotal := by
  have hnone : Primrec (fun _ : List Bool ↦ (([] : List Bool), ([] : List Bool))) :=
    Primrec.const ([], [])
  have hsome : Primrec₂ (fun (_ : List Bool) (nt : ℕ × List Bool) ↦
      (nt.2.take nt.1, nt.2.drop nt.1)) :=
    (Primrec.pair
      (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.option_casesOn primrec_decodeWithIndex hnone hsome).of_eq fun w ↦ ?_
  rw [unpairStringsTotal]
  cases decodeWithIndex w <;> rfl

/-- Stage search step decoding `(r, S, c_h)` from a paired word `w` and searching candidate `S[i]?`
with `k`-step bounded evaluation `c_h.evaln k (encode z) = some r` where `(k, i) = s.unpair`. -/
@[nolint defsWithUnderscore]
def outlierSearchStep {α : Type*} [Primcodable α] (w : List Bool) (s : ℕ) : Option (List Bool) :=
  let p := unpairStringsTotal w
  let q := unpairStringsTotal p.1
  (Encodable.decode (α := List α) (binaryWordEquiv.symm q.2)).bind fun S ↦
    (Encodable.decode (α := Nat.Partrec.Code) (binaryWordEquiv.symm p.2)).bind fun c_h ↦
      (S[s.unpair.2]?).bind fun z ↦
        (c_h.evaln s.unpair.1 (Encodable.encode z)).bind fun val ↦
          if val = q.1.length then some (outlierWord z) else none

/-- `outlierSearchStep` is primitive recursive in `(w, s)`. -/
lemma primrec_outlierSearchStep {α : Type*} [Primcodable α] :
    Primrec₂ (outlierSearchStep (α := α)) := by
  have hp : Primrec (fun ws : List Bool × ℕ ↦ unpairStringsTotal ws.1) :=
    primrec_unpairStringsTotal.comp Primrec.fst
  have hq : Primrec (fun ws : List Bool × ℕ ↦
      unpairStringsTotal (unpairStringsTotal ws.1).1) :=
    primrec_unpairStringsTotal.comp (Primrec.fst.comp hp)
  have hoS : Primrec (fun ws : List Bool × ℕ ↦
      Encodable.decode (α := List α)
        (binaryWordEquiv.symm (unpairStringsTotal (unpairStringsTotal ws.1).1).2)) :=
    Primrec.decode.comp (primrec_binaryWordEquiv_symm.comp (Primrec.snd.comp hq))
  have hoc : Primrec (fun ws : List Bool × ℕ ↦
      Encodable.decode (α := Nat.Partrec.Code)
        (binaryWordEquiv.symm (unpairStringsTotal ws.1).2)) :=
    Primrec.decode.comp (primrec_binaryWordEquiv_symm.comp (Primrec.snd.comp hp))
  have hinner4 : Primrec₂ (fun (a : (List Bool × ℕ) × List α × Nat.Partrec.Code × α)
      (val : ℕ) ↦
      if val = (unpairStringsTotal (unpairStringsTotal a.1.1).1).1.length then
        some (outlierWord a.2.2.2)
      else none) := by
    have hr : Primrec (fun p : ((List Bool × ℕ) × List α × Nat.Partrec.Code × α) × ℕ ↦
        (unpairStringsTotal (unpairStringsTotal p.1.1.1).1).1.length) :=
      Primrec.list_length.comp
        (Primrec.fst.comp (hq.comp (Primrec.fst.comp Primrec.fst)))
    have hout : Primrec (fun p : ((List Bool × ℕ) × List α × Nat.Partrec.Code × α) × ℕ ↦
        some (outlierWord p.1.2.2.2)) :=
      Primrec.option_some.comp
        (primrec_outlierWord.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
          Primrec.fst))))
    exact (Primrec.ite (Primrec.eq.comp Primrec.snd hr) hout (Primrec.const none)).to₂
  have hinner3 : Primrec₂ (fun (a : (List Bool × ℕ) × List α × Nat.Partrec.Code) (z : α) ↦
      (a.2.2.evaln a.1.2.unpair.1 (Encodable.encode z)).bind fun val ↦
        if val = (unpairStringsTotal (unpairStringsTotal a.1.1).1).1.length then
          some (outlierWord z)
        else none) := by
    have heval : Primrec (fun p : ((List Bool × ℕ) × List α × Nat.Partrec.Code) × α ↦
        p.1.2.2.evaln p.1.1.2.unpair.1 (Encodable.encode p.2)) :=
      Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst.comp
          Primrec.fst)))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.encode.comp Primrec.snd)
    have hg3 : Primrec₂ (fun (p : ((List Bool × ℕ) × List α × Nat.Partrec.Code) × α) (val : ℕ) ↦
        if val = (unpairStringsTotal (unpairStringsTotal p.1.1.1).1).1.length then
          some (outlierWord p.2)
        else none) :=
      Primrec.comp hinner4
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
            ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
              (Primrec.snd.comp Primrec.fst)))).pair Primrec.snd)
    exact Primrec.option_bind heval hg3
  have hinner2 : Primrec₂ (fun (a : (List Bool × ℕ) × List α) (c_h : Nat.Partrec.Code) ↦
      (a.2[a.1.2.unpair.2]?).bind fun z ↦
        (c_h.evaln a.1.2.unpair.1 (Encodable.encode z)).bind fun val ↦
          if val = (unpairStringsTotal (unpairStringsTotal a.1.1).1).1.length then
            some (outlierWord z)
          else none) := by
    have hget : Primrec (fun p : ((List Bool × ℕ) × List α) × Nat.Partrec.Code ↦
        p.1.2[p.1.1.2.unpair.2]?) :=
      Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    have hg2 : Primrec₂ (fun (p : ((List Bool × ℕ) × List α) × Nat.Partrec.Code) (z : α) ↦
        (p.2.evaln p.1.1.2.unpair.1 (Encodable.encode z)).bind fun val ↦
          if val = (unpairStringsTotal (unpairStringsTotal p.1.1.1).1).1.length then
            some (outlierWord z)
          else none) :=
      Primrec.comp hinner3
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
    exact Primrec.option_bind hget hg2
  have hinner1 : Primrec₂ (fun (ws : List Bool × ℕ) (S : List α) ↦
      (Encodable.decode (α := Nat.Partrec.Code)
        (binaryWordEquiv.symm (unpairStringsTotal ws.1).2)).bind fun c_h ↦
        (S[ws.2.unpair.2]?).bind fun z ↦
          (c_h.evaln ws.2.unpair.1 (Encodable.encode z)).bind fun val ↦
            if val = (unpairStringsTotal (unpairStringsTotal ws.1).1).1.length then
              some (outlierWord z)
            else none) :=
    (Primrec.option_bind (hoc.comp Primrec.fst) hinner2).to₂
  exact (Primrec.option_bind hoS hinner1).to₂

/-- Partial recursive outlier-rank decoder running `Nat.rfindOpt` on `outlierSearchStep`. -/
@[nolint defsWithUnderscore]
noncomputable def outlierSearchDecode {α : Type*} [Primcodable α] (w : List Bool) :
    Part (List Bool) :=
  Nat.rfindOpt (outlierSearchStep (α := α) w)

/-- `outlierSearchDecode` is partial recursive. -/
lemma partrec_outlierSearchDecode {α : Type*} [Primcodable α] :
    Partrec (outlierSearchDecode (α := α)) :=
  Partrec.rfindOpt primrec_outlierSearchStep.to_comp

private lemma outlierSearchStep_pairStrings_eq {α : Type*} [Primcodable α]
    (c_h : Nat.Partrec.Code) (r : ℕ) (S : List α) (s : ℕ) :
    outlierSearchStep (α := α)
        (pairStrings (pairStrings (natAsString r) (outlierWord S)) (outlierWord c_h)) s =
      (S[s.unpair.2]?).bind fun z ↦
        (c_h.evaln s.unpair.1 (Encodable.encode z)).bind fun val ↦
          if val = r then some (outlierWord z) else none := by
  simp only [outlierSearchStep, unpairStringsTotal_pairStrings, outlierWord_def,
    Equiv.symm_apply_apply, Encodable.encodek, Option.bind_some, length_natAsString]

/-- Soundness and completeness of `outlierSearchDecode`: given `(r, S, c_h)` with `x ∈ S`,
`r = h x`, `c_h` computing `h` on `S`, and `h` injective at `x` on `S`, `outlierSearchDecode` halts
and outputs `outlierWord x`. -/
theorem outlierSearchDecode_pairStrings_mem {α : Type*} [Primcodable α]
    (c_h : Nat.Partrec.Code) (h : α → ℕ) (S : List α) (x : α) (hx : x ∈ S)
    (hc : ∀ z ∈ S, h z ∈ c_h.eval (Encodable.encode z))
    (hinj : ∀ z ∈ S, h z = h x → z = x) :
    outlierWord x ∈ outlierSearchDecode (α := α)
      (pairStrings (pairStrings (natAsString (h x)) (outlierWord S)) (outlierWord c_h)) := by
  let w := pairStrings (pairStrings (natAsString (h x)) (outlierWord S)) (outlierWord c_h)
  have hex_stage : ∃ s : ℕ, outlierWord x ∈ outlierSearchStep (α := α) w s := by
    obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp (hc x hx)
    refine ⟨Nat.pair k i, ?_⟩
    rw [outlierSearchStep_pairStrings_eq, Nat.unpair_pair, List.getElem?_eq_getElem hi, hSi]
    change ((c_h.evaln k (Encodable.encode x)).bind fun val ↦
      if val = h x then some (outlierWord x) else none) = some (outlierWord x)
    rw [show c_h.evaln k (Encodable.encode x) = some (h x) from hk]
    simp
  have huniq : ∀ s y, y ∈ outlierSearchStep (α := α) w s → y = outlierWord x := by
    intro s y hy
    rw [outlierSearchStep_pairStrings_eq] at hy
    rcases Option.bind_eq_some_iff.mp hy with ⟨z, hz_get, hz_bind⟩
    have hzS : z ∈ S := List.mem_of_getElem? hz_get
    rcases Option.bind_eq_some_iff.mp hz_bind with ⟨val, hval, hif⟩
    split_ifs at hif with hEq
    have hy_eq : outlierWord z = y := Option.some.inj hif
    have hval_eval : val ∈ c_h.eval (Encodable.encode z) := Nat.Partrec.Code.evaln_sound hval
    have hhz : h z = h x := (Part.mem_unique (hc z hzS) hval_eval).trans hEq
    rw [← hy_eq, hinj z hzS hhz]
  have hdom : (outlierSearchDecode (α := α) w).Dom := by
    rw [outlierSearchDecode]
    exact Nat.rfindOpt_dom.mpr ⟨hex_stage.choose, outlierWord x, hex_stage.choose_spec⟩
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [← huniq s _ hs]
  exact Part.get_mem hdom

private lemma isPrefixFreeMachine_bind_partrec {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) {g : List Bool →. List Bool} (hg : Partrec g) :
    IsPrefixFreeMachine (fun p y ↦ (M p y).bind g) := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun y ↦ ?_⟩
  · exact Partrec.bind (isPlainMachine_iff.mp hM.isPlainMachine) (hg.comp Computable.snd).to₂
  · refine (hM.isPrefixFree_dom y).anti fun p hp ↦ ?_
    exact (Part.bind_dom.mp hp).1

/-- **Eq. (29) (Variable computable ranker)**: for any `Primcodable` type `α`, there is a constant
`C : ℕ` such that for any Kleene code `c_h` computing `h : α → ℕ` on `S`, any `x ∈ S` where `h` is
injective at `x` on `S` satisfies `K(x) ≤ K(h(x)) + K(S) + K(c_h) + C`. -/
theorem outlierItemComplexity_le_of_code {α : Type*} [Primcodable α] :
    ∃ C : ℕ, ∀ (c_h : Nat.Partrec.Code) (h : α → ℕ) (S : List α) (x : α),
      x ∈ S →
      (∀ z ∈ S, h z ∈ c_h.eval (Encodable.encode z)) →
      (∀ z ∈ S, h z = h x → z = x) →
      outlierItemComplexity x ≤
        prefixComplexityNat (h x) + outlierItemComplexity S + outlierItemComplexity c_h + C := by
  let pairFn : List Bool × List Bool → List Bool := fun p ↦ pairStrings p.1 p.2
  have hM₁₂ : IsPrefixFreeMachine (seqPrefixMachine univPrefixCode univPrefixCode pairFn) :=
    isPrefixFreeMachine_seqPrefixMachine univPrefixCode univPrefixCode primrec_pairStrings
  let c₁₂ : Nat.Partrec.Code := Classical.choose (exists_evalPrefixCode_eq hM₁₂)
  have hc₁₂ : evalPrefixCode c₁₂ = seqPrefixMachine univPrefixCode univPrefixCode pairFn :=
    Classical.choose_spec (exists_evalPrefixCode_eq hM₁₂)
  let M₀ : List Bool → List Bool →. List Bool := seqPrefixMachine c₁₂ univPrefixCode pairFn
  have hM₀ : IsPrefixFreeMachine M₀ :=
    isPrefixFreeMachine_seqPrefixMachine c₁₂ univPrefixCode primrec_pairStrings
  let M : List Bool → List Bool →. List Bool :=
    fun p y ↦ (M₀ p y).bind (outlierSearchDecode (α := α))
  have hM : IsPrefixFreeMachine M :=
    isPrefixFreeMachine_bind_partrec hM₀ partrec_outlierSearchDecode
  obtain ⟨C, hC⟩ := prefixComplexity_le_of_isPrefixFreeMachine hM
  refine ⟨C, fun c_h h S x hx hc hinj ↦ ?_⟩
  obtain ⟨p₁, hp₁_len, hp₁⟩ := exists_prog_prefixComplexity (natAsString (h x))
  obtain ⟨p₂, hp₂_len, hp₂⟩ := exists_prog_prefixComplexity (outlierWord S)
  obtain ⟨p₃, hp₃_len, hp₃⟩ := exists_prog_prefixComplexity (outlierWord c_h)
  rw [← evalPrefixCode_univPrefixCode] at hp₁ hp₂ hp₃
  have h12 : pairStrings (natAsString (h x)) (outlierWord S) ∈
      evalPrefixCode c₁₂ (p₁ ++ p₂) [] := by
    rw [hc₁₂]
    exact mem_seqPrefixMachine_of_mem (f := pairFn) hp₁ hp₂
  have h123 : pairStrings (pairStrings (natAsString (h x)) (outlierWord S)) (outlierWord c_h) ∈
      M₀ ((p₁ ++ p₂) ++ p₃) [] :=
    mem_seqPrefixMachine_of_mem (f := pairFn) h12 hp₃
  have hmem : outlierWord x ∈ M ((p₁ ++ p₂) ++ p₃) [] :=
    Part.mem_bind h123 (outlierSearchDecode_pairStrings_mem c_h h S x hx hc hinj)
  have hle := hC ((p₁ ++ p₂) ++ p₃) (outlierWord x) hmem
  rw [List.length_append, List.length_append, hp₁_len, hp₂_len, hp₃_len, ← prefixComplexityNat_def,
    ← outlierItemComplexity_def, ← outlierItemComplexity_def, ← outlierItemComplexity_def] at hle
  exact hle

/-- **Eq. (29) (Fixed computable ranker)**: for any fixed computable ranking function `h : α → ℕ`,
there is a constant `C_h : ℕ` such that for any finite candidate list `S : List α` and `x ∈ S` on
which `h` is injective on `S`, `K(x) ≤ K(h(x)) + K(S) + C_h`. -/
theorem outlierItemComplexity_le_of_computable {α : Type*} [Primcodable α] {h : α → ℕ}
    (hh : Computable h) :
    ∃ C_h : ℕ, ∀ (S : List α) (x : α),
      x ∈ S → Set.InjOn h {z | z ∈ S} →
      outlierItemComplexity x ≤ prefixComplexityNat (h x) + outlierItemComplexity S + C_h := by
  obtain ⟨c_h, hc_h⟩ := Nat.Partrec.Code.exists_code.mp hh
  obtain ⟨C, hC⟩ := outlierItemComplexity_le_of_code (α := α)
  refine ⟨outlierItemComplexity c_h + C, fun S x hx hinj ↦ ?_⟩
  have heval : ∀ z ∈ S, h z ∈ c_h.eval (Encodable.encode z) := fun z _ ↦ by
    have hz := congr_fun hc_h (Encodable.encode z)
    simp only [Part.coe_some, Part.bind_some, Encodable.encodek] at hz
    rw [hz]
    exact Part.mem_some (h z)
  have hbound := hC c_h h S x hx heval fun z hz hzx ↦ hinj hz hx hzx
  omega

/-- **Eq. (30) (Logarithmic outlier complexity bound, variable computable ranker)**:
`K(x) ≤ log₂(h(x)) + 2 log₂(log₂(h(x)) + 2) + K(S) + K(c_h) + C`. -/
theorem outlierItemComplexity_le_logb_of_code {α : Type*} [Primcodable α] :
    ∃ C : ℕ, ∀ (c_h : Nat.Partrec.Code) (h : α → ℕ) (S : List α) (x : α),
      x ∈ S →
      (∀ z ∈ S, h z ∈ c_h.eval (Encodable.encode z)) →
      (∀ z ∈ S, h z = h x → z = x) →
      1 ≤ h x →
      (outlierItemComplexity x : ℝ) ≤
        Real.logb 2 (h x) + 2 * Real.logb 2 (Real.logb 2 (h x) + 2) +
          (outlierItemComplexity S : ℝ) + (outlierItemComplexity c_h : ℝ) + C := by
  obtain ⟨C₁, hC₁⟩ := outlierItemComplexity_le_of_code (α := α)
  obtain ⟨C₂, hC₂⟩ := prefixComplexityNat_le_logb_add_two_logb
  refine ⟨C₁ + C₂, fun c_h h S x hx hc hinj hrank ↦ ?_⟩
  have h1 : (outlierItemComplexity x : ℝ) ≤
      (prefixComplexityNat (h x) : ℝ) + (outlierItemComplexity S : ℝ) +
        (outlierItemComplexity c_h : ℝ) + (C₁ : ℝ) := by
    exact_mod_cast hC₁ c_h h S x hx hc hinj
  have h2 := hC₂ (h x) hrank
  push_cast
  linarith

/-- **Eq. (30) (Logarithmic outlier complexity bound, fixed computable ranker)**:
`K(x) ≤ log₂(h(x)) + 2 log₂(log₂(h(x)) + 2) + K(S) + C_h`. -/
theorem outlierItemComplexity_le_logb_of_computable {α : Type*} [Primcodable α] {h : α → ℕ}
    (hh : Computable h) :
    ∃ C_h : ℕ, ∀ (S : List α) (x : α),
      x ∈ S → Set.InjOn h {z | z ∈ S} → 1 ≤ h x →
      (outlierItemComplexity x : ℝ) ≤
        Real.logb 2 (h x) + 2 * Real.logb 2 (Real.logb 2 (h x) + 2) +
          (outlierItemComplexity S : ℝ) + C_h := by
  obtain ⟨C₁, hC₁⟩ := outlierItemComplexity_le_of_computable hh
  obtain ⟨C₂, hC₂⟩ := prefixComplexityNat_le_logb_add_two_logb
  refine ⟨C₁ + C₂, fun S x hx hinj hrank ↦ ?_⟩
  have h1 : (outlierItemComplexity x : ℝ) ≤
      (prefixComplexityNat (h x) : ℝ) + (outlierItemComplexity S : ℝ) + (C₁ : ℝ) := by
    exact_mod_cast hC₁ S x hx hinj
  have h2 := hC₂ (h x) hrank
  push_cast
  linarith

end OutlierComplexity

section OutlierNonConverse

noncomputable section

/-- Explicit 5-element finite candidate set `{0, 1/1000, -1/1000, 10, 20}` illustrating that a
low-complexity element (`0`) need not be a nearest-neighbor outlier. -/
@[nolint defsWithUnderscore] def nonConverseSet : Finset ℝ :=
  {0, 1 / 1000, -1 / 1000, 10, 20}

/-- Definitional unfolding of `nonConverseSet`. -/
lemma nonConverseSet_def :
    nonConverseSet = ({0, 1 / 1000, -1 / 1000, 10, 20} : Finset ℝ) := by rfl

/-- `nonConverseSet` has cardinality `5`. -/
lemma nonConverseSet_card : nonConverseSet.card = 5 := by
  rw [nonConverseSet_def]
  repeat' rw [Finset.card_insert_of_notMem (by norm_num)]
  norm_num

private lemma nnDist_eq_of_mem_five {a b c d e x v : ℝ}
    (hS : ∀ z ∈ ({a, b, c, d, e} : Finset ℝ), z ≠ x → v ≤ dist x z)
    (hy : ∃ y ∈ ({a, b, c, d, e} : Finset ℝ), y ≠ x ∧ dist x y = v) :
    nnDist ({a, b, c, d, e} : Finset ℝ) x = v := by
  obtain ⟨y, hy_mem, hy_ne, hy_dist⟩ := hy
  refine le_antisymm ?_ ?_
  · rw [← hy_dist]
    exact nnDist_le_dist hy_mem hy_ne
  · classical
    have hne : (({a, b, c, d, e} : Finset ℝ).erase x).Nonempty :=
      ⟨y, Finset.mem_erase.mpr ⟨hy_ne, hy_mem⟩⟩
    simp only [nnDist_def, hne, ↓reduceDIte]
    exact (Finset.le_inf'_iff hne _).mpr fun z hz ↦
      hS z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1

/-- Nearest-neighbor distance at `0` in `nonConverseSet` is `1 / 1000`. -/
theorem nnDist_nonConverseSet_zero : nnDist nonConverseSet 0 = 1 / 1000 := by
  rw [nonConverseSet_def]
  refine nnDist_eq_of_mem_five (fun z hz hne ↦ ?_) ⟨1 / 1000, by simp, by norm_num, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [Real.dist_eq]; norm_num
    · rw [Real.dist_eq]; norm_num
    · rw [Real.dist_eq]; norm_num
    · rw [Real.dist_eq]; norm_num
  · rw [Real.dist_eq]; norm_num

/-- Nearest-neighbor distance at `1 / 1000` in `nonConverseSet` is `1 / 1000`. -/
theorem nnDist_nonConverseSet_pos_eps : nnDist nonConverseSet (1 / 1000) = 1 / 1000 := by
  rw [nonConverseSet_def]
  refine nnDist_eq_of_mem_five (fun z hz hne ↦ ?_) ⟨0, by simp, by norm_num, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hne
    all_goals (rw [Real.dist_eq]; norm_num)
  · rw [Real.dist_eq]; norm_num

/-- Nearest-neighbor distance at `-1 / 1000` in `nonConverseSet` is `1 / 1000`. -/
theorem nnDist_nonConverseSet_neg_eps : nnDist nonConverseSet (-1 / 1000) = 1 / 1000 := by
  rw [nonConverseSet_def]
  refine nnDist_eq_of_mem_five (fun z hz hne ↦ ?_) ⟨0, by simp, by norm_num, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hne
    all_goals (rw [Real.dist_eq]; norm_num)
  · rw [Real.dist_eq]; norm_num

/-- Nearest-neighbor distance at `10` in `nonConverseSet` is `9999 / 1000`. -/
theorem nnDist_nonConverseSet_ten : nnDist nonConverseSet 10 = 9999 / 1000 := by
  rw [nonConverseSet_def]
  refine nnDist_eq_of_mem_five (fun z hz hne ↦ ?_) ⟨1 / 1000, by simp, by norm_num, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hne
    all_goals (rw [Real.dist_eq]; norm_num)
  · rw [Real.dist_eq]; norm_num

/-- Nearest-neighbor distance at `20` in `nonConverseSet` is `10`. -/
theorem nnDist_nonConverseSet_twenty : nnDist nonConverseSet 20 = 10 := by
  rw [nonConverseSet_def]
  refine nnDist_eq_of_mem_five (fun z hz hne ↦ ?_) ⟨10, by simp, by norm_num, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hne
    all_goals (rw [Real.dist_eq]; norm_num)
  · rw [Real.dist_eq]; norm_num

/-- On `nonConverseSet`, `0` has strictly smaller nearest-neighbor distance (higher spatial
density) than `10` and `20`. -/
theorem nnDist_nonConverseSet_zero_lt_ten :
    nnDist nonConverseSet 0 < nnDist nonConverseSet 10 := by
  rw [nnDist_nonConverseSet_zero, nnDist_nonConverseSet_ten]
  norm_num

/-- On `nonConverseSet`, the strict nearest-neighbor outlier rank of `0` is `3`, while `10` has
rank `2` and `20` has rank `1`. -/
theorem strictRank_nonConverseSet_zero :
    strictRank nonConverseSet (fun z ↦ -nnDist nonConverseSet z) 0 = 3 := by
  classical
  rw [strictRank_def]
  have hflt : nonConverseSet.filter (fun z ↦ -nnDist nonConverseSet z < -nnDist nonConverseSet 0) =
      ({10, 20} : Finset ℝ) := by
    ext z
    simp only [Finset.mem_filter, nonConverseSet_def, Finset.mem_insert, Finset.mem_singleton,
      neg_lt_neg_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hlt⟩
      · exfalso; exact (lt_irrefl _) hlt
      · exfalso; rw [← nonConverseSet_def, nnDist_nonConverseSet_pos_eps,
          nnDist_nonConverseSet_zero] at hlt; norm_num at hlt
      · exfalso; rw [← nonConverseSet_def, nnDist_nonConverseSet_neg_eps,
          nnDist_nonConverseSet_zero] at hlt; norm_num at hlt
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨by simp, ?_⟩
        rw [← nonConverseSet_def, nnDist_nonConverseSet_zero, nnDist_nonConverseSet_ten]
        norm_num
      · refine ⟨by simp, ?_⟩
        rw [← nonConverseSet_def, nnDist_nonConverseSet_zero, nnDist_nonConverseSet_twenty]
        norm_num
  rw [hflt, Finset.card_pair (by norm_num)]

/-- On `nonConverseSet`, the strict nearest-neighbor outlier rank of `20` is `1`. -/
theorem strictRank_nonConverseSet_twenty :
    strictRank nonConverseSet (fun z ↦ -nnDist nonConverseSet z) 20 = 1 := by
  classical
  rw [strictRank_def]
  have hflt : nonConverseSet.filter (fun z ↦ -nnDist nonConverseSet z < -nnDist nonConverseSet 20) =
      ∅ := by
    ext z
    simp only [Finset.mem_filter, nonConverseSet_def, Finset.mem_insert, Finset.mem_singleton,
      neg_lt_neg_iff, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl | rfl) hlt <;> rw [← nonConverseSet_def] at hlt
    · rw [nnDist_nonConverseSet_zero, nnDist_nonConverseSet_twenty] at hlt; norm_num at hlt
    · rw [nnDist_nonConverseSet_pos_eps, nnDist_nonConverseSet_twenty] at hlt; norm_num at hlt
    · rw [nnDist_nonConverseSet_neg_eps, nnDist_nonConverseSet_twenty] at hlt; norm_num at hlt
    · rw [nnDist_nonConverseSet_ten, nnDist_nonConverseSet_twenty] at hlt; norm_num at hlt
    · exact (lt_irrefl _) hlt
  rw [hflt, Finset.card_empty]

/-- On `nonConverseSet`, `0` receives strictly lower posterior probability and strictly longer
density code length than `20`. -/
theorem densityCodeLength_nonConverseSet_twenty_lt_zero :
    densityCodeLength nonConverseSet (nnWeight 1 nonConverseSet) 20 <
      densityCodeLength nonConverseSet (nnWeight 1 nonConverseSet) 0 := by
  have hcard : 2 ≤ nonConverseSet.card := by rw [nonConverseSet_card]; norm_num
  refine (nnDist_gt_iff_densityCodeLength_nnWeight_lt hcard one_pos ?_ ?_).mp ?_
  · simp [nonConverseSet_def]
  · simp [nonConverseSet_def]
  · rw [nnDist_nonConverseSet_zero, nnDist_nonConverseSet_twenty]; norm_num

private lemma finite_prefixComplexity_le (m : ℕ) :
    {x : List Bool | prefixComplexity x ≤ m}.Finite := by
  classical
  let D : Set (List Bool) := {p : List Bool | p ∈ {q | (univPrefixMachine q []).Dom} ∧ p.length ≤ m}
  have hD_fin : D.Finite := finite_mem_and_length_le {q | (univPrefixMachine q []).Dom} m
  let evalOrNil : List Bool → List Bool :=
    fun p ↦ if h : (univPrefixMachine p []).Dom then (univPrefixMachine p []).get h else []
  refine (hD_fin.image evalOrNil).subset fun x hx ↦ ?_
  obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexity x
  have hdom : (univPrefixMachine p []).Dom := Part.dom_iff_mem.mpr ⟨x, hp⟩
  refine ⟨p, ⟨hdom, hlen ▸ hx⟩, ?_⟩
  simp only [evalOrNil, hdom, ↓reduceDIte]
  exact Part.mem_unique (Part.get_mem hdom) hp

private lemma nnDist_eq_of_mem_four {a b c d x v : ℝ}
    (hS : ∀ z ∈ ({a, b, c, d} : Finset ℝ), z ≠ x → v ≤ dist x z)
    (hy : ∃ y ∈ ({a, b, c, d} : Finset ℝ), y ≠ x ∧ dist x y = v) :
    nnDist ({a, b, c, d} : Finset ℝ) x = v := by
  obtain ⟨y, hy_mem, hy_ne, hy_dist⟩ := hy
  refine le_antisymm ?_ ?_
  · rw [← hy_dist]
    exact nnDist_le_dist hy_mem hy_ne
  · classical
    have hne : (({a, b, c, d} : Finset ℝ).erase x).Nonempty :=
      ⟨y, Finset.mem_erase.mpr ⟨hy_ne, hy_mem⟩⟩
    simp only [nnDist_def, hne, ↓reduceDIte]
    exact (Finset.le_inf'_iff hne _).mpr fun z hz ↦
      hS z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1

/-- **Non-converse separation witness**: there exists `q : ℕ` (`10 ≤ q`) such that inside the
candidate set `{0, 1/1000, -1/1000, (q : ℝ)}`, `0 : ℚ` has strictly lower Kolmogorov complexity
than `(q : ℚ)` while `0` is strictly clustered (`nnDist = 1/1000`, `strictRank = 2`) and `q` is
the unique rank-`1` nearest-neighbor outlier (`nnDist = q - 1/1000`, `strictRank = 1`). -/
theorem exists_nonConverse_lowComplexity_nonOutlier :
    ∃ q : ℕ, 10 ≤ q ∧
      let S : Finset ℝ := {0, 1 / 1000, -1 / 1000, (q : ℝ)}
      nnDist S 0 = 1 / 1000 ∧
      nnDist S (q : ℝ) = (q : ℝ) - 1 / 1000 ∧
      nnDist S 0 < nnDist S (q : ℝ) ∧
      strictRank S (fun z ↦ -nnDist S z) 0 = 2 ∧
      strictRank S (fun z ↦ -nnDist S z) (q : ℝ) = 1 ∧
      outlierItemComplexity (0 : ℚ) < outlierItemComplexity (q : ℚ) := by
  classical
  let f : ℕ → List Bool := fun n ↦ outlierWord ((n + 10 : ℕ) : ℚ)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hq : ((m + 10 : ℕ) : ℚ) = ((n + 10 : ℕ) : ℚ) := outlierWord_injective hmn
    exact Nat.add_right_cancel (Nat.cast_injective hq)
  have hnot :
      ¬ Set.range f ⊆ {x : List Bool | prefixComplexity x ≤ outlierItemComplexity (0 : ℚ)} :=
    fun hsub ↦ Set.infinite_range_of_injective hf_inj
      ((finite_prefixComplexity_le (outlierItemComplexity (0 : ℚ))).subset hsub)
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨_, ⟨n, rfl⟩, hgt⟩
  have hcomplex : outlierItemComplexity (0 : ℚ) < outlierItemComplexity ((n + 10 : ℕ) : ℚ) := by
    simp only [f, Set.mem_ofPred_eq, not_le] at hgt
    exact hgt
  refine ⟨n + 10, by omega, ?_⟩
  let qR : ℝ := ((n + 10 : ℕ) : ℝ)
  have hqR : (10 : ℝ) ≤ qR := by
    dsimp only [qR]
    exact_mod_cast Nat.le_add_left 10 n
  let S : Finset ℝ := {0, 1 / 1000, -1 / 1000, qR}
  have h0 : nnDist S 0 = 1 / 1000 := by
    refine nnDist_eq_of_mem_four (fun z hz hne ↦ ?_) ⟨1 / 1000, by simp, by norm_num, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [Real.dist_eq]; norm_num
      · rw [Real.dist_eq]; norm_num
      · rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    · rw [Real.dist_eq]; norm_num
  have hpos : nnDist S (1 / 1000) = 1 / 1000 := by
    refine nnDist_eq_of_mem_four (fun z hz hne ↦ ?_) ⟨0, by simp, by norm_num, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [Real.dist_eq]; norm_num
      · exact absurd rfl hne
      · rw [Real.dist_eq]; norm_num
      · rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    · rw [Real.dist_eq]; norm_num
  have hneg : nnDist S (-1 / 1000) = 1 / 1000 := by
    refine nnDist_eq_of_mem_four (fun z hz hne ↦ ?_) ⟨0, by simp, by norm_num, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [Real.dist_eq]; norm_num
      · rw [Real.dist_eq]; norm_num
      · exact absurd rfl hne
      · rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    · rw [Real.dist_eq]; norm_num
  have hq : nnDist S qR = qR - 1 / 1000 := by
    refine nnDist_eq_of_mem_four (fun z hz hne ↦ ?_) ⟨1 / 1000, by simp, by linarith, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      · rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      · exact absurd rfl hne
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have hlt_0q : nnDist S 0 < nnDist S qR := by rw [h0, hq]; linarith
  have hr0 : strictRank S (fun z ↦ -nnDist S z) 0 = 2 := by
    rw [strictRank_def]
    have hflt : S.filter (fun z ↦ -nnDist S z < -nnDist S 0) = {qR} := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, neg_lt_neg_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · change nnDist S 0 < nnDist S (1 / 1000) at hlt
          rw [hpos, h0] at hlt
          norm_num at hlt
        · change nnDist S 0 < nnDist S (-1 / 1000) at hlt
          rw [hneg, h0] at hlt
          norm_num at hlt
        · rfl
      · rintro rfl; exact ⟨by simp, hlt_0q⟩
    rw [hflt, Finset.card_singleton]
  have hrq : strictRank S (fun z ↦ -nnDist S z) qR = 1 := by
    rw [strictRank_def]
    have hflt : S.filter (fun z ↦ -nnDist S z < -nnDist S qR) = ∅ := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, neg_lt_neg_iff,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl | rfl) hlt
      · change nnDist S qR < nnDist S 0 at hlt
        rw [h0, hq] at hlt; linarith
      · change nnDist S qR < nnDist S (1 / 1000) at hlt
        rw [hpos, hq] at hlt; linarith
      · change nnDist S qR < nnDist S (-1 / 1000) at hlt
        rw [hneg, hq] at hlt; linarith
      · exact lt_irrefl _ hlt
    rw [hflt, Finset.card_empty]
  exact ⟨h0, hq, hlt_0q, hr0, hrq, hcomplex⟩

end

end OutlierNonConverse

end Papers.arxiv_2507_04780
