module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.EMetricSpace.PairReduction
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Bounded Covering Numbers, Multi-Scale Chaining, and Finite-Set Kolmogorov Bounds

Internal covering number bounds, backward multi-scale chaining, uniform pair reduction, and
finite-set restricted-diameter supremum moment bounds for the Kolmogorov–Chentsov theorem of
Rémy Degenne, David Ledvinka, Etienne Marion, and Peter Pfaffelhuber, *"Formalization of Brownian
motion in Lean"* (`arXiv:2511.20118v2`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* `def:bounded_covering_number` (`main.tex`, L777–L779): `HasBoundedInternalCoveringNumber`.
* `lem:covering_number_subset` (`main.tex`, L785–L788): `HasBoundedInternalCoveringNumber.subset`.
* Intervals in `ℝ≥0` (`main.tex`, L754): `hasBoundedInternalCoveringNumber_Icc_nnreal`,
  `hasBoundedInternalCoveringNumber_Ico_nnreal`.
* `eq:scale_change` (`main.tex`, L793–L814): `closestPoint`, `chainingSequence`,
  `scale_change_rpow`.
* `lem:pair_reduction` (`main.tex`, L823–L831): `pair_reduction`.
* `eq:kolmogorov_condition_finite_set` (`main.tex`, L904–L907):
  `kolmogorov_lintegral_iSup_finset_le`.
* `lem:finite_set_bound_of_dist_le` (`main.tex`, L866–L960): `kolmogorovRp`,
  `finite_set_bound_of_edist_le_isKolmogorovProcess`, `finite_set_bound_of_edist_le`.
-/

public section

namespace Papers.arxiv_2511_20118

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Finset

/-! ### Bounded internal covering numbers -/

/-- A subset `A` of an extended pseudo-metric space has bounded internal covering number `(c, d)`
if `Metric.coveringNumber ε A ≤ c * ε⁻¹ ^ d` for all `0 < ε` with `ε ≤ Metric.ediam A`. -/
def HasBoundedInternalCoveringNumber {T : Type*} [PseudoEMetricSpace T] (A : Set T)
    (c : ℝ≥0) (d : ℝ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ≥0∞) ≤ Metric.ediam A →
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (c : ℝ≥0∞) * ((ε : ℝ≥0∞)⁻¹) ^ d

/-- Definitional unfolding of `HasBoundedInternalCoveringNumber`. -/
theorem hasBoundedInternalCoveringNumber_def {T : Type*} [PseudoEMetricSpace T] (A : Set T)
    (c : ℝ≥0) (d : ℝ) : HasBoundedInternalCoveringNumber A c d = ∀ ε : ℝ≥0, 0 < ε →
      (ε : ℝ≥0∞) ≤ Metric.ediam A →
      (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (c : ℝ≥0∞) * ((ε : ℝ≥0∞)⁻¹) ^ d := by rfl

/-- Characterization of `HasBoundedInternalCoveringNumber`. -/
@[simp, grind =]
theorem hasBoundedInternalCoveringNumber_iff {T : Type*} [PseudoEMetricSpace T] {A : Set T}
    {c : ℝ≥0} {d : ℝ} : HasBoundedInternalCoveringNumber A c d ↔ ∀ ε : ℝ≥0, 0 < ε →
      (ε : ℝ≥0∞) ≤ Metric.ediam A →
      (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (c : ℝ≥0∞) * ((ε : ℝ≥0∞)⁻¹) ^ d := by rfl

/-- The empty set has bounded internal covering number for any constant and exponent. -/
theorem HasBoundedInternalCoveringNumber.empty {T : Type*} [PseudoEMetricSpace T] (c : ℝ≥0)
    (d : ℝ) : HasBoundedInternalCoveringNumber (∅ : Set T) c d := by simp

/-- Monotonicity of `HasBoundedInternalCoveringNumber` in the multiplicative constant `c`. -/
theorem HasBoundedInternalCoveringNumber.mono_const {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c c' : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d)
    (hcc' : c ≤ c') : HasBoundedInternalCoveringNumber A c' d := by
  rw [hasBoundedInternalCoveringNumber_iff] at hA ⊢
  exact fun ε hε hdiam ↦ (hA ε hε hdiam).trans (by gcongr)

/-- Positive-exponent bounded internal covering number implies `Metric.ediam A ≤ c ^ (1 / d)`. -/
theorem HasBoundedInternalCoveringNumber.ediam_le {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d) (hd : 0 < d) :
    Metric.ediam A ≤ (c : ℝ≥0∞) ^ (1 / d) := by
  rw [hasBoundedInternalCoveringNumber_iff] at hA
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · exact zero_le
  have hr_top : r ≠ ⊤ := ne_top_of_lt hr
  let ε : ℝ≥0 := r.toNNReal; have hε_coe : (ε : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr_top
  have hAne : A.Nonempty := by by_contra h0; simp [Set.not_nonempty_iff_eq_empty.mp h0] at hr
  have hone : (1 : ℝ≥0∞) ≤ (Metric.coveringNumber ε A : ℝ≥0∞) := by
    exact_mod_cast Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr hAne)
  have hbound := hone.trans (hA ε (ENNReal.toNNReal_pos hr0 hr_top) (hε_coe.trans_le hr.le))
  rw [hε_coe] at hbound
  have hmul : r ^ d ≤ (c : ℝ≥0∞) := by
    calc r ^ d = 1 * r ^ d := (one_mul _).symm
      _ ≤ ((c : ℝ≥0∞) * r⁻¹ ^ d) * r ^ d := by gcongr
      _ = c := by rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hd.le,
          ENNReal.inv_mul_cancel hr0 hr_top, ENNReal.one_rpow, mul_one]
  calc r = (r ^ d) ^ (1 / d) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hd.ne', ENNReal.rpow_one]
    _ ≤ (c : ℝ≥0∞) ^ (1 / d) := ENNReal.rpow_le_rpow hmul (by positivity)

/-- Positive-exponent bounded internal covering number implies finite extended diameter. -/
theorem HasBoundedInternalCoveringNumber.ediam_lt_top {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d) (hd : 0 < d) :
    Metric.ediam A < ⊤ :=
  (hA.ediam_le hd).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)

/-- Under a nonnegative exponent, every positive radius has finite internal covering number. -/
theorem HasBoundedInternalCoveringNumber.coveringNumber_ne_top {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d) (hd : 0 ≤ d)
    {ε : ℝ≥0} (hε : 0 < ε) : Metric.coveringNumber ε A ≠ ⊤ := by
  rw [hasBoundedInternalCoveringNumber_iff] at hA
  rcases le_or_gt (ε : ℝ≥0∞) (Metric.ediam A) with hle | hgt
  · have hlt := (hA ε hε hle).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hd (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hε.ne'))))
    exact fun htop ↦ by simp [htop] at hlt
  · exact ne_top_of_le_ne_top (by simp) (Metric.coveringNumber_le_one_of_ediam_le hgt.le)

/-- Any set with bounded internal covering number and nonnegative exponent is totally bounded. -/
theorem HasBoundedInternalCoveringNumber.totallyBounded {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d) (hd : 0 ≤ d) :
    TotallyBounded A := by
  rw [EMetric.totallyBounded_iff]; intro r hr
  let r' : ℝ≥0∞ := min r 1 / 2; have hmin : 0 < min r 1 := lt_min hr zero_lt_one
  have hr'_lt : r' < min r 1 :=
    ENNReal.half_lt_self hmin.ne' (ne_top_of_le_ne_top (by simp) (min_le_right _ _))
  have hr'_top : r' ≠ ⊤ := ne_top_of_lt (hr'_lt.trans_le (min_le_right _ _))
  let ε : ℝ≥0 := r'.toNNReal
  have hε_lt : (ε : ℝ≥0∞) < r :=
    (ENNReal.coe_toNNReal hr'_top).trans_lt (hr'_lt.trans_le (min_le_left _ _))
  have hcov := (Metric.isCover_iff_subset_iUnion_closedEBall).mp (Metric.isCover_minimalCover
    (hA.coveringNumber_ne_top hd (ENNReal.toNNReal_pos (ENNReal.div_pos hmin.ne' (by norm_num)).ne'
      hr'_top)))
  refine ⟨Metric.minimalCover ε A, Metric.finite_minimalCover, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_dist⟩ := Set.mem_iUnion₂.mp (hcov hx)
  exact Set.mem_iUnion₂.mpr ⟨y, hy_mem, (Metric.mem_closedEBall.mp hy_dist).trans_lt hε_lt⟩

/-- Any set with bounded internal covering number and nonnegative exponent is separable. -/
theorem HasBoundedInternalCoveringNumber.isSeparable {T : Type*} [PseudoEMetricSpace T]
    {A : Set T} {c : ℝ≥0} {d : ℝ} (hA : HasBoundedInternalCoveringNumber A c d) (hd : 0 ≤ d) :
    TopologicalSpace.IsSeparable A := (hA.totallyBounded hd).isSeparable

/-- Subset stability: if `B` has bounded internal covering number `(c, d)` with `d ≥ 0`, then
every `A ⊆ B` has bounded internal covering number `(2 ^ d * c, d)`. -/
theorem HasBoundedInternalCoveringNumber.subset {T : Type*} [PseudoEMetricSpace T]
    {A B : Set T} {c : ℝ≥0} {d : ℝ} (hB : HasBoundedInternalCoveringNumber B c d)
    (hd : 0 ≤ d) (hAB : A ⊆ B) : HasBoundedInternalCoveringNumber A ((2 : ℝ≥0) ^ d * c) d := by
  rw [hasBoundedInternalCoveringNumber_iff] at hB ⊢; intro ε hε hdiam
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ Metric.ediam B :=
    (ENNReal.coe_le_coe.mpr (NNReal.half_le_self ε)).trans (hdiam.trans (Metric.ediam_mono hAB))
  have hsub : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (Metric.coveringNumber (ε / 2) B : ℝ≥0∞) := by
    exact_mod_cast Metric.coveringNumber_subset_le hAB
  refine hsub.trans ((hB (ε / 2) (half_pos hε) hε2).trans_eq ?_)
  rw [ENNReal.coe_div two_ne_zero, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), inv_inv, ENNReal.coe_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ hd, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hd,
    ENNReal.coe_ofNat]
  ring

/-! ### Internal covering bounds for intervals in `ℝ≥0` -/

private lemma nat_ceil_div_two_mul_le {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    (⌈R / (2 * ε)⌉₊ : ℝ) ≤ R / ε := by
  let m := ⌈R / (2 * ε)⌉₊
  rcases le_or_gt m 1 with hm1 | hm2
  · exact (show (m : ℝ) ≤ 1 by exact_mod_cast hm1).trans ((one_le_div hε).mpr hεR)
  · have hm_sub : ((m - 1 : ℕ) : ℝ) < R / (2 * ε) := by
      by_contra! hle; have := Nat.ceil_le.mpr hle; omega
    have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := mod_cast (show m ≤ 2 * (m - 1) by omega)
    have htwo : 2 * (R / (2 * ε)) = R / ε := by field_simp
    linarith

private lemma coveringNumber_Icc_nnreal_le {R ε : ℝ≥0} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ C : Finset ℝ≥0, (C : Set ℝ≥0) ⊆ Set.Ico 0 R ∧
      Metric.IsCover ε (Set.Icc (0 : ℝ≥0) R) (C : Set ℝ≥0) ∧
      (#C : ℝ≥0∞) ≤ (R : ℝ≥0∞) * ((ε : ℝ≥0∞)⁻¹) ^ (1 : ℝ) := by
  have hε_r : 0 < (ε : ℝ) := mod_cast hε; have hεR_r : (ε : ℝ) ≤ (R : ℝ) := mod_cast hεR
  let m : ℕ := ⌈(R : ℝ) / (2 * (ε : ℝ))⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (hε_r.trans_le hεR_r) (by linarith))
  have hR_le : (R : ℝ) ≤ 2 * (m : ℝ) * (ε : ℝ) := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ε)).mp (Nat.le_ceil ((R : ℝ) / (2 * ε)))
    linarith
  let center : ℕ → ℝ≥0 := fun j ↦
    Real.toNNReal (min ((2 * (j : ℝ) + 1) * (ε : ℝ)) ((R : ℝ) - (ε : ℝ) / 2))
  let C : Finset ℝ≥0 := (Finset.range m).image center
  refine ⟨C, fun y hy ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (le_min (by positivity) (by linarith))]
    exact (min_le_right _ _).trans_lt (by linarith)
  · have hx_r : 0 ≤ (x : ℝ) := mod_cast hx.1; have hxR_r : (x : ℝ) ≤ (R : ℝ) := mod_cast hx.2
    let j : ℕ := min ⌊(x : ℝ) / (2 * (ε : ℝ))⌋₊ (m - 1)
    refine ⟨center j, Finset.mem_coe.mpr (Finset.mem_image_of_mem center
      (Finset.mem_range.mpr ((min_le_right _ _).trans_lt (by omega)))), ?_⟩
    have h2ε : 0 < 2 * (ε : ℝ) := by linarith
    have hj_low : 2 * (j : ℝ) * (ε : ℝ) ≤ (x : ℝ) := by
      have := (le_div_iff₀ h2ε).mp ((show (j : ℝ) ≤ _ by exact_mod_cast min_le_left _ _).trans
        (Nat.floor_le (div_nonneg hx_r h2ε.le)))
      linarith
    have hj_high : (x : ℝ) ≤ (2 * (j : ℝ) + 2) * (ε : ℝ) := by
      rcases le_total ⌊(x : ℝ) / (2 * (ε : ℝ))⌋₊ (m - 1) with hle | hgt
      · have hlt : (x : ℝ) / (2 * (ε : ℝ)) < (j : ℝ) + 1 := by
          dsimp [j]; rw [min_eq_left hle]; exact Nat.lt_floor_add_one _
        have := (div_lt_iff₀ h2ε).mp hlt; linarith
      · have hj1 : (j : ℝ) + 1 = (m : ℝ) := by
          dsimp [j]; rw [min_eq_right hgt]; exact_mod_cast Nat.sub_add_cancel hm_pos
        nlinarith
    have hdist : dist x (center j) ≤ (ε : ℝ) := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (le_min (by positivity) (by linarith)), abs_le]
      exact ⟨by have := min_le_left ((2 * (j : ℝ) + 1) * ε) (R - ε / 2); linarith,
        by have := le_min (show (x : ℝ) - ε ≤ (2 * j + 1) * ε by linarith)
            (show (x : ℝ) - ε ≤ R - ε / 2 by linarith); linarith⟩
    change edist x (center j) ≤ ε
    rw [edist_dist]; exact ENNReal.ofReal_le_of_le_toReal (by simpa using hdist)
  · have hcard : (#C : ℝ≥0) ≤ R * ε⁻¹ := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [← div_eq_mul_inv]
      exact (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp [m]))).trans
        (nat_ceil_div_two_mul_le hε_r hεR_r)
    calc (#C : ℝ≥0∞) = ((#C : ℝ≥0) : ℝ≥0∞) := by simp
      _ ≤ ((R * ε⁻¹ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hcard
      _ = (R : ℝ≥0∞) * ((ε : ℝ≥0∞)⁻¹) ^ (1 : ℝ) := by
          rw [ENNReal.coe_mul, ENNReal.coe_inv hε.ne', ENNReal.rpow_one]

private lemma hasBoundedInternalCoveringNumber_of_Ico_subset {R : ℝ≥0} {A : Set ℝ≥0}
    (h1 : Set.Ico (0 : ℝ≥0) R ⊆ A) (h2 : A ⊆ Set.Icc (0 : ℝ≥0) R) :
    HasBoundedInternalCoveringNumber A R 1 := by
  rw [hasBoundedInternalCoveringNumber_iff]; intro ε hε hdiam
  have hdiam_Icc : Metric.ediam (Set.Icc (0 : ℝ≥0) R) ≤ R := Metric.ediam_le fun x hx y hy ↦ by
    rw [edist_dist, NNReal.dist_eq]
    have hx0 : 0 ≤ (x : ℝ) := mod_cast hx.1; have hxR : (x : ℝ) ≤ (R : ℝ) := mod_cast hx.2
    have hy0 : 0 ≤ (y : ℝ) := mod_cast hy.1; have hyR : (y : ℝ) ≤ (R : ℝ) := mod_cast hy.2
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ := coveringNumber_Icc_nnreal_le hε
    (ENNReal.coe_le_coe.mp (hdiam.trans ((Metric.ediam_mono h2).trans hdiam_Icc)))
  have hcast : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ ((C : Set ℝ≥0).encard : ℝ≥0∞) := by
    exact_mod_cast (hC_cov.anti h2).coveringNumber_le_encard (hC_sub.trans h1)
  exact hcast.trans ((by simp : ((C : Set ℝ≥0).encard : ℝ≥0∞) = (#C : ℝ≥0∞)).trans_le hC_card)

/-- Every closed interval `[0, R]` in `ℝ≥0` has bounded internal covering number `(R, 1)`. -/
theorem hasBoundedInternalCoveringNumber_Icc_nnreal (R : ℝ≥0) :
    HasBoundedInternalCoveringNumber (Set.Icc (0 : ℝ≥0) R) R 1 :=
  hasBoundedInternalCoveringNumber_of_Ico_subset Set.Ico_subset_Icc_self Set.Subset.rfl

/-- Every half-open interval `[0, R)` in `ℝ≥0` has bounded internal covering number `(R, 1)`. -/
theorem hasBoundedInternalCoveringNumber_Ico_of_nnreal (R : ℝ≥0) :
    HasBoundedInternalCoveringNumber (Set.Ico (0 : ℝ≥0) R) R 1 :=
  hasBoundedInternalCoveringNumber_of_Ico_subset Set.Subset.rfl Set.Ico_subset_Icc_self

/-- Every half-open interval `[0, n)` in `ℝ≥0` has bounded internal covering number `(n, 1)`. -/
theorem hasBoundedInternalCoveringNumber_Ico_nnreal (n : ℕ) :
    HasBoundedInternalCoveringNumber (Set.Ico (0 : ℝ≥0) n) n 1 :=
  hasBoundedInternalCoveringNumber_Ico_of_nnreal n

/-! ### Finite-set supremum bound under the Kolmogorov condition -/

/-- Under `ProbabilityTheory.IsAEKolmogorovProcess`, the `p`-th moment of the supremum over a
finite set `K` of pairs at distance at most `ε` is at most `M * #K * ε ^ q`. -/
theorem kolmogorov_lintegral_iSup_finset_le {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
    {p q : ℝ} {M : ℝ≥0} (hX : IsAEKolmogorovProcess X P p q M)
    {K : Finset (T × T)} {ε : ℝ≥0∞} (hK : ∀ x ∈ K, edist x.1 x.2 ≤ ε) :
    ∫⁻ ω, (⨆ x ∈ K, edist (X x.1 ω) (X x.2 ω) ^ p) ∂P ≤ (M : ℝ≥0∞) * (#K : ℝ≥0∞) * ε ^ q := by
  have hle : ∀ ω, (⨆ x ∈ K, edist (X x.1 ω) (X x.2 ω) ^ p) ≤
      ∑ x ∈ K, edist (X x.1 ω) (X x.2 ω) ^ p := fun ω ↦ iSup₂_le fun x hx ↦
    Finset.single_le_sum (f := fun y : T × T ↦ edist (X y.1 ω) (X y.2 ω) ^ p) (fun _ _ ↦ zero_le) hx
  calc ∫⁻ ω, (⨆ x ∈ K, edist (X x.1 ω) (X x.2 ω) ^ p) ∂P
    _ ≤ ∑ x ∈ K, ∫⁻ ω, edist (X x.1 ω) (X x.2 ω) ^ p ∂P := (lintegral_mono hle).trans_eq
          (lintegral_finsetSum' K fun _ _ ↦ hX.aemeasurable_edist.pow_const p)
    _ ≤ ∑ _x ∈ K, (M : ℝ≥0∞) * ε ^ q := Finset.sum_le_sum fun x hx ↦
        (hX.kolmogorovCondition x.1 x.2).trans <| by
          have := ENNReal.rpow_le_rpow (hK x hx) hX.q_pos.le; gcongr
    _ = (M : ℝ≥0∞) * (#K : ℝ≥0∞) * ε ^ q := by simp [mul_assoc, mul_left_comm, mul_comm]

/-! ### Multi-scale backward chaining and scale-change inequalities -/

/-- A point of `S` minimizing extended distance to `y` when `S` is nonempty, and `y` otherwise. -/
noncomputable def closestPoint {T : Type*} [PseudoEMetricSpace T] (S : Finset T) (y : T) : T :=
  if h : S.Nonempty then (S.exists_min_image (fun z ↦ edist y z) h).choose else y

/-- Definitional unfolding of `closestPoint`. -/
theorem closestPoint_def {T : Type*} [PseudoEMetricSpace T] (S : Finset T) (y : T) :
    closestPoint S y =
      if h : S.Nonempty then (S.exists_min_image (fun z ↦ edist y z) h).choose else y := by rfl

/-- On the empty finset, `closestPoint ∅ y` returns `y`. -/
@[simp, grind =]
theorem closestPoint_empty {T : Type*} [PseudoEMetricSpace T] (y : T) :
    closestPoint (∅ : Finset T) y = y := by simp [closestPoint_def]

/-- When `S` is nonempty, `closestPoint S y` belongs to `S`. -/
theorem closestPoint_mem {T : Type*} [PseudoEMetricSpace T] {S : Finset T}
    (hS : S.Nonempty) (y : T) : closestPoint S y ∈ S := by
  simp only [closestPoint_def, hS, ↓reduceDIte]
  exact (S.exists_min_image (fun z ↦ edist y z) hS).choose_spec.1

/-- `closestPoint S y` minimizes `edist y z` over all `z ∈ S`. -/
theorem edist_closestPoint_le {T : Type*} [PseudoEMetricSpace T] {S : Finset T} {y z : T}
    (hz : z ∈ S) : edist y (closestPoint S y) ≤ edist y z := by
  have hS : S.Nonempty := ⟨z, hz⟩; simp only [closestPoint_def, hS, ↓reduceDIte]
  exact (S.exists_min_image (fun w ↦ edist y w) hS).choose_spec.2 z hz

/-- Backward multi-scale chaining sequence from scale `N` down to scale `n` across finite sets `C`:
equals `x` for `n ≥ N`, and `closestPoint (C n) (chainingSequence C N (n + 1) x)` for `n < N`. -/
noncomputable def chainingSequence {T : Type*} [PseudoEMetricSpace T]
    (C : ℕ → Finset T) (N n : ℕ) (x : T) : T :=
  if n < N then closestPoint (C n) (chainingSequence C N (n + 1) x) else x
termination_by N - n

/-- Definitional unfolding of `chainingSequence`. -/
theorem chainingSequence_def {T : Type*} [PseudoEMetricSpace T] (C : ℕ → Finset T)
    (N n : ℕ) (x : T) : chainingSequence C N n x =
      if n < N then closestPoint (C n) (chainingSequence C N (n + 1) x) else x := by
  rw [chainingSequence]

/-- At or above the finest scale `N`, the chaining sequence equals `x`. -/
@[simp, grind =]
theorem chainingSequence_of_le {T : Type*} [PseudoEMetricSpace T] (C : ℕ → Finset T)
    {N n : ℕ} (hNn : N ≤ n) (x : T) : chainingSequence C N n x = x := by
  rw [chainingSequence_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hNn))]

/-- Below scale `N`, step `n` applies `closestPoint (C n)` to step `n + 1`. -/
@[simp, grind =]
theorem chainingSequence_of_lt {T : Type*} [PseudoEMetricSpace T] (C : ℕ → Finset T)
    {N n : ℕ} (hn : n < N) (x : T) :
    chainingSequence C N n x = closestPoint (C n) (chainingSequence C N (n + 1) x) := by
  rw [chainingSequence_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

/-- Membership of `chainingSequence C N n x` in `C n` for `n ≤ N` and `x ∈ C N`. -/
theorem chainingSequence_mem {T : Type*} [PseudoEMetricSpace T] {C : ℕ → Finset T}
    {ε : ℕ → ℝ≥0} {N n : ℕ} (hn : n ≤ N)
    (hcov : ∀ k < N, Metric.IsCover (ε k) (C (k + 1) : Set T) (C k : Set T))
    {x : T} (hx : x ∈ C N) : chainingSequence C N n x ∈ C n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = N - k := ⟨N - n, by omega⟩
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    rcases le_or_gt N k with hNk | hkN
    · simpa [show N - (k + 1) = N - k by omega] using ih (by omega)
    · have hlt : N - (k + 1) < N := by omega
      have hnext : chainingSequence C N (N - (k + 1) + 1) x ∈ C (N - (k + 1) + 1) := by
        simpa [show N - (k + 1) + 1 = N - k by omega] using ih (by omega)
      obtain ⟨z, hz_mem, _⟩ := hcov (N - (k + 1)) hlt hnext
      rw [chainingSequence_of_lt C hlt]; exact closestPoint_mem ⟨z, Finset.mem_coe.mp hz_mem⟩ _

/-- Single-step distance bound along `chainingSequence`. -/
theorem edist_chainingSequence_add_one {T : Type*} [PseudoEMetricSpace T] {C : ℕ → Finset T}
    {ε : ℕ → ℝ≥0} {N n : ℕ} (hn : n < N)
    (hcov : ∀ k < N, Metric.IsCover (ε k) (C (k + 1) : Set T) (C k : Set T))
    {x : T} (hx : x ∈ C N) :
    edist (chainingSequence C N (n + 1) x) (chainingSequence C N n x) ≤ ε n := by
  obtain ⟨z, hz_mem, hz_dist⟩ := hcov n hn (chainingSequence_mem (by omega) hcov hx)
  rw [chainingSequence_of_lt C hn]
  exact (edist_closestPoint_le (Finset.mem_coe.mp hz_mem)).trans hz_dist

private lemma edist_chaining_image_le_sum {T E : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace E] (C : ℕ → Finset T) {m N : ℕ} (hm : m ≤ N) (f : T → E) (s : T) :
    edist (f s) (f (chainingSequence C N m s)) ≤ ∑ i ∈ Finset.Ico m N,
      edist (f (chainingSequence C N (i + 1) s)) (f (chainingSequence C N i s)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = N - k := ⟨N - m, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rcases le_or_gt N k with hNk | hkN
    · simpa [show N - (k + 1) = N - k by omega] using ih (by omega)
    · have hlt : N - (k + 1) < N := by omega
      have hsucc : N - (k + 1) + 1 = N - k := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hsucc]
      exact (edist_triangle _ (f (chainingSequence C N (N - k) s)) _).trans
        ((add_le_add (ih (by omega)) le_rfl).trans_eq (add_comm _ _))

/-- Cumulative distance bound from `chainingSequence C N m x` to `x`. -/
theorem edist_chainingSequence_le_sum {T : Type*} [PseudoEMetricSpace T] {C : ℕ → Finset T}
    {ε : ℕ → ℝ≥0} {N m : ℕ} (hm : m ≤ N)
    (hcov : ∀ k < N, Metric.IsCover (ε k) (C (k + 1) : Set T) (C k : Set T))
    {x : T} (hx : x ∈ C N) :
    edist (chainingSequence C N m x) x ≤ ∑ i ∈ Finset.Ico m N, (ε i : ℝ≥0∞) := by
  rw [edist_comm]
  exact (edist_chaining_image_le_sum C hm id x).trans
    (Finset.sum_le_sum fun i hi ↦ edist_chainingSequence_add_one (Finset.mem_Ico.mp hi).2 hcov hx)

/-- Cardinality bound on consecutive chaining pairs `{ (s̄_{i+1}, s̄_i) | s ∈ C_N }`. -/
theorem card_chaining_pair_image_le {T : Type*} [PseudoEMetricSpace T] [DecidableEq T]
    {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {N i : ℕ} (hi : i < N)
    (hcov : ∀ k < N, Metric.IsCover (ε k) (C (k + 1) : Set T) (C k : Set T)) :
    #((C N).image fun s ↦ (chainingSequence C N (i + 1) s, chainingSequence C N i s)) ≤
      #(C (i + 1)) := by
  refine (Finset.card_le_card (t := (C (i + 1)).image fun u ↦ (u, closestPoint (C i) u)) ?_).trans
    Finset.card_image_le
  rintro p hp; rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
  exact Finset.mem_image.mpr ⟨chainingSequence C N (i + 1) s,
    chainingSequence_mem (by omega) hcov hs, by rw [chainingSequence_of_lt C hi]⟩

/-- Scale-change decomposition in `L^p` from `C N` to `chainingSequence C N m`. -/
theorem scale_change_rpow {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
    (C : ℕ → Finset T) (m N : ℕ) (f : T → E) (δ : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (⨆ (s ∈ C N) (t ∈ C N) (_ : edist s t ≤ δ), edist (f s) (f t) ^ p) ≤
      (2 : ℝ≥0∞) ^ p * (⨆ (s ∈ C N) (t ∈ C N) (_ : edist s t ≤ δ),
        edist (f (chainingSequence C N m s)) (f (chainingSequence C N m t)) ^ p) +
      (4 : ℝ≥0∞) ^ p * (⨆ s ∈ C N, edist (f s) (f (chainingSequence C N m s)) ^ p) := by
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ iSup_le fun hst ↦ ?_
  let s' := chainingSequence C N m s; let t' := chainingSequence C N m t
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (C N).exists_max_image (fun u ↦ edist (f u) (f (chainingSequence C N m u))) ⟨s, hs⟩
  have hss' := hu₀_max s hs; have htt' := hu₀_max t ht
  have htri : edist (f s) (f t) ≤
      edist (f s') (f t') + 2 * edist (f u₀) (f (chainingSequence C N m u₀)) := by
    calc edist (f s) (f t)
      _ ≤ edist (f s) (f s') + edist (f s') (f t') + edist (f t') (f t) := edist_triangle4 _ _ _ _
      _ = edist (f s') (f t') + (edist (f s) (f s') + edist (f t) (f t')) := by
          rw [edist_comm (f t') (f t)]; abel
      _ ≤ edist (f s') (f t') + 2 * edist (f u₀) (f (chainingSequence C N m u₀)) := by
          rw [two_mul]; gcongr
  have hfour : (2 : ℝ≥0∞) ^ p * (2 : ℝ≥0∞) ^ p = (4 : ℝ≥0∞) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]; norm_num
  have hrpow : edist (f s) (f t) ^ p ≤ (2 : ℝ≥0∞) ^ p * edist (f s') (f t') ^ p +
      (4 : ℝ≥0∞) ^ p * edist (f u₀) (f (chainingSequence C N m u₀)) ^ p :=
    (ENNReal.rpow_le_rpow htri hp).trans <|
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp, mul_add, ← mul_assoc, hfour]
  have hle1 : edist (f s') (f t') ^ p ≤ ⨆ (a ∈ C N) (b ∈ C N) (_ : edist a b ≤ δ),
      edist (f (chainingSequence C N m a)) (f (chainingSequence C N m b)) ^ p :=
    le_iSup₂_of_le s hs (le_iSup₂_of_le t ht (le_iSup_of_le hst le_rfl))
  have hle2 : edist (f u₀) (f (chainingSequence C N m u₀)) ^ p ≤
      ⨆ u ∈ C N, edist (f u) (f (chainingSequence C N m u)) ^ p :=
    le_iSup₂_of_le u₀ hu₀_mem le_rfl
  exact hrpow.trans (by gcongr)

private lemma sum_Ico_dyadic_le (ε₀ : ℝ≥0) (m N : ℕ) :
    (∑ i ∈ Finset.Ico m N, ((ε₀ / 2 ^ i : ℝ≥0) : ℝ≥0∞)) ≤ 2 * ((ε₀ / 2 ^ m : ℝ≥0) : ℝ≥0∞) := by
  suffices hreal : (∑ i ∈ Finset.Ico m N, ((ε₀ : ℝ) / 2 ^ i)) ≤ 2 * ((ε₀ : ℝ) / 2 ^ m) by
    have hnnreal : (∑ i ∈ Finset.Ico m N, (ε₀ / 2 ^ i : ℝ≥0)) ≤ 2 * (ε₀ / 2 ^ m) := by
      rw [← NNReal.coe_le_coe]; simpa [NNReal.coe_sum] using hreal
    simpa using ENNReal.coe_le_coe.mpr hnnreal
  rw [Finset.sum_Ico_eq_sum_range]
  have hgeom : (∑ k ∈ Finset.range (N - m), ((1 / 2 : ℝ) ^ k)) ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : 0 ≤ (1 / 2 : ℝ) ^ (N - m) := by positivity
    have : ((1 / 2 : ℝ) ^ (N - m) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (N - m)) := by ring
    linarith
  have hrew : (∑ k ∈ Finset.range (N - m), (ε₀ : ℝ) / 2 ^ (m + k)) =
      ((ε₀ : ℝ) / 2 ^ m) * ∑ k ∈ Finset.range (N - m), (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, one_div_pow]; ring
  rw [hrew, mul_comm 2]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)

/-! ### Uniform pair reduction lemma -/

/-- Logarithmic pair reduction on extended pseudo-metric spaces: if `#J ≤ a ^ n`, there exists
`K ⊆ J ×ˢ J` of size at most `a * #J` whose pairs lie within distance `n * c`, uniformly
controlling `c`-close pairwise distances under every map `f : T → E`. -/
theorem pair_reduction.{u, v} {T : Type u} [PseudoEMetricSpace T] {J : Finset T}
    {a c : ℝ≥0∞} {n : ℕ} (hJ_card : (#J : ℝ≥0∞) ≤ a ^ n) :
    ∃ K : Finset (T × T), K ⊆ J ×ˢ J ∧ (#K : ℝ≥0∞) ≤ a * #J ∧
      (∀ s t, (s, t) ∈ K → edist s t ≤ n * c) ∧
      ∀ {E : Type v} [PseudoEMetricSpace E] (f : T → E),
        (⨆ (s : J) (t : {t : J // edist s.1 t.1 ≤ c}), edist (f s.1) (f t.1)) ≤
          2 * ⨆ p : K, edist (f p.1.1) (f p.1.2) := by
  classical
  rcases le_or_gt a 1 with ha1 | ha1
  · refine ⟨∅, Finset.empty_subset _, by simp, by simp, fun {E} _ f ↦ ?_⟩
    have h1 : #J ≤ 1 := mod_cast hJ_card.trans ((ENNReal.pow_le_pow_left ha1).trans_eq (one_pow n))
    exact iSup_le fun s ↦ iSup_le fun t ↦ by simp [Finset.card_le_one.mp h1 s.1 s.2 t.1.1 t.1.2]
  · exact ⟨PairReduction.pairSet J a c, PairReduction.pairSet_subset,
      PairReduction.card_pairSet_le ha1,
      fun _ _ ↦ PairReduction.edist_le_of_mem_pairSet ha1 hJ_card,
      fun {E} _ f ↦ PairReduction.iSup_edist_pairSet ha1 f⟩

/-! ### Finite-set restricted-diameter Kolmogorov moment bound -/

/-- Geometric-series constant `R_p = max(1 / (2 ^ (q - d) - 1), 1 / (2 ^ ((q - d) / p) - 1) ^ p)`
bounding the dyadic chaining tail for all `0 < p` and `d < q`. -/
noncomputable def kolmogorovRp (p q d : ℝ) : ℝ :=
  max (1 / ((2 : ℝ) ^ (q - d) - 1)) (1 / ((2 : ℝ) ^ ((q - d) / p) - 1) ^ p)

/-- Definitional unfolding of `kolmogorovRp`. -/
theorem kolmogorovRp_def (p q d : ℝ) : kolmogorovRp p q d =
    max (1 / ((2 : ℝ) ^ (q - d) - 1)) (1 / ((2 : ℝ) ^ ((q - d) / p) - 1) ^ p) := by rfl

/-- Positivity of `kolmogorovRp p q d` when `0 < p` and `d < q`. -/
theorem kolmogorovRp_pos {p q d : ℝ} (hp : 0 < p) (hqd : d < q) : 0 < kolmogorovRp p q d := by
  rw [kolmogorovRp_def]
  have h1 : 1 < (2 : ℝ) ^ ((q - d) / p) :=
    Real.one_lt_rpow (by norm_num) (div_pos (sub_pos.mpr hqd) hp)
  exact lt_max_of_lt_right (one_div_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr h1) p))

private lemma measurable_biSup_finset {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι)
    {g : ι → Ω → ℝ≥0∞} (hg : ∀ i ∈ S, Measurable (g i)) : Measurable fun ω ↦ ⨆ i ∈ S, g i ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.iSup_insert]
    exact (hg a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma rpow_biSup_finset {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 ≤ p) : (⨆ i ∈ S, f i) ^ p = ⨆ i ∈ S, f i ^ p := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ENNReal.rpow_le_rpow (le_iSup₂_of_le i hi le_rfl) hp)
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := S.exists_max_image f hS
  exact (ENNReal.rpow_le_rpow (iSup₂_le hi₀_max) hp).trans (le_iSup₂_of_le i₀ hi₀_mem le_rfl)

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp0]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (by gcongr)

private lemma lintegral_Lp_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) {p : ℝ} (hp1 : 1 ≤ p) :
    (∫⁻ ω, (∑ i ∈ s, f i ω) ^ p ∂P) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ ω, f i ω ^ p ∂P) ^ (1 / p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_lt_one.trans_le hp1]
  | insert a s has ih =>
    have hs : ∀ i ∈ s, AEMeasurable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hstep := ENNReal.lintegral_Lp_add_le (hf a (Finset.mem_insert_self a s))
      (Finset.aemeasurable_fun_sum s hs) hp1
    simp only [Pi.add_apply, Finset.sum_insert has] at hstep ⊢
    have hih := ih hs; exact hstep.trans (by gcongr)

private lemma sum_rpow_neg_two_le {α : ℝ} (hα : 0 < α) (K : ℕ) :
    (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-α)) ^ (j + 1)) ≤ 1 / ((2 : ℝ) ^ α - 1) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hr_inv : r * (2 : ℝ) ^ α = 1 := by
    dsimp [r]; rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hr_lt_one : r < 1 := by nlinarith
  have hsum : (∑ j ∈ Finset.range K, r ^ (j + 1)) = r * ∑ j ∈ Finset.range K, r ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' r j
  rw [hsum, geom_sum_eq hr_lt_one.ne, show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub], ← mul_div_assoc]
  have hle : r * (1 - r ^ K) / (1 - r) ≤ r / (1 - r) :=
    div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hr_pos.le K]) (by linarith)
  exact hle.trans_eq (by rw [div_eq_div_iff (by linarith) (by linarith)]; nlinarith)

private lemma lintegral_coarse_cover_le {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
    {p q d : ℝ} {M c : ℝ≥0} (hc : 0 < c) (hd : 0 < d) (hX : IsKolmogorovProcess X P p q M)
    {δ : ℝ} (hδ : 0 < δ) {S : Finset T} {εm : ℝ≥0} (hεm : 0 < εm)
    (hS_card : (#S : ℝ) ≤ (c : ℝ) * ((εm : ℝ)⁻¹) ^ d)
    (hεm_le : (εm : ℝ) ≤ δ) (hδ_le : 1 < #S → δ ≤ 4 * (εm : ℝ)) :
    (2 : ℝ≥0∞) ^ p * ∫⁻ ω, (⨆ (s' ∈ S) (t' ∈ S) (_ : edist s' t' ≤ 8 * (εm : ℝ≥0∞)),
        edist (X s' ω) (X t' ω) ^ p) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
        ((4 : ℝ) ^ d * (max 0 (Real.logb 2 ((c : ℝ) * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q)) := by
  have hp : 0 < p := hX.p_pos; have hq : 0 < q := hX.q_pos
  rcases le_or_gt #S 1 with hS1 | hS2
  · have hzero : ∀ ω, (⨆ (s' ∈ S) (t' ∈ S) (_ : edist s' t' ≤ 8 * (εm : ℝ≥0∞)),
        edist (X s' ω) (X t' ω) ^ p) = 0 := fun ω ↦ nonpos_iff_eq_zero.mp <|
      iSup₂_le fun s' hs' ↦ iSup₂_le fun t' ht' ↦ iSup_le fun _ ↦ by
        rw [Finset.card_le_one.mp hS1 s' hs' t' ht', edist_self, ENNReal.zero_rpow_of_pos hp]
    simp [hzero]
  · let B : ℝ := (c : ℝ) * (4 : ℝ) ^ d * δ ^ (-d); let L₀ : ℝ := Real.logb 2 B
    have hεm_r : 0 < (εm : ℝ) := mod_cast hεm
    have hinv_le : (εm : ℝ)⁻¹ ≤ 4 * δ⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hεm_r]
      have h1 : 1 ≤ 4 * (εm : ℝ) / δ := (one_le_div hδ).mpr (hδ_le hS2)
      rw [div_eq_mul_inv] at h1; linarith
    have hS_le_B : (#S : ℝ) ≤ B := by
      have hrpow : ((εm : ℝ)⁻¹) ^ d ≤ (4 : ℝ) ^ d * δ ^ (-d) :=
        (Real.rpow_le_rpow (by positivity) hinv_le hd.le).trans_eq
          (by rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hδ.le,
            Real.rpow_neg hδ.le])
      exact hS_card.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
        (by dsimp [B]; ring))
    have h1_le_L₀ : 1 ≤ L₀ := by
      simpa [L₀] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        ((show (2 : ℝ) ≤ #S by exact_mod_cast hS2).trans hS_le_B)
    have hL₀_pos : 0 < L₀ := zero_lt_one.trans_le h1_le_L₀
    let n : ℕ := ⌊L₀⌋₊ + 1
    have hn_le : (n : ℝ) ≤ 2 * L₀ := by
      have := Nat.floor_le hL₀_pos.le; dsimp [n]; push_cast; linarith
    have hS_pow : (#S : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := by
      have hB_pos : 0 < B := by positivity
      have hn_ge : L₀ ≤ (n : ℝ) := by dsimp [n]; exact_mod_cast (Nat.lt_floor_add_one L₀).le
      have hreal : (#S : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
        (hS_le_B.trans_eq (Real.rpow_logb (by norm_num) (by norm_num) hB_pos).symm).trans
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_ge).trans_eq (by simp))
      exact_mod_cast (show #S ≤ 2 ^ n by exact_mod_cast hreal)
    obtain ⟨K, _, hK_card, hK_dist, hK_sup⟩ :=
      pair_reduction (J := S) (a := 2) (c := 8 * (εm : ℝ≥0∞)) hS_pow
    have hpt : ∀ ω, (⨆ (s' ∈ S) (t' ∈ S) (_ : edist s' t' ≤ 8 * (εm : ℝ≥0∞)),
          edist (X s' ω) (X t' ω) ^ p) ≤
        (2 : ℝ≥0∞) ^ p * ⨆ st ∈ K, edist (X st.1 ω) (X st.2 ω) ^ p := fun ω ↦
      iSup₂_le fun s' hs' ↦ iSup₂_le fun t' ht' ↦ iSup_le fun hdist ↦ by
        let s_sub : S := ⟨s', hs'⟩
        let t_sub : {t : S // edist s_sub.1 t.1 ≤ 8 * (εm : ℝ≥0∞)} := ⟨⟨t', ht'⟩, hdist⟩
        have hle_two := (le_iSup_of_le s_sub (le_iSup_of_le t_sub le_rfl)).trans
          (hK_sup fun u ↦ X u ω)
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · simp [nonpos_iff_eq_zero.mp (by simpa using hle_two : edist (X s' ω) (X t' ω) ≤ 0), hp]
        · have hle_biSup : edist (X s' ω) (X t' ω) ≤ 2 * ⨆ st ∈ K, edist (X st.1 ω) (X st.2 ω) :=
            hle_two.trans (mul_le_mul_of_nonneg_left
              (iSup_le fun p₀ ↦ le_iSup₂_of_le p₀.1 p₀.2 le_rfl) zero_le)
          exact (ENNReal.rpow_le_rpow hle_biSup hp.le).trans_eq
            ((ENNReal.mul_rpow_of_nonneg _ _ hp.le).trans (by rw [rpow_biSup_finset hKne _ hp.le]))
    have hkol := kolmogorov_lintegral_iSup_finset_le hX.IsAEKolmogorovProcess
      (K := K) (ε := (n : ℝ≥0∞) * (8 * (εm : ℝ≥0∞))) (fun st hst ↦ hK_dist st.1 st.2 hst)
    have h2 : ∫⁻ ω, (⨆ (s' ∈ S) (t' ∈ S) (_ : edist s' t' ≤ 8 * (εm : ℝ≥0∞)),
          edist (X s' ω) (X t' ω) ^ p) ∂P ≤
        (2 : ℝ≥0∞) ^ p * ((M : ℝ≥0∞) * (#K : ℝ≥0∞) * ((n : ℝ≥0∞) * (8 * (εm : ℝ≥0∞))) ^ q) :=
      ((lintegral_mono (μ := P) hpt).trans_eq (lintegral_const_mul' ((2 : ℝ≥0∞) ^ p) _
        (ENNReal.rpow_ne_top_of_nonneg hp.le (by simp)))).trans
        (mul_le_mul_of_nonneg_left hkol zero_le)
    refine (mul_le_mul_of_nonneg_left h2 zero_le).trans ?_
    have hnn : (2 : ℝ≥0∞) ^ p * ((2 : ℝ≥0∞) ^ p * ((M : ℝ≥0∞) * (#K : ℝ≥0∞) *
          ((n : ℝ≥0∞) * (8 * (εm : ℝ≥0∞))) ^ q)) =
        (((2 : ℝ≥0) ^ p * ((2 : ℝ≥0) ^ p *
          (M * (#K : ℝ≥0) * (8 * (n : ℝ≥0) * εm) ^ q)) : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast,
        ENNReal.coe_rpow_of_nonneg _ hp.le, ENNReal.coe_rpow_of_nonneg _ hq.le]
      congr 3; congr 1; ring
    rw [hnn, ← ENNReal.ofReal_coe_nnreal, max_eq_right hL₀_pos.le]; push_cast
    refine ENNReal.ofReal_le_ofReal ?_
    have hK_real : (#K : ℝ) ≤ 2 * B :=
      (show (#K : ℝ) ≤ 2 * #S by exact_mod_cast hK_card).trans (by linarith)
    have h8n_le : (8 * (n : ℝ) * (εm : ℝ)) ^ q ≤ (2 : ℝ) ^ (4 * q) * L₀ ^ q * δ ^ q := by
      refine (Real.rpow_le_rpow (by positivity) (by nlinarith : 8 * (n : ℝ) * (εm : ℝ) ≤
        (16 : ℝ) * L₀ * δ) hq.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    have hpow2 : (2 : ℝ) ^ p * (2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (4 * q) =
        (2 : ℝ) ^ (2 * p + 4 * q + 1) := by
      rw [show (2 : ℝ) ^ p * (2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (4 * q) =
        (2 : ℝ) ^ p * (2 : ℝ) ^ p * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (4 * q) by simp]
      repeat rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ((M : ℝ) * (#K : ℝ) * (8 * (n : ℝ) * (εm : ℝ)) ^ q))
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ((M : ℝ) * (2 * B) *
            ((2 : ℝ) ^ (4 * q) * L₀ ^ q * δ ^ q))) := by gcongr
      _ = ((2 : ℝ) ^ p * (2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (4 * q)) * (M : ℝ) * (c : ℝ) *
            (δ ^ (-d) * δ ^ q) * ((4 : ℝ) ^ d * L₀ ^ q) := by dsimp [B]; ring
      _ = (2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
            ((4 : ℝ) ^ d * L₀ ^ q) := by
          rw [hpow2, ← Real.rpow_add hδ, show -d + q = q - d by ring]

private lemma lintegral_chaining_tail_le {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
    {p q d : ℝ} {M c : ℝ≥0} (hd : 0 < d) (hqd : d < q) (hX : IsKolmogorovProcess X P p q M)
    {δ : ℝ} {C : ℕ → Finset T} {ε₀ : ℝ≥0} (hε₀ : 0 < ε₀) {m N : ℕ} (hm : m ≤ N)
    (hcov : ∀ k < N, Metric.IsCover (ε₀ / 2 ^ k) (C (k + 1) : Set T) (C k : Set T))
    (hC_card : ∀ k ≤ N, (#(C k) : ℝ) ≤ (c : ℝ) * (((ε₀ / 2 ^ k : ℝ≥0) : ℝ)⁻¹) ^ d)
    (hεm_le : ((ε₀ / 2 ^ m : ℝ≥0) : ℝ) ≤ δ) :
    (4 : ℝ≥0∞) ^ p * ∫⁻ ω, (⨆ s ∈ C N, edist (X s ω) (X (chainingSequence C N m s) ω) ^ p) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
        kolmogorovRp p q d) := by
  classical
  have hp : 0 < p := hX.p_pos; have hq : 0 < q := hX.q_pos
  have hqd_pos : 0 < q - d := sub_pos.mpr hqd
  rcases (C N).eq_empty_or_nonempty with hCN_empty | hCN
  · simp [hCN_empty]
  let ε : ℕ → ℝ≥0 := fun k ↦ ε₀ / 2 ^ k
  have hε_pos : ∀ k, 0 < (ε k : ℝ) := fun k ↦ by dsimp [ε]; positivity
  let K : ℕ → Finset (T × T) := fun i ↦
    (C N).image fun s ↦ (chainingSequence C N (i + 1) s, chainingSequence C N i s)
  let g : ℕ → Ω → ℝ≥0∞ := fun i ω ↦ ⨆ st ∈ K i, edist (X st.1 ω) (X st.2 ω)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    measurable_biSup_finset (K i) fun _ _ ↦ hX.measurable_edist
  have hpt_sum : ∀ ω, (⨆ s ∈ C N, edist (X s ω) (X (chainingSequence C N m s) ω) ^ p) ≤
      (∑ i ∈ Finset.Ico m N, g i ω) ^ p := fun ω ↦
    iSup₂_le fun s hs ↦ ENNReal.rpow_le_rpow
      ((edist_chaining_image_le_sum C hm (fun u ↦ X u ω) s).trans (Finset.sum_le_sum fun i _ ↦
        le_iSup₂_of_le (chainingSequence C N (i + 1) s, chainingSequence C N i s)
          (Finset.mem_image_of_mem _ hs) le_rfl)) hp.le
  let A_const : ℝ := (2 : ℝ) ^ q * (M : ℝ) * (c : ℝ) * (ε m : ℝ) ^ (q - d)
  have hA_nonneg : 0 ≤ A_const := by positivity
  have hstep_bound : ∀ j < N - m, ∫⁻ ω, g (m + j) ω ^ p ∂P ≤
      ENNReal.ofReal (A_const * ((2 : ℝ) ^ (-(q - d))) ^ (j + 1)) := by
    intro j hj; let i := m + j; have hi_lt : i < N := by omega
    have hK_dist : ∀ st ∈ K i, edist st.1 st.2 ≤ (ε i : ℝ≥0∞) := by
      rintro st hst; rcases Finset.mem_image.mp hst with ⟨s, hs, rfl⟩
      exact edist_chainingSequence_add_one hi_lt hcov hs
    have hkol : ∫⁻ ω, g i ω ^ p ∂P ≤ (M : ℝ≥0∞) * (#(K i) : ℝ≥0∞) * (ε i : ℝ≥0∞) ^ q := by
      rw [show (∫⁻ ω, g i ω ^ p ∂P) = ∫⁻ ω, ⨆ st ∈ K i, edist (X st.1 ω) (X st.2 ω) ^ p ∂P from
        lintegral_congr fun ω ↦ rpow_biSup_finset (hCN.image _) _ hp.le]
      exact kolmogorov_lintegral_iSup_finset_le hX.IsAEKolmogorovProcess hK_dist
    have hcard_le : (#(K i) : ℝ) ≤ (c : ℝ) * ((ε (i + 1) : ℝ)⁻¹) ^ d :=
      (show (#(K i) : ℝ) ≤ _ by exact_mod_cast card_chaining_pair_image_le hi_lt hcov).trans
        (hC_card (i + 1) (by omega))
    have hε_two : (ε i : ℝ) = 2 * (ε (i + 1) : ℝ) := by dsimp [ε]; rw [pow_succ]; ring
    have hε_step : (ε (i + 1) : ℝ) = (ε m : ℝ) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) := by
      dsimp [ε, i]; rw [show m + j + 1 = m + (j + 1) by omega, pow_add,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
    have hε1_pos : 0 < (ε (i + 1) : ℝ) := hε_pos (i + 1)
    have hprod : ((ε (i + 1) : ℝ)⁻¹) ^ d * (ε i : ℝ) ^ q =
        (2 : ℝ) ^ q * (ε (i + 1) : ℝ) ^ (q - d) := by
      rw [hε_two, Real.mul_rpow (by norm_num) hε1_pos.le, Real.inv_rpow hε1_pos.le,
        ← Real.rpow_neg hε1_pos.le, mul_left_comm, ← Real.rpow_add hε1_pos]; congr 2; ring
    have hpow_step : (ε (i + 1) : ℝ) ^ (q - d) =
        (ε m : ℝ) ^ (q - d) * ((2 : ℝ) ^ (-(q - d))) ^ (j + 1) := by
      rw [hε_step, Real.mul_rpow (hε_pos m).le (by positivity)]; congr 1
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(q - d))) (j + 1),
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have halg : (M : ℝ) * (#(K i) : ℝ) * (ε i : ℝ) ^ q ≤
        A_const * ((2 : ℝ) ^ (-(q - d))) ^ (j + 1) := by
      calc (M : ℝ) * (#(K i) : ℝ) * (ε i : ℝ) ^ q
        _ ≤ (M : ℝ) * ((c : ℝ) * ((ε (i + 1) : ℝ)⁻¹) ^ d) * (ε i : ℝ) ^ q := by gcongr
        _ = (M : ℝ) * (c : ℝ) * (((ε (i + 1) : ℝ)⁻¹) ^ d * (ε i : ℝ) ^ q) := by ring
        _ = A_const * ((2 : ℝ) ^ (-(q - d))) ^ (j + 1) := by
            rw [hprod, hpow_step]; dsimp [A_const]; ring
    refine hkol.trans ?_
    rw [show (M : ℝ≥0∞) * (#(K i) : ℝ≥0∞) * (ε i : ℝ≥0∞) ^ q =
      (((M * (#(K i) : ℝ≥0) * (ε i) ^ q : ℝ≥0) : ℝ≥0∞)) by
        simp [ENNReal.coe_rpow_of_nonneg _ hq.le], ← ENNReal.ofReal_coe_nnreal]; push_cast
    exact ENNReal.ofReal_le_ofReal halg
  have htail : ∫⁻ ω, (∑ i ∈ Finset.Ico m N, g i ω) ^ p ∂P ≤
      ENNReal.ofReal (A_const * kolmogorovRp p q d) := by
    rcases le_total p 1 with hp1 | hp1
    · refine ((lintegral_mono fun ω ↦ rpow_finset_sum_le_sum_rpow _ _ hp hp1).trans_eq
        ((lintegral_finsetSum _ fun i _ ↦ (hg_meas i).pow_const p).trans
          (Finset.sum_Ico_eq_sum_range _ _ _))).trans ?_
      refine ((Finset.sum_le_sum fun j hj ↦ hstep_bound j (Finset.mem_range.mp hj)).trans_eq
        ?_).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((sum_rpow_neg_two_le hqd_pos (N - m)).trans
            (by rw [kolmogorovRp_def]; exact le_max_left _ _)) hA_nonneg))
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    · have hLp := lintegral_Lp_finset_sum_le (P := P) (Finset.Ico m N)
        (fun i _ ↦ (hg_meas i).aemeasurable) hp1
      have hsum_Lp : (∑ i ∈ Finset.Ico m N, (∫⁻ ω, g i ω ^ p ∂P) ^ (1 / p)) ≤
          ENNReal.ofReal (A_const ^ (1 / p) * (1 / ((2 : ℝ) ^ ((q - d) / p) - 1))) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine ((Finset.sum_le_sum fun j hj ↦ ENNReal.rpow_le_rpow
          (hstep_bound j (Finset.mem_range.mp hj)) (by positivity)).trans_eq ?_).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (sum_rpow_neg_two_le (div_pos hqd_pos hp) (N - m)) (by positivity)))
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow hA_nonneg (by positivity)]; congr 2
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(q - d))) (j + 1), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-((q - d) / p))) (j + 1),
          ← Real.rpow_mul (by positivity)]; congr 1; ring
      have h2q : 1 < (2 : ℝ) ^ ((q - d) / p) := Real.one_lt_rpow (by norm_num) (div_pos hqd_pos hp)
      have hpow_eq : (ENNReal.ofReal (A_const ^ (1 / p) *
            (1 / ((2 : ℝ) ^ ((q - d) / p) - 1)))) ^ p =
          ENNReal.ofReal (A_const * (1 / ((2 : ℝ) ^ ((q - d) / p) - 1) ^ p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA_nonneg,
          one_div_mul_cancel hp.ne', Real.rpow_one, Real.div_rpow zero_le_one (by linarith),
          Real.one_rpow]
      rw [show ∫⁻ ω, (∑ i ∈ Finset.Ico m N, g i ω) ^ p ∂P =
        ((∫⁻ ω, (∑ i ∈ Finset.Ico m N, g i ω) ^ p ∂P) ^ (1 / p)) ^ p by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]]
      exact ((ENNReal.rpow_le_rpow (hLp.trans hsum_Lp) hp.le).trans_eq hpow_eq).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (by rw [kolmogorovRp_def]; exact le_max_right _ _) hA_nonneg))
  have h4p : (4 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ (2 * p)) := by
    have h4_eq : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    rw [← h4_eq, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]
  have hRp_pos := kolmogorovRp_pos hp hqd
  refine ((mul_le_mul_of_nonneg_left ((lintegral_mono hpt_sum).trans htail) zero_le).trans_eq
    (by rw [h4p, ← ENNReal.ofReal_mul (by positivity)])).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2_le : (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (2 * p + 4 * q + 1) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hδ_rpow : (ε m : ℝ) ^ (q - d) ≤ δ ^ (q - d) :=
    Real.rpow_le_rpow (hε_pos m).le hεm_le hqd_pos.le
  calc (2 : ℝ) ^ (2 * p) * (A_const * kolmogorovRp p q d)
    _ = ((2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ q) * (M : ℝ) * (c : ℝ) * (ε m : ℝ) ^ (q - d) *
          kolmogorovRp p q d := by dsimp [A_const]; ring
    _ ≤ (2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
          kolmogorovRp p q d := by gcongr

/-- Restricted-diameter supremum moment bound over a finite index set `J` for a process satisfying
`ProbabilityTheory.IsKolmogorovProcess`. -/
theorem finite_set_bound_of_edist_le_isKolmogorovProcess {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
    {p q d : ℝ} {M c : ℝ≥0} {J : Finset T}
    (hJ : HasBoundedInternalCoveringNumber (J : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q)
    (hX : IsKolmogorovProcess X P p q M) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ω, (⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal δ), edist (X s ω) (X t ω) ^ p) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
        ((4 : ℝ) ^ d * (max 0 (Real.logb 2 ((c : ℝ) * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q +
          kolmogorovRp p q d)) := by
  classical
  have hp : 0 < p := hX.p_pos; have hq : 0 < q := hX.q_pos
  let J_zero : Finset (T × T) := (J ×ˢ J).filter fun st ↦ edist st.1 st.2 = 0
  have hae_zero : ∀ᵐ ω ∂P, ∀ st ∈ J_zero, edist (X st.1 ω) (X st.2 ω) = 0 :=
    (ae_ball_iff J_zero.countable_toSet).mpr fun _ hst ↦
      hX.edist_eq_zero (Finset.mem_filter.mp hst).2
  by_cases hpos_ex : ∃ s ∈ J, ∃ t ∈ J, 0 < edist s t ∧ edist s t ≤ ENNReal.ofReal δ
  · obtain ⟨s₀, hs₀, t₀, ht₀, hpos₀, hle_δ₀⟩ := hpos_ex
    have hdiam_pos : 0 < Metric.ediam (J : Set T) :=
      hpos₀.trans_le (Metric.edist_le_ediam_of_mem hs₀ ht₀)
    have hdiam_top : Metric.ediam (J : Set T) ≠ ⊤ := (hJ.ediam_lt_top hd).ne
    let ε₀ : ℝ≥0 := (Metric.ediam (J : Set T)).toNNReal
    have hε₀_pos : 0 < ε₀ := ENNReal.toNNReal_pos hdiam_pos.ne' hdiam_top
    have hε₀_coe : (ε₀ : ℝ≥0∞) = Metric.ediam (J : Set T) := ENNReal.coe_toNNReal hdiam_top
    let ε : ℕ → ℝ≥0 := fun n ↦ ε₀ / 2 ^ n
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos hε₀_pos (pow_pos (by norm_num) n)
    have hε_le_diam : ∀ n, (ε n : ℝ≥0∞) ≤ Metric.ediam (J : Set T) := fun n ↦
      hε₀_coe ▸ ENNReal.coe_le_coe.mpr (div_le_self zero_le (one_le_pow₀ (by norm_num)))
    let J_all_pos : Finset (T × T) := (J ×ˢ J).filter fun st ↦ 0 < edist st.1 st.2
    obtain ⟨st_min, hst_min_mem, hst_min_le⟩ :=
      J_all_pos.exists_min_image (fun st ↦ edist st.1 st.2)
        ⟨(s₀, t₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₀, ht₀⟩, hpos₀⟩⟩
    let d_min : ℝ≥0∞ := edist st_min.1 st_min.2
    have hd_min_pos : 0 < d_min := (Finset.mem_filter.mp hst_min_mem).2
    have hd_min_le_δ : d_min ≤ ENNReal.ofReal δ :=
      (hst_min_le (s₀, t₀)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₀, ht₀⟩, hpos₀⟩)).trans hle_δ₀
    have hd_min_top : d_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd_min_le_δ
    obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, (ε N : ℝ≥0∞) < d_min := by
      have hd_r_pos : 0 < d_min.toReal := ENNReal.toReal_pos hd_min_pos.ne' hd_min_top
      have hε₀_r : 0 < (ε₀ : ℝ) := mod_cast hε₀_pos
      obtain ⟨N, hN⟩ :=
        exists_pow_lt_of_lt_one (div_pos hd_r_pos hε₀_r) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, ?_⟩
      rw [← ENNReal.ofReal_toReal hd_min_top, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_r_pos).mpr
        ((by dsimp [ε]; rw [one_div_pow]; ring : (ε N : ℝ) =
          (1 / 2 : ℝ) ^ N * (ε₀ : ℝ)).trans_lt ((lt_div_iff₀ hε₀_r).mp hN))
    have hcov_ne_top : ∀ n, Metric.coveringNumber (ε n) (J : Set T) ≠ ⊤ :=
      fun n ↦ hJ.coveringNumber_ne_top hd.le (hε_pos n)
    let C : ℕ → Finset T := fun n ↦
      (Metric.finite_minimalCover (ε := ε n) (A := (J : Set T))).toFinset
    have hC_coe : ∀ n, (C n : Set T) = Metric.minimalCover (ε n) (J : Set T) :=
      fun _ ↦ Set.Finite.coe_toFinset _
    have hC_sub_J : ∀ n, C n ⊆ J := fun n _ hx ↦
      Finset.mem_coe.mp (Metric.minimalCover_subset (by rwa [← hC_coe n, Finset.mem_coe]))
    have hC_cov_J : ∀ n, Metric.IsCover (ε n) (J : Set T) (C n : Set T) := fun n ↦ by
      rw [hC_coe n]; exact Metric.isCover_minimalCover (hcov_ne_top n)
    have hC_cov_step : ∀ k < N, Metric.IsCover (ε k) (C (k + 1) : Set T) (C k : Set T) :=
      fun k _ ↦ (hC_cov_J k).anti (Finset.coe_subset.mpr (hC_sub_J (k + 1)))
    have hC_card : ∀ n, (#(C n) : ℝ) ≤ (c : ℝ) * ((ε n : ℝ)⁻¹) ^ d := fun n ↦ by
      have h1 : (#(C n) : ℝ≥0∞) ≤ (c : ℝ≥0∞) * ((ε n : ℝ≥0∞)⁻¹) ^ d := by
        rw [show (#(C n) : ℝ≥0∞) = ((C n : Set T).encard : ℝ≥0∞) by simp, hC_coe n,
          Metric.encard_minimalCover (hcov_ne_top n)]
        exact (hasBoundedInternalCoveringNumber_iff.mp hJ) (ε n) (hε_pos n) (hε_le_diam n)
      have hεn_pos : 0 < (ε n : ℝ) := mod_cast hε_pos n
      rw [← ENNReal.ofReal_natCast #(C n), show (c : ℝ≥0∞) * ((ε n : ℝ≥0∞)⁻¹) ^ d =
        ENNReal.ofReal ((c : ℝ) * ((ε n : ℝ)⁻¹) ^ d) by
          rw [← ENNReal.coe_inv (hε_pos n).ne', ← ENNReal.coe_rpow_of_nonneg _ hd.le,
            ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]; push_cast; rfl] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hzero_of_cov : ∀ {x y : T}, x ∈ J → y ∈ C N → edist x y ≤ ε N → edist x y = 0 := by
      intro x y hx hy hdist; by_contra hne
      have hmem : (x, y) ∈ J_all_pos :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hC_sub_J N hy⟩, pos_iff_ne_zero.mpr hne⟩
      exact (lt_of_le_of_lt (hst_min_le _ hmem) (lt_of_le_of_lt hdist hN_lt)).false
    have hCN_ae : ∀ᵐ ω ∂P, (⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal δ),
          edist (X s ω) (X t ω) ^ p) ≤
        ⨆ (s' ∈ C N) (t' ∈ C N) (_ : edist s' t' ≤ ENNReal.ofReal δ),
          edist (X s' ω) (X t' ω) ^ p := by
      filter_upwards [hae_zero] with ω hω
      refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ iSup_le fun hle_δ ↦ ?_
      obtain ⟨s', hs'_mem, hs'_dist⟩ := hC_cov_J N hs
      obtain ⟨t', ht'_mem, ht'_dist⟩ := hC_cov_J N ht
      have hs'C : s' ∈ C N := Finset.mem_coe.mp hs'_mem
      have ht'C : t' ∈ C N := Finset.mem_coe.mp ht'_mem
      have hss' := hzero_of_cov hs hs'C hs'_dist; have htt' := hzero_of_cov ht ht'C ht'_dist
      have hs't'_le : edist s' t' ≤ ENNReal.ofReal δ := by
        calc edist s' t' ≤ edist s' s + edist s t + edist t t' := edist_triangle4 _ _ _ _
          _ = edist s t := by rw [edist_comm s' s, hss', htt']; simp
          _ ≤ ENNReal.ofReal δ := hle_δ
      have hXs : edist (X s ω) (X s' ω) = 0 :=
        hω (s, s') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hC_sub_J N hs'C⟩, hss'⟩)
      have hXt : edist (X t ω) (X t' ω) = 0 :=
        hω (t, t') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hC_sub_J N ht'C⟩, htt'⟩)
      have hX_le : edist (X s ω) (X t ω) ≤ edist (X s' ω) (X t' ω) := by
        calc edist (X s ω) (X t ω)
          _ ≤ edist (X s ω) (X s' ω) + edist (X s' ω) (X t' ω) + edist (X t' ω) (X t ω) :=
              edist_triangle4 _ _ _ _
          _ = edist (X s' ω) (X t' ω) := by rw [edist_comm (X t' ω) (X t ω), hXs, hXt]; simp
      exact (ENNReal.rpow_le_rpow hX_le hp.le).trans
        (le_iSup₂_of_le s' hs'C (le_iSup₂_of_le t' ht'C (le_iSup_of_le hs't'_le le_rfl)))
    refine (lintegral_mono_ae hCN_ae).trans ?_
    have hεN_lt_δ : (ε N : ℝ) < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp
      (by simpa [ENNReal.ofReal_coe_nnreal] using hN_lt.trans_le hd_min_le_δ)
    have hex_m : ∃ k, (ε k : ℝ) ≤ δ := ⟨N, hεN_lt_δ.le⟩
    let m : ℕ := Nat.find hex_m
    have hm_le_N : m ≤ N := Nat.find_min' hex_m hεN_lt_δ.le
    have hεm_le : (ε m : ℝ) ≤ δ := Nat.find_spec hex_m
    have hC0_le : m = 0 → #(C m) ≤ 1 := fun hm0 ↦ by
      rw [hm0]
      have henc : (C 0 : Set T).encard = 1 := by
        rw [hC_coe 0, Metric.encard_minimalCover (hcov_ne_top 0)]
        exact Metric.coveringNumber_eq_one_of_ediam_le ⟨s₀, hs₀⟩ (by simp [ε, hε₀_coe])
      exact (show #(C 0) = 1 by exact_mod_cast henc).le
    have hδ_le_4 : 0 < m → δ ≤ 4 * (ε m : ℝ) := fun hm_pos ↦ by
      have hlt : δ < (ε (m - 1) : ℝ) := not_le.mp (Nat.find_min hex_m (by omega))
      have heq : (ε (m - 1) : ℝ) = 2 * (ε m : ℝ) := by
        dsimp [ε]; conv_rhs => rw [(Nat.sub_add_cancel hm_pos).symm, pow_succ]
        ring
      have : 0 < (ε m : ℝ) := mod_cast hε_pos m; linarith
    let F1 : Ω → ℝ≥0∞ := fun ω ↦
      ⨆ (s' ∈ C m) (t' ∈ C m) (_ : edist s' t' ≤ 8 * (ε m : ℝ≥0∞)), edist (X s' ω) (X t' ω) ^ p
    have hF1_meas : Measurable F1 :=
      measurable_biSup_finset (C m) fun s' _ ↦ measurable_biSup_finset (C m) fun t' _ ↦ by
        by_cases h : edist s' t' ≤ 8 * (ε m : ℝ≥0∞)
        · simpa [h] using hX.measurable_edist.pow_const p
        · simp [h]
    have hpt_decomp : ∀ ω, (⨆ (s' ∈ C N) (t' ∈ C N) (_ : edist s' t' ≤ ENNReal.ofReal δ),
          edist (X s' ω) (X t' ω) ^ p) ≤ (2 : ℝ≥0∞) ^ p * F1 ω +
        (4 : ℝ≥0∞) ^ p * ⨆ s ∈ C N, edist (X s ω) (X (chainingSequence C N m s) ω) ^ p := by
      intro ω
      have hinner : (⨆ (s ∈ C N) (t ∈ C N) (_ : edist s t ≤ ENNReal.ofReal δ),
            edist (X (chainingSequence C N m s) ω) (X (chainingSequence C N m t) ω) ^ p) ≤ F1 ω :=
        iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ iSup_le fun hst ↦ by
          have hs_mem := chainingSequence_mem hm_le_N hC_cov_step hs
          have ht_mem := chainingSequence_mem hm_le_N hC_cov_step ht
          have hdist : edist (chainingSequence C N m s) (chainingSequence C N m t) ≤
              8 * (ε m : ℝ≥0∞) := by
            rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
            · simp [Finset.card_le_one.mp (hC0_le hm0) _ hs_mem _ ht_mem]
            · have hsum := sum_Ico_dyadic_le ε₀ m N
              have h1 := (edist_chainingSequence_le_sum hm_le_N hC_cov_step hs).trans hsum
              have h2 := edist_chainingSequence_le_sum hm_le_N hC_cov_step ht
              rw [edist_comm] at h2
              have hδ_enn : ENNReal.ofReal δ ≤ 4 * (ε m : ℝ≥0∞) := by
                rw [show 4 * (ε m : ℝ≥0∞) = ENNReal.ofReal (4 * (ε m : ℝ)) by
                  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                    ENNReal.ofReal_coe_nnreal]]
                exact ENNReal.ofReal_le_ofReal (hδ_le_4 hm_pos)
              calc edist (chainingSequence C N m s) (chainingSequence C N m t)
                _ ≤ edist (chainingSequence C N m s) s + edist s t +
                      edist t (chainingSequence C N m t) := edist_triangle4 _ _ _ _
                _ ≤ 2 * (ε m : ℝ≥0∞) + 4 * (ε m : ℝ≥0∞) + 2 * (ε m : ℝ≥0∞) :=
                    add_le_add (add_le_add h1 (hst.trans hδ_enn)) (h2.trans hsum)
                _ = 8 * (ε m : ℝ≥0∞) := by ring
          exact le_iSup₂_of_le _ hs_mem (le_iSup₂_of_le _ ht_mem (le_iSup_of_le hdist le_rfl))
      exact (scale_change_rpow C m N (fun u ↦ X u ω) (ENNReal.ofReal δ) hp.le).trans (by gcongr)
    have hRp_pos := kolmogorovRp_pos hp hqd
    let K_term1 : ℝ := (2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
      ((4 : ℝ) ^ d * (max 0 (Real.logb 2 ((c : ℝ) * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q)
    let K_term2 : ℝ := (2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
      kolmogorovRp p q d
    rw [show ENNReal.ofReal ((2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
        ((4 : ℝ) ^ d * (max 0 (Real.logb 2 ((c : ℝ) * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q +
          kolmogorovRp p q d)) = ENNReal.ofReal K_term1 + ENNReal.ofReal K_term2 by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
      dsimp [K_term1, K_term2]; ring]
    refine ((lintegral_mono hpt_decomp).trans_eq ?_).trans
      (add_le_add (lintegral_coarse_cover_le hc hd hX hδ (hε_pos m) (hC_card m) hεm_le
        (fun hgt ↦ hδ_le_4 (Nat.pos_of_ne_zero fun hm0 ↦ not_le.mpr hgt (hC0_le hm0))))
        (lintegral_chaining_tail_le hd hqd hX hε₀_pos hm_le_N hC_cov_step (fun k _ ↦ hC_card k)
          hεm_le))
    rw [lintegral_add_left (hF1_meas.const_mul _),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (by simp)),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (by simp))]
  · have hae_eq0 : (fun ω ↦ ⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal δ),
        edist (X s ω) (X t ω) ^ p) =ᵐ[P] 0 := by
      filter_upwards [hae_zero] with ω hω
      refine nonpos_iff_eq_zero.mp (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ iSup_le fun hle ↦ ?_)
      have h0 : edist s t = 0 := by
        by_contra hne; exact hpos_ex ⟨s, hs, t, ht, pos_iff_ne_zero.mpr hne, hle⟩
      simp [hω (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, h0⟩), hp]
    simp [lintegral_congr_ae hae_eq0]

/-- Restricted-diameter supremum moment bound over a finite index set `J` for any modification of
a process satisfying the Kolmogorov condition (`ProbabilityTheory.IsAEKolmogorovProcess`). -/
theorem finite_set_bound_of_edist_le {T Ω E : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
    {p q d : ℝ} {M c : ℝ≥0} {J : Finset T}
    (hJ : HasBoundedInternalCoveringNumber (J : Set T) c d)
    (hc : 0 < c) (hd : 0 < d) (hqd : d < q)
    (hX : IsAEKolmogorovProcess X P p q M) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ω, (⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal δ), edist (X s ω) (X t ω) ^ p) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p + 4 * q + 1) * (M : ℝ) * (c : ℝ) * δ ^ (q - d) *
        ((4 : ℝ) ^ d * (max 0 (Real.logb 2 ((c : ℝ) * (4 : ℝ) ^ d * δ ^ (-d)))) ^ q +
          kolmogorovRp p q d)) := by
  have hae_J : ∀ᵐ ω ∂P, ∀ s ∈ J, X s ω = hX.mk X s ω :=
    (ae_ball_iff J.countable_toSet).mpr fun s _ ↦ hX.ae_eq_mk s
  have hcongr : (fun ω ↦ ⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal δ),
        edist (X s ω) (X t ω) ^ p) =ᵐ[P]
      fun ω ↦ ⨆ (s ∈ J) (t ∈ J) (_ : edist s t ≤ ENNReal.ofReal δ),
        edist (hX.mk X s ω) (hX.mk X t ω) ^ p := by
    filter_upwards [hae_J] with ω hω
    exact iSup_congr fun s ↦ iSup_congr fun hs ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦
      iSup_congr fun _ ↦ by rw [hω s hs, hω t ht]
  rw [lintegral_congr_ae hcongr]
  exact finite_set_bound_of_edist_le_isKolmogorovProcess hJ hc hd hqd hX.IsKolmogorovProcess_mk hδ

end Papers.arxiv_2511_20118
