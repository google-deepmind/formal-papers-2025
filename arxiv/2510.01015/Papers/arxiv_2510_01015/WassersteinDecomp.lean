module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid

import TauCeti.MeasureTheory.OptimalTransport.Duality.Compact
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Rescaled Split Measures, Multiscale Bounds, and Wasserstein Decompositions

Formalizes the rescaled Mainini split-measure API, Proposition 2.1, Appendix A Propositions
A.1–A.4, and the Section 3.1 rescaling duality identities of Lager, Mordant, and Moscovich
(`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`):

1. **Rescaled split measures**: probability normalization and Bochner integral identities for
   `Papers.arxiv_2510_01015.rescaledSplitPosMeasure` and
   `Papers.arxiv_2510_01015.rescaledSplitNegMeasure` on
   `Papers.arxiv_2510_01015.TorusGrid n`.
2. **Multiscale dyadic bound**: `Papers.arxiv_2510_01015.prop_multiscale` specializing the
   dyadic partition upper bound to bounded pseudometric measurable spaces.
3. **Appendix Wasserstein decomposition propositions**:
   `Papers.arxiv_2510_01015.prop_wasserstein_distance_decomposition_edist`,
   `Papers.arxiv_2510_01015.prop_wasserstein_distance_decomposition`,
   `Papers.arxiv_2510_01015.prop_wasserstein_distance_decomposition_of_boundedSpace`,
   `Papers.arxiv_2510_01015.prop_additive_noise_wasserstein`,
   `Papers.arxiv_2510_01015.prop_decomposition_via_kr_duality`, and
   `Papers.arxiv_2510_01015.prop_wp_to_w1_on_noisy_images` (Appendix A, Propositions A.1–A.4).
4. **Rescaling duality and deterministic Kantorovich–Rubinstein identity**:
   `Papers.arxiv_2510_01015.rescaled_wp_duality_decomposition` and
   `Papers.arxiv_2510_01015.thm_noiseImpact_deterministic`.

## Main declarations

- **Rescaled split measures**:
  `Papers.arxiv_2510_01015.isProbabilityMeasure_rescaledSplitPosMeasure`,
  `Papers.arxiv_2510_01015.isProbabilityMeasure_rescaledSplitNegMeasure`,
  `Papers.arxiv_2510_01015.integral_rescaledSplitPosMeasure`,
  `Papers.arxiv_2510_01015.integral_rescaledSplitNegMeasure`.
- **Multiscale proposition**: `Papers.arxiv_2510_01015.prop_multiscale`.
- **Appendix propositions**:
  `Papers.arxiv_2510_01015.prop_wasserstein_distance_decomposition_edist`,
  `Papers.arxiv_2510_01015.prop_wasserstein_distance_decomposition`,
  `Papers.arxiv_2510_01015.prop_wasserstein_distance_decomposition_of_boundedSpace`,
  `Papers.arxiv_2510_01015.prop_additive_noise_wasserstein`,
  `Papers.arxiv_2510_01015.prop_decomposition_via_kr_duality`,
  `Papers.arxiv_2510_01015.prop_wp_to_w1_on_noisy_images`.
- **Rescaling duality and deterministic noise impact**:
  `Papers.arxiv_2510_01015.rescaled_wp_duality_decomposition`,
  `Papers.arxiv_2510_01015.thm_noiseImpact_deterministic`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 2: `isProbabilityMeasure_rescaledSplitPosMeasure`,
    `isProbabilityMeasure_rescaledSplitNegMeasure`, `integral_rescaledSplitPosMeasure`, and
    `integral_rescaledSplitNegMeasure`.
  - Section 2 (Proposition 2.1, `ICML_camera_ready_for_arxiv.tex:215-240`): `prop_multiscale`.
  - Section 3.1: `rescaled_wp_duality_decomposition`.
  - Section 3.1 (Theorem 3.1, `ICML_camera_ready_for_arxiv.tex:266-281`):
    `thm_noiseImpact_deterministic`.
  - Appendix A (Propositions A.1–A.4, `ICML_camera_ready_for_arxiv.tex:623-765`):
    `prop_wasserstein_distance_decomposition_edist`,
    `prop_wasserstein_distance_decomposition`,
    `prop_wasserstein_distance_decomposition_of_boundedSpace`,
    `prop_additive_noise_wasserstein`, `prop_decomposition_via_kr_duality`, and
    `prop_wp_to_w1_on_noisy_images`.

## Formalization notes

- (Proposition 2.1, `ICML_camera_ready_for_arxiv.tex:215-240`): the text omits the
  `diam(S)` factor in the cell-diameter condition, writing `diam(Q) \le \delta^k` rather than
  `diam(Q) \le \delta^k \cdot diam(S)`. In `Papers.arxiv_2510_01015.prop_multiscale`, this is
  formulated using `MeasureTheory.IsDyadicPartition`, which enforces the `diam(S)`-scaled diameter
  bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Rescaled split measures -/

section RescaledSplitMeasures

/-- When `0 < splitPosMass μ ν`, `Papers.arxiv_2510_01015.rescaledSplitPosMeasure μ ν` is a
probability measure. -/
theorem isProbabilityMeasure_rescaledSplitPosMeasure {n : ℕ} {μ ν : TorusGrid n → ℝ}
    (hpos : 0 < splitPosMass μ ν) :
    IsProbabilityMeasure (rescaledSplitPosMeasure μ ν) := by
  refine ⟨?_⟩
  rw [rescaledSplitPosMeasure_apply, splitPosPartMeasure_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

/-- When `0 < splitNegMass μ ν`, `Papers.arxiv_2510_01015.rescaledSplitNegMeasure μ ν` is a
probability measure. -/
theorem isProbabilityMeasure_rescaledSplitNegMeasure {n : ℕ} {μ ν : TorusGrid n → ℝ}
    (hpos : 0 < splitNegMass μ ν) :
    IsProbabilityMeasure (rescaledSplitNegMeasure μ ν) := by
  refine ⟨?_⟩
  rw [rescaledSplitNegMeasure_apply, splitNegPartMeasure_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

/-- Bochner integral against `Papers.arxiv_2510_01015.rescaledSplitPosMeasure μ ν`. -/
theorem integral_rescaledSplitPosMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) (f : TorusGrid n → ℝ) :
    ∫ x, f x ∂rescaledSplitPosMeasure μ ν =
      (splitPosMass μ ν)⁻¹ * ∫ x, f x ∂splitPosPartMeasure μ ν := by
  rw [rescaledSplitPosMeasure_def, integral_smul_measure (f := f), smul_eq_mul]
  rcases eq_or_lt_of_le (splitPosMass_nonneg μ ν) with h0 | hpos
  · have hzero : splitPosPartMeasure μ ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, splitPosPartMeasure_univ, ← h0, ENNReal.ofReal_zero]
    rw [← h0, inv_zero, zero_mul, hzero, integral_zero_measure, mul_zero]
  · rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.toReal_ofReal (inv_nonneg.2 hpos.le)]

/-- Bochner integral against `Papers.arxiv_2510_01015.rescaledSplitNegMeasure μ ν`. -/
theorem integral_rescaledSplitNegMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) (f : TorusGrid n → ℝ) :
    ∫ x, f x ∂rescaledSplitNegMeasure μ ν =
      (splitNegMass μ ν)⁻¹ * ∫ x, f x ∂splitNegPartMeasure μ ν := by
  rw [rescaledSplitNegMeasure_def, integral_smul_measure (f := f), smul_eq_mul]
  rcases eq_or_lt_of_le (splitNegMass_nonneg μ ν) with h0 | hpos
  · have hzero : splitNegPartMeasure μ ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, splitNegPartMeasure_univ, ← h0, ENNReal.ofReal_zero]
    rw [← h0, inv_zero, zero_mul, hzero, integral_zero_measure, mul_zero]
  · rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.toReal_ofReal (inv_nonneg.2 hpos.le)]

end RescaledSplitMeasures

/-! ### 2. Multiscale dyadic partition bound -/

section Multiscale

/-- Dyadic multiscale upper bound on `W_p(μ, ν) ^ p` for probability measures on a bounded
pseudometric space with jointly measurable extended distance and a
`MeasureTheory.IsDyadicPartition`. -/
theorem prop_multiscale
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : MeasureTheory.IsDyadicPartition kStar ι Q δ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
      Metric.diam (Set.univ : Set X) ^ p *
        (δ ^ (p * (kStar : ℝ)) +
          ∑ k ∈ Finset.Icc 1 kStar,
            δ ^ (p * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) :=
  MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition' hd (zero_lt_one.trans_le hp) μ ν hD

end Multiscale

/-! ### 3. Appendix Wasserstein decomposition propositions -/

section AppendixPropositions

/-- Overlap-dropping inequality in `ℝ≥0∞`: for finite measures `μ` and `ν`,
`W_p(μ, ν) ^ p ≤ W_p((μ - ν)_+, (μ - ν)_-) ^ p`. -/
theorem prop_wasserstein_distance_decomposition_edist
    {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  simpa only [ENNReal.toReal_ofReal hp0] using
    wassersteinEDist_rpow_le_jordanDecomposition_sub hd (ENNReal.ofReal p) μ ν

/-- Overlap-dropping inequality in `ℝ` for finite measures when the residual Wasserstein distance
is finite. -/
theorem prop_wasserstein_distance_decomposition
    {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ≠ ⊤) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart).toReal ^ p := by
  have hle := wassersteinDist_le_jordanDecomposition_sub hd (ENNReal.ofReal p) hfin
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hle (zero_le_one.trans hp)

/-- Bounded-space specialization of the overlap-dropping inequality for equal-mass finite
measures. -/
theorem prop_wasserstein_distance_decomposition_of_boundedSpace
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart).toReal ^ p := by
  have hle := wassersteinDist_le_jordanDecomposition_sub_of_boundedSpace
    (ENNReal.ofReal p) hmass
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hle (zero_le_one.trans hp)

/-- Single-image additive noise upper bound on `Papers.arxiv_2510_01015.TorusGrid n`: for any
grid signal `μ : TorusGrid n → ℝ`, zero-sum perturbation `ε : TorusGrid n → ℝ`, and `p : ℝ`,
`W_p^±(μ, μ + ε) ≤ W_p(ε_-, ε_+)`. -/
theorem prop_additive_noise_wasserstein {n : ℕ} (p : ℝ)
    (μ : TorusGrid n → ℝ) {ε : TorusGrid n → ℝ} (hε : ∑ x : TorusGrid n, ε x = 0) :
    signedWassersteinDist (ENNReal.ofReal p) (discreteSignedMeasure μ)
        (discreteSignedMeasure (μ + ε)) ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (gridMeasure (-ε)) (gridMeasure ε)).toReal := by
  rw [discreteSignedMeasure_add]
  have hεu : discreteSignedMeasure ε Set.univ = 0 := by rw [discreteSignedMeasure_univ, hε]
  have hle := signedWassersteinDist_add_right_le_of_boundedSpace
    (ENNReal.ofReal p) (discreteSignedMeasure μ) hεu
  rwa [← gridMeasure_neg_eq_negPart ε, ← gridMeasure_eq_posPart ε] at hle

private lemma gridMeasure_neg_eq_zero_of_nonneg {n : ℕ} {μ : TorusGrid n → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) : gridMeasure (-μ) = 0 := by
  rw [gridMeasure_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Pi.neg_apply, ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hμ x)), zero_smul]

/-- Decomposition via Kantorovich–Rubinstein duality on
`Papers.arxiv_2510_01015.TorusGrid n`: for nonnegative equal-mass images `μ, ν` and zero-sum
noises `ε_μ, ε_ν`,
`W_1((μ + ε_μ - ν - ε_ν)_+, (ν + ε_ν - μ - ε_μ)_+) ≤`
`W_1(μ, ν) + W_1((ε_μ - ε_ν)_+, (ε_μ - ε_ν)_-)`. -/
theorem prop_decomposition_via_kr_duality {n : ℕ} {μ ν ε_μ ε_ν : TorusGrid n → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    (hεμ : ∑ x : TorusGrid n, ε_μ x = 0) (hεν : ∑ x : TorusGrid n, ε_ν x = 0) :
    (TauCeti.wassersteinEDist 1 (gridMeasure (μ + ε_μ - ν - ε_ν))
        (gridMeasure (ν + ε_ν - μ - ε_μ))).toReal ≤
      (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal +
        (TauCeti.wassersteinEDist 1 (gridMeasure (ε_μ - ε_ν))
          (gridMeasure (ε_ν - ε_μ))).toReal := by
  have hμν_univ : discreteSignedMeasure μ Set.univ = discreteSignedMeasure ν Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, hsum]
  have hε_univ : discreteSignedMeasure ε_μ Set.univ = discreteSignedMeasure ε_ν Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, hεμ, hεν]
  have hED := wassersteinEDist_one_jordanDecomposition_add_le_of_boundedSpace hμν_univ hε_univ
  have hsub1 : discreteSignedMeasure μ + discreteSignedMeasure ε_μ - discreteSignedMeasure ν -
      discreteSignedMeasure ε_ν = discreteSignedMeasure (μ + ε_μ - ν - ε_ν) := by
    rw [← discreteSignedMeasure_add, ← discreteSignedMeasure_sub, ← discreteSignedMeasure_sub]
  have hsub2 : discreteSignedMeasure ν + discreteSignedMeasure ε_ν - discreteSignedMeasure μ -
      discreteSignedMeasure ε_μ = discreteSignedMeasure (ν + ε_ν - μ - ε_μ) := by
    rw [← discreteSignedMeasure_add, ← discreteSignedMeasure_sub, ← discreteSignedMeasure_sub]
  have hpos1 : (discreteSignedMeasure (μ + ε_μ - ν - ε_ν)).toJordanDecomposition.posPart =
      gridMeasure (μ + ε_μ - ν - ε_ν) := (gridMeasure_eq_posPart _).symm
  have hpos2 : (discreteSignedMeasure (ν + ε_ν - μ - ε_μ)).toJordanDecomposition.posPart =
      gridMeasure (ν + ε_ν - μ - ε_μ) := (gridMeasure_eq_posPart _).symm
  have hε_sub : discreteSignedMeasure ε_μ - discreteSignedMeasure ε_ν =
      discreteSignedMeasure (ε_μ - ε_ν) := (discreteSignedMeasure_sub _ _).symm
  have hε_pos : (discreteSignedMeasure (ε_μ - ε_ν)).toJordanDecomposition.posPart =
      gridMeasure (ε_μ - ε_ν) := (gridMeasure_eq_posPart _).symm
  have hε_neg : (discreteSignedMeasure (ε_μ - ε_ν)).toJordanDecomposition.negPart =
      gridMeasure (ε_ν - ε_μ) := by rw [← gridMeasure_neg_eq_negPart, neg_sub]
  have hWμν : signedWassersteinEDist 1 (discreteSignedMeasure μ) (discreteSignedMeasure ν) =
      TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν) := by
    rw [signedWassersteinEDist_discreteSignedMeasure, splitPosPartMeasure_def,
      splitNegPartMeasure_def, gridMeasure_neg_eq_zero_of_nonneg hν,
      gridMeasure_neg_eq_zero_of_nonneg hμ, add_zero, add_zero]
  rw [hsub1, hsub2, hpos1, hpos2, hε_sub, hε_pos, hε_neg, hWμν] at hED
  have hfin1 : TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν) ≠ ⊤ := by
    rw [← hWμν]
    exact signedWassersteinEDist_ne_top 1 hμν_univ
  have hfin2 : TauCeti.wassersteinEDist 1 (gridMeasure (ε_μ - ε_ν))
      (gridMeasure (ε_ν - ε_μ)) ≠ ⊤ := by
    have hneg_eq : gridMeasure (ε_ν - ε_μ) = gridMeasure (-(ε_μ - ε_ν)) := by rw [neg_sub]
    rw [hneg_eq, gridMeasure_eq_posPart, gridMeasure_neg_eq_negPart, ← hε_sub,
      ← signedWassersteinEDist_one_eq_jordanDecomposition_of_boundedSpace hε_univ]
    exact signedWassersteinEDist_ne_top 1 hε_univ
  rw [← ENNReal.toReal_add hfin1 hfin2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) hED

/-- Bounded-diameter `W_p`-to-`W_1` reduction for two noisy images on
`Papers.arxiv_2510_01015.TorusGrid n` (`1 ≤ p`). -/
theorem prop_wp_to_w1_on_noisy_images {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {μ ν ε_μ ε_ν : TorusGrid n → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    (hεμ : ∑ x : TorusGrid n, ε_μ x = 0) (hεν : ∑ x : TorusGrid n, ε_ν x = 0) :
    signedWassersteinDist (ENNReal.ofReal p) (discreteSignedMeasure (μ + ε_μ))
        (discreteSignedMeasure (ν + ε_ν)) ≤
      (√2 / 2) ^ (1 - p⁻¹) *
        ((TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal +
          (TauCeti.wassersteinEDist 1 (gridMeasure (ε_μ - ε_ν))
            (gridMeasure (ε_ν - ε_μ))).toReal) ^ p⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hμν_univ : discreteSignedMeasure μ Set.univ = discreteSignedMeasure ν Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, hsum]
  have hε_univ : discreteSignedMeasure ε_μ Set.univ = discreteSignedMeasure ε_ν Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, hεμ, hεν]
  have h1 := signedWassersteinDist_add_le_sub_of_boundedSpace (ENNReal.ofReal p) hμν_univ hε_univ
  have hsub_eq : discreteSignedMeasure μ + discreteSignedMeasure ε_μ -
      (discreteSignedMeasure ν + discreteSignedMeasure ε_ν) =
      discreteSignedMeasure (μ + ε_μ - ν - ε_ν) := by
    rw [← discreteSignedMeasure_add, ← discreteSignedMeasure_add, ← discreteSignedMeasure_sub]
    congr 1; ext x; simp [Pi.sub_apply, Pi.add_apply]; ring
  have hneg_eq : -(μ + ε_μ - ν - ε_ν) = ν + ε_ν - μ - ε_μ := by ext x; simp; ring
  have hpos_eq : (discreteSignedMeasure μ + discreteSignedMeasure ε_μ -
      (discreteSignedMeasure ν + discreteSignedMeasure ε_ν)).toJordanDecomposition.posPart =
      gridMeasure (μ + ε_μ - ν - ε_ν) := by rw [hsub_eq, ← gridMeasure_eq_posPart]
  have hnegp_eq : (discreteSignedMeasure μ + discreteSignedMeasure ε_μ -
      (discreteSignedMeasure ν + discreteSignedMeasure ε_ν)).toJordanDecomposition.negPart =
      gridMeasure (ν + ε_ν - μ - ε_μ) := by rw [hsub_eq, ← gridMeasure_neg_eq_negPart, hneg_eq]
  rw [hpos_eq, hnegp_eq, ← discreteSignedMeasure_add, ← discreteSignedMeasure_add] at h1
  have hmass : gridMeasure (μ + ε_μ - ν - ε_ν) Set.univ =
      gridMeasure (ν + ε_ν - μ - ε_μ) Set.univ := by
    have h0 : discreteSignedMeasure (μ + ε_μ - ν - ε_ν) Set.univ = 0 := by
      rw [discreteSignedMeasure_univ]
      calc ∑ x : TorusGrid n, (μ + ε_μ - ν - ε_ν) x
          = (∑ x, μ x - ∑ x, ν x) + (∑ x, ε_μ x - ∑ x, ε_ν x) := by
            simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
        _ = 0 := by rw [hsum, hεμ, hεν, sub_self, sub_self, add_zero]
    have hm1 := (discreteSignedMeasure (μ + ε_μ - ν - ε_ν)).apply_eq_posPart_real_sub_negPart_real
      MeasurableSet.univ
    rw [h0, eq_comm, sub_eq_zero, measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hm1
    rwa [← gridMeasure_eq_posPart, ← gridMeasure_neg_eq_negPart, hneg_eq] at hm1
  have h2 := MeasureTheory.wassersteinDist_le_diam_rpow_mul_wassersteinDist_one
    (X := TorusGrid n) measurable_edist hp hmass
  have h3 := prop_decomposition_via_kr_duality hμ hν hsum hεμ hεν
  have hdiam_pow : Metric.diam (Set.univ : Set (TorusGrid n)) ^ (1 - p⁻¹) ≤
      (√2 / 2) ^ (1 - p⁻¹) :=
    Real.rpow_le_rpow Metric.diam_nonneg (torusGrid_diam_le n)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hp))
  have hrhs_pow :
      (TauCeti.wassersteinEDist 1 (gridMeasure (μ + ε_μ - ν - ε_ν))
          (gridMeasure (ν + ε_ν - μ - ε_μ))).toReal ^ p⁻¹ ≤
        ((TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal +
          (TauCeti.wassersteinEDist 1 (gridMeasure (ε_μ - ε_ν))
            (gridMeasure (ε_ν - ε_μ))).toReal) ^ p⁻¹ :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg h3 (inv_nonneg.2 hp_pos.le)
  exact h1.trans (h2.trans (mul_le_mul hdiam_pow hrhs_pow
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (by positivity) _)))

end AppendixPropositions

/-! ### 4. Rescaling duality and deterministic Kantorovich–Rubinstein identity -/

section RescalingDuality

/-- Kantorovich dual decomposition of `W_p^p(\bar{S}_{\mu_\varepsilon,\nu_\varepsilon},
\bar{T}_{\mu_\varepsilon,\nu_\varepsilon})` separating the normalized transport dual value from
the mass-imbalance penalty term. -/
theorem rescaled_wp_duality_decomposition {n : ℕ} {p : ℝ} (hp : 0 < p)
    {μ_ε ν_ε : TorusGrid n → ℝ}
    (hS : 0 < splitPosMass μ_ε ν_ε) (hT : 0 < splitNegMass μ_ε ν_ε) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (rescaledSplitPosMeasure μ_ε ν_ε)
        (rescaledSplitNegMeasure μ_ε ν_ε)).toReal ^ p =
      sSup {r : ℝ | ∃ φ ψ : TorusGrid n → ℝ, Continuous φ ∧ Continuous ψ ∧
        (∀ x y, φ x + ψ y ≤ dist x y ^ p) ∧
        (∫ x, φ x ∂splitPosPartMeasure μ_ε ν_ε +
            ∫ y, ψ y ∂splitNegPartMeasure μ_ε ν_ε) / splitPosMass μ_ε ν_ε +
          ((splitNegMass μ_ε ν_ε)⁻¹ - (splitPosMass μ_ε ν_ε)⁻¹) *
            ∫ y, ψ y ∂splitNegPartMeasure μ_ε ν_ε = r} := by
  have _ : IsProbabilityMeasure (rescaledSplitPosMeasure μ_ε ν_ε) :=
    isProbabilityMeasure_rescaledSplitPosMeasure hS
  have _ : IsProbabilityMeasure (rescaledSplitNegMeasure μ_ε ν_ε) :=
    isProbabilityMeasure_rescaledSplitNegMeasure hT
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hp_eq : p = (ENNReal.ofReal p).toReal := (ENNReal.toReal_ofReal hp.le).symm
  conv_lhs => rhs; rw [hp_eq]
  rw [ENNReal.toReal_rpow,
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 ENNReal.ofReal_ne_top,
    ← hp_eq]
  have hcost :
      (fun z : TorusGrid n × TorusGrid n ↦ edist z.1 z.2 ^ p) =
        fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ p) := by
    funext z; rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  have hc : Continuous fun z : TorusGrid n × TorusGrid n ↦ dist z.1 z.2 ^ p :=
    continuous_dist.rpow_const fun _ ↦ Or.inr hp.le
  rw [hcost, TauCeti.toReal_transportCost_eq_sSup hc fun _ ↦ Real.rpow_nonneg dist_nonneg p]
  congr 1; ext r
  constructor <;> rintro ⟨φ, ψ, hφ, hψ, hfeas, hr⟩ <;> refine ⟨φ, ψ, hφ, hψ, hfeas, ?_⟩
  · rw [TauCeti.kantorovichDualValue_def, integral_rescaledSplitPosMeasure,
      integral_rescaledSplitNegMeasure] at hr
    rw [← hr]; ring
  · rw [TauCeti.kantorovichDualValue_def, integral_rescaledSplitPosMeasure,
      integral_rescaledSplitNegMeasure]
    rw [← hr]; ring

private lemma wassersteinEDist_one_ne_top_torusGrid {n : ℕ}
    (μ ν : Measure (TorusGrid n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  have hcost : (fun z : TorusGrid n × TorusGrid n ↦ edist z.1 z.2) =
      fun z ↦ ENNReal.ofReal (dist z.1 z.2) := by funext z; rw [edist_dist]
  rw [hcost]
  exact TauCeti.transportCost_ne_top_of_continuous ⟨_, TauCeti.isCoupling_prod μ ν⟩
    continuous_dist

private lemma bddAbove_lipschitz_dual_diff {n : ℕ}
    (μ ν : Measure (TorusGrid n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun f : {f : TorusGrid n → ℝ // LipschitzWith 1 f} ↦
      ∫ x, f.1 x ∂μ - ∫ x, f.1 x ∂ν) := by
  refine ⟨(TauCeti.wassersteinEDist 1 μ ν).toReal, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hf_int (ρ : Measure (TorusGrid n)) [IsFiniteMeasure ρ] : Integrable f.1 ρ :=
    f.2.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (ENNReal.ofReal_le_iff_le_toReal (wassersteinEDist_one_ne_top_torusGrid μ ν)).1
    (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one f.2 (hf_int μ) (hf_int ν))

/-- Deterministic `W_1` Kantorovich–Rubinstein rescaling identity on
`Papers.arxiv_2510_01015.TorusGrid n`: when `0 < splitPosMass μ_ε ν_ε` and
`0 < splitNegMass μ_ε ν_ε`, `W_1(\bar{S}, \bar{T})` equals `C_S⁻¹` times the `1`-Lipschitz
supremum against `S - (1 + (∑ (μ_ε - ν_ε)) / C_T) T`. -/
theorem thm_noiseImpact_deterministic {n : ℕ} {μ_ε ν_ε : TorusGrid n → ℝ}
    (hS : 0 < splitPosMass μ_ε ν_ε) (hT : 0 < splitNegMass μ_ε ν_ε) :
    (TauCeti.wassersteinEDist 1 (rescaledSplitPosMeasure μ_ε ν_ε)
        (rescaledSplitNegMeasure μ_ε ν_ε)).toReal =
      (splitPosMass μ_ε ν_ε)⁻¹ *
        ⨆ f : {f : TorusGrid n → ℝ // LipschitzWith 1 f},
          (∫ x, f.1 x ∂splitPosPartMeasure μ_ε ν_ε -
            (1 + (∑ x : TorusGrid n, (μ_ε x - ν_ε x)) / splitNegMass μ_ε ν_ε) *
              ∫ x, f.1 x ∂splitNegPartMeasure μ_ε ν_ε) := by
  have _ : IsProbabilityMeasure (rescaledSplitPosMeasure μ_ε ν_ε) :=
    isProbabilityMeasure_rescaledSplitPosMeasure hS
  have _ : IsProbabilityMeasure (rescaledSplitNegMeasure μ_ε ν_ε) :=
    isProbabilityMeasure_rescaledSplitNegMeasure hT
  let f0 : {f : TorusGrid n → ℝ // LipschitzWith 1 f} :=
    ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one⟩
  have _ : Nonempty {f : TorusGrid n → ℝ // LipschitzWith 1 f} := ⟨f0⟩
  let g : {f : TorusGrid n → ℝ // LipschitzWith 1 f} → ℝ := fun f ↦
    ∫ x, f.1 x ∂rescaledSplitPosMeasure μ_ε ν_ε - ∫ x, f.1 x ∂rescaledSplitNegMeasure μ_ε ν_ε
  have hbdd : BddAbove (Set.range g) :=
    bddAbove_lipschitz_dual_diff (rescaledSplitPosMeasure μ_ε ν_ε)
      (rescaledSplitNegMeasure μ_ε ν_ε)
  have hnonneg : 0 ≤ ⨆ f, g f := (by simp [g, f0] : g f0 = 0) ▸ le_ciSup hbdd f0
  have hfin := wassersteinEDist_one_ne_top_torusGrid
    (rescaledSplitPosMeasure μ_ε ν_ε) (rescaledSplitNegMeasure μ_ε ν_ε)
  have hW1_eq : (TauCeti.wassersteinEDist 1 (rescaledSplitPosMeasure μ_ε ν_ε)
      (rescaledSplitNegMeasure μ_ε ν_ε)).toReal = ⨆ f, g f := by
    refine le_antisymm ?_ (ciSup_le fun f ↦ ?_)
    · have hle_ed : TauCeti.wassersteinEDist 1 (rescaledSplitPosMeasure μ_ε ν_ε)
          (rescaledSplitNegMeasure μ_ε ν_ε) ≤ ENNReal.ofReal (⨆ f, g f) := by
        rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
        exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨f, hf⟩)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ed).trans_eq
        (ENNReal.toReal_ofReal hnonneg)
    · have hf_int (ρ : Measure (TorusGrid n)) [IsFiniteMeasure ρ] : Integrable f.1 ρ :=
        f.2.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one f.2 (hf_int _) (hf_int _))
  have hratio : (splitNegMass μ_ε ν_ε)⁻¹ =
      (splitPosMass μ_ε ν_ε)⁻¹ *
        (1 + (∑ x : TorusGrid n, (μ_ε x - ν_ε x)) / splitNegMass μ_ε ν_ε) := by
    have hdiff := splitPosMass_sub_splitNegMass μ_ε ν_ε
    field_simp [hS.ne', hT.ne']
    linarith
  have hg_rewrite (f : {f : TorusGrid n → ℝ // LipschitzWith 1 f}) :
      g f = (splitPosMass μ_ε ν_ε)⁻¹ *
        (∫ x, f.1 x ∂splitPosPartMeasure μ_ε ν_ε -
          (1 + (∑ x : TorusGrid n, (μ_ε x - ν_ε x)) / splitNegMass μ_ε ν_ε) *
            ∫ x, f.1 x ∂splitNegPartMeasure μ_ε ν_ε) := by
    dsimp only [g]
    rw [integral_rescaledSplitPosMeasure, integral_rescaledSplitNegMeasure, hratio]
    ring
  rw [hW1_eq, Real.mul_iSup_of_nonneg (inv_nonneg.2 hS.le)]
  exact iSup_congr hg_rewrite

end RescalingDuality

end Papers.arxiv_2510_01015
