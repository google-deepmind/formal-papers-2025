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

public import Papers.arxiv_2510_09904.EmpiricalWassersteinDRO
public import Papers.arxiv_2510_09904.ForwardGrowth
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.McDiarmid.Basic

/-!
# Stability of Transformers under Layer Normalization: Statistical Wasserstein DRO Generalization

This module formalizes the high-probability empirical `1`-Wasserstein concentration inequalities,
non-asymptotic distributionally robust optimization (DRO) generalization guarantees for Peri-LN
Transformers, and the compact-domain sample-complexity counterexample from Appendix I and Section 5
of Kelvin Kan et al., *Stability of Transformers under Layer Normalization* (`arXiv:2510.09904v2`):

1. **Bounded-differences McDiarmid concentration of `W_1(μ, μ̂_N)`
   (`wassersteinEDist_one_empiricalMeasure_update_le`,
   `abs_wassersteinEDist_toReal_empiricalMeasure_update_sub_le`,
   `measureReal_wassersteinEDist_empirical_le_expectation_add`)**: single-sample replacement shifts
   the empirical measure by at most `dist (x i) b / N` in `1`-Wasserstein distance, yielding a
   `1 - δ` sub-Gaussian concentration bound around `E[W_1(μ, μ̂_N)]` with diameter-scaled deviation
   `(Metric.diam Ω / √2) * √(log(1/δ) / N)` on any compact support `Ω`.
2. **Repaired high-probability sample complexity
   (`exists_sample_complexity_wassersteinEDist_one`,
   `exists_sample_complexity_wassersteinEDist_one_of_diam_le`,
   `exists_sample_complexity_wassersteinEDist_one_of_mul_eq_one`,
   `exists_sample_complexity_wassersteinEDist_one_of_mul_eq_two`)**: combining the Fournier-Guillin
   compact-domain expectation rates with McDiarmid concentration yields the repaired `1 - δ`
   high-probability `W_1` radius for `3 ≤ n * d` (recovering the exact paper expression when
   `Metric.diam Ω ≤ √2`) together with low-dimensional companions for `n * d = 1` and `n * d = 2`.
3. **Statistical DRO generalization bounds for Peri-LN Transformers
   (`exists_high_prob_dro_generalization_periLNRolloutScaled`,
   `exists_high_prob_dro_generalization_periLNRolloutScaled_of_diam_le`,
   `exists_high_prob_dro_generalization_periLNRollout`,
   `exists_nondegenerate_statistical_dro_periLN`)**: non-asymptotic `1 - δ` generalization bounds
   both in-distribution (`μ`) and uniformly over all probability distributions `ν` in the empirical
   `1`-Wasserstein ball of radius `r(N, δ)` for `Δt`-scaled and standard (`Δt = 1`) Peri-LN
   Transformers, instantiated on a concrete non-degenerate 2-layer Peri-LN Transformer.
4. **Compact-domain sample-complexity counterexample
   (`exists_counterexample_sample_complexity_unscaled_tail`)**: on `d = 2, n = 2` (`3 ≤ n * d`), a
   2-point compactly supported probability distribution refutes the unscaled deviation term
   `√(log(1/δ) / N)` in `(eq:sample_complexity)` for every candidate constant `C̄`.

## Main declarations

- `Papers.«arxiv-2510.09904».wassersteinEDist_one_empiricalMeasure_update_le`,
  `Papers.«arxiv-2510.09904».abs_wassersteinEDist_toReal_empiricalMeasure_update_sub_le`,
  `Papers.«arxiv-2510.09904».measureReal_wassersteinEDist_empirical_le_expectation_add`.
- `Papers.«arxiv-2510.09904».exists_sample_complexity_wassersteinEDist_one`,
  `Papers.«arxiv-2510.09904».exists_sample_complexity_wassersteinEDist_one_of_diam_le`,
  `Papers.«arxiv-2510.09904».exists_sample_complexity_wassersteinEDist_one_of_mul_eq_one`,
  `Papers.«arxiv-2510.09904».exists_sample_complexity_wassersteinEDist_one_of_mul_eq_two`.
- `Papers.«arxiv-2510.09904».exists_high_prob_dro_generalization_periLNRolloutScaled`,
  `Papers.«arxiv-2510.09904».exists_high_prob_dro_generalization_periLNRolloutScaled_of_diam_le`,
  `Papers.«arxiv-2510.09904».exists_high_prob_dro_generalization_periLNRollout`,
  `Papers.«arxiv-2510.09904».exists_nondegenerate_statistical_dro_periLN`.
- `Papers.«arxiv-2510.09904».exists_counterexample_sample_complexity_unscaled_tail`.

## Source correspondence

- Appendix I (`\label{eq:DRO_deter_bound}`, `\label{eq:sample_complexity}`, `main.tex:1315-1344`)
  and Section 5 (`\label{eq:forward_stable_improved}`, `main.tex:359-369`).

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

local instance instBorelSpaceMatrixFrobeniusStat (d n : ℕ) :
    @BorelSpace (Matrix (Fin d) (Fin n) ℝ)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  Matrix.instBorelSpaceOfCountableOfSecondCountableTopology (Fin d) (Fin n) ℝ

local instance instPolishSpaceMatrixFrobeniusStat (d n : ℕ) :
    @PolishSpace (Matrix (Fin d) (Fin n) ℝ)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace :=
  inferInstanceAs (PolishSpace (Fin d → Fin n → ℝ))

local instance instSecondCountableMatrixFrobeniusStat (d n : ℕ) :
    @SecondCountableTopology (Matrix (Fin d) (Fin n) ℝ)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin n → ℝ))

local instance instStandardBorelMatrixFrobeniusStat (d n : ℕ) :
    StandardBorelSpace (Matrix (Fin d) (Fin n) ℝ) :=
  inferInstanceAs (StandardBorelSpace (Fin d → Fin n → ℝ))

/-! ### 1. Bounded-Differences McDiarmid Concentration of Empirical `1`-Wasserstein Distance -/

section McDiarmidWasserstein

/-- Replacing the `i`-th sample of `x : Fin N → X` by `b : X` shifts the empirical probability
measure by at most `dist (x i) b / N` in `1`-Wasserstein distance. -/
theorem wassersteinEDist_one_empiricalMeasure_update_le {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {N : ℕ} [NeZero N]
    (x : Fin N → X) (i : Fin N) (b : X) :
    TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype (Function.update x i b) : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) ≤
      ENNReal.ofReal (dist (x i) b / N) := by
  let u : Measure (Fin N) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin N → Fin N) : Measure (Fin N))
  have hmap_eq : ∀ y : Fin N → X,
      u.map y = (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) := fun y ↦ by
    dsimp only [u]
    rw [← ProbabilityMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_of_finite y) id,
      Function.comp_id]
  let upd : Fin N → X := Function.update x i b
  have hpair_meas : Measurable (fun j : Fin N ↦ (upd j, x j)) := measurable_of_finite _
  have hπ : TauCeti.IsCoupling (u.map fun j : Fin N ↦ (upd j, x j))
      (TauCeti.Probability.empiricalMeasureOfFintype upd : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable (measurable_of_finite upd).aemeasurable
      (measurable_of_finite x).aemeasurable (hmap_eq upd) (hmap_eq x)
  have hle := TauCeti.wassersteinEDist_le hπ 1
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hle
  simp only [eNorm_eq_self] at hle
  rw [lintegral_map measurable_edist hpair_meas] at hle
  have hint : ∫⁻ j : Fin N, edist (upd j) (x j) ∂u = ((N : ℕ) : ℝ≥0∞)⁻¹ * edist b (x i) := by
    dsimp only [u]
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype (measurable_of_finite _),
      Fintype.card_fin]
    simp only [id_eq]
    rw [Finset.sum_eq_single i]
    · simp [upd]
    · intro j _ hji
      simp [upd, Function.update_of_ne hji]
    · simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hrhs : ((N : ℕ) : ℝ≥0∞)⁻¹ * edist b (x i) = ENNReal.ofReal (dist (x i) b / N) := by
    rw [edist_comm, edist_dist, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le), ENNReal.ofReal_inv_of_pos hN_pos,
      ENNReal.ofReal_natCast]
  exact hle.trans_eq (hint.trans hrhs)

/-- Single-coordinate oscillation bound on `(wassersteinEDist 1 μ μ̂_N).toReal` whenever both
empirical `1`-Wasserstein distances to `μ` are finite. -/
theorem abs_wassersteinEDist_toReal_empiricalMeasure_update_sub_le {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [StandardBorelSpace X] {N : ℕ} [NeZero N]
    (μ : Measure X) (x : Fin N → X) (i : Fin N) (b : X)
    (hfin_x : TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) ≠ ⊤)
    (hfin_upd : TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (Function.update x i b) : Measure X) ≠ ⊤) :
    |(TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (Function.update x i b) :
          Measure X)).toReal -
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal| ≤
      dist (x i) b / N := by
  let νx : Measure X := TauCeti.Probability.empiricalMeasureOfFintype x
  let νu : Measure X := TauCeti.Probability.empiricalMeasureOfFintype (Function.update x i b)
  let c : ℝ := dist (x i) b / N
  have hc_nn : 0 ≤ c := div_nonneg dist_nonneg (Nat.cast_nonneg N)
  have hux : TauCeti.wassersteinEDist 1 νu νx ≤ ENNReal.ofReal c :=
    wassersteinEDist_one_empiricalMeasure_update_le x i b
  have hxu : TauCeti.wassersteinEDist 1 νx νu ≤ ENNReal.ofReal c := by
    rwa [TauCeti.wassersteinEDist_comm measurable_edist]
  have htri1 : TauCeti.wassersteinEDist 1 μ νu ≤
      TauCeti.wassersteinEDist 1 μ νx + ENNReal.ofReal c :=
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ νx νu).trans
      (add_le_add le_rfl hxu)
  have htri2 : TauCeti.wassersteinEDist 1 μ νx ≤
      TauCeti.wassersteinEDist 1 μ νu + ENNReal.ofReal c :=
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ νu νx).trans
      (add_le_add le_rfl hux)
  have hr1 : (TauCeti.wassersteinEDist 1 μ νu).toReal ≤
      (TauCeti.wassersteinEDist 1 μ νx).toReal + c := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_x, ENNReal.ofReal_ne_top⟩) htri1
    rwa [ENNReal.toReal_add hfin_x ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_nn] at h
  have hr2 : (TauCeti.wassersteinEDist 1 μ νx).toReal ≤
      (TauCeti.wassersteinEDist 1 μ νu).toReal + c := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_upd, ENNReal.ofReal_ne_top⟩) htri2
    rwa [ENNReal.toReal_add hfin_upd ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_nn] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma wassersteinEDist_one_le_of_dist_le {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (α β : Measure Y)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {D : ℝ} (hD : ∀ a b : Y, dist a b ≤ D) :
    TauCeti.wassersteinEDist 1 α β ≤ ENNReal.ofReal D := by
  have hπ := TauCeti.isCoupling_prod α β
  have hle := TauCeti.wassersteinEDist_le hπ 1
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hle
  simp only [eNorm_eq_self] at hle
  refine hle.trans ?_
  calc
    ∫⁻ z : Y × Y, edist z.1 z.2 ∂(α.prod β)
      ≤ ∫⁻ _z : Y × Y, ENNReal.ofReal D ∂(α.prod β) :=
        lintegral_mono fun z ↦ by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hD z.1 z.2)
    _ = ENNReal.ofReal D := by simp

/-- **McDiarmid concentration of empirical `1`-Wasserstein distance on compact support**: for any
probability measure `μ` on `Matrix (Fin d) (Fin n) ℝ` supported on a compact set `Ω` (`μ Ωᶜ = 0`),
any `N ≥ 1`, and any `0 < δ ≤ 1`, with probability at least `1 - δ` over `x ~ μ^⊗N`,
`W_1(μ, μ̂_N)` exceeds `E[W_1(μ, μ̂_N)]` by at most `(diam(Ω) / √2) * √(log(1/δ) / N)` both in
`.toReal` and in `ℝ≥0∞`. -/
theorem measureReal_wassersteinEDist_empirical_le_expectation_add {d n : ℕ}
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0)
    (N : ℕ) [NeZero N] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m : ℝ := ∫ y : Fin N → Matrix (Fin d) (Fin n) ℝ,
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal
      ∂Measure.pi (fun _ : Fin N ↦ μ)
    let t : ℝ := (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N)
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)).toReal ≤ m + t} ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤
            ENNReal.ofReal (m + t)} := by
  intro m t
  have hΩ_meas : MeasurableSet Ω := hΩ.isClosed.measurableSet
  obtain ⟨hμΩ_prob, hμΩ_map⟩ := subtype_comap_prob_and_map hΩ_meas μ hμ
  let μΩ : Measure ↥Ω := Measure.comap Subtype.val μ
  let PΩ : Measure (Fin N → ↥Ω) := Measure.pi fun _ : Fin N ↦ μΩ
  let P : Measure (Fin N → Matrix (Fin d) (Fin n) ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let emb : (Fin N → ↥Ω) → (Fin N → Matrix (Fin d) (Fin n) ℝ) := fun x j ↦ (x j : _)
  have hemb_meas : Measurable emb :=
    measurable_pi_iff.mpr fun j ↦ measurable_subtype_coe.comp (measurable_pi_apply j)
  have hP_map : PΩ.map emb = P := by
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin N ↦ μΩ)
      (f := fun _ : Fin N ↦ (Subtype.val : ↥Ω → Matrix (Fin d) (Fin n) ℝ))
      (fun _ ↦ measurable_subtype_coe.aemeasurable)
    dsimp only [μΩ] at hpi
    simp_rw [hμΩ_map] at hpi
    exact hpi
  have hW_eq_enn : ∀ x : Fin N → ↥Ω,
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _) =
        TauCeti.wassersteinEDist 1 μΩ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω) := fun x ↦ by
    have hemp_map :
        ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω).map Subtype.val) =
          (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _) := by
      rw [← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype measurable_subtype_coe x]; rfl
    rw [← hμΩ_map, ← hemp_map,
      TauCeti.wassersteinEDist_map_eq (MeasurableEmbedding.subtype_coe hΩ_meas)
        (Isometry.of_dist_eq fun _ _ ↦ rfl)]
  let D : ℝ := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hdist_le : ∀ a b : ↥Ω, dist a b ≤ D :=
    fun a b ↦ Metric.dist_le_diam_of_mem hΩ.isBounded a.2 b.2
  have hW_le_D : ∀ x : Fin N → ↥Ω,
      TauCeti.wassersteinEDist 1 μΩ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω) ≤ ENNReal.ofReal D :=
    fun x ↦ wassersteinEDist_one_le_of_dist_le μΩ _ hdist_le
  let f : (Fin N → ↥Ω) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist 1 μΩ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω)).toReal
  have hf_eq : ∀ x : Fin N → ↥Ω,
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _)).toReal = f x :=
    fun x ↦ congrArg ENNReal.toReal (hW_eq_enn x)
  have hg_meas : Measurable fun y : Fin N → Matrix (Fin d) (Fin n) ℝ ↦
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal :=
    MeasureTheory.measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ
  have hg_enn_meas : Measurable fun y : Fin N → Matrix (Fin d) (Fin n) ℝ ↦
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _) :=
    MeasureTheory.measurable_wassersteinEDist_empiricalMeasureOfFintype 1 μ
  have hf_meas : Measurable f := by
    have hcomp : f = (fun y ↦ (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal) ∘ emb :=
      funext fun x ↦ (hf_eq x).symm
    rw [hcomp]; exact hg_meas.comp hemb_meas
  have hm_eq : m = ∫ x : Fin N → ↥Ω, f x ∂PΩ := by
    change ∫ y : Fin N → Matrix (Fin d) (Fin n) ℝ,
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal ∂P = _
    rw [← hP_map, integral_map hemb_meas.aemeasurable hg_meas.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hf_eq)
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (one_le_one_div hδ0 hδ1)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have hmt_nn : 0 ≤ m + t := add_nonneg hm_nn ht_nn
  let E₁ : Set (Fin N → Matrix (Fin d) (Fin n) ℝ) :=
    {y | (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _)).toReal ≤ m + t}
  let E₂ : Set (Fin N → Matrix (Fin d) (Fin n) ℝ) :=
    {y | TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure _) ≤ ENNReal.ofReal (m + t)}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_Iic.preimage hg_meas
  have hE₂_meas : MeasurableSet E₂ := measurableSet_Iic.preimage hg_enn_meas
  have hpre_E₁ : emb ⁻¹' E₁ = {x : Fin N → ↥Ω | f x ≤ m + t} := by
    ext x
    change (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _)).toReal ≤ m + t ↔
      f x ≤ m + t
    rw [hf_eq]
  have hpre_E₂ : emb ⁻¹' E₂ = {x : Fin N → ↥Ω | f x ≤ m + t} := by
    ext x
    change TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _) ≤
      ENNReal.ofReal (m + t) ↔ f x ≤ m + t
    rw [hW_eq_enn]
    have hne_top : TauCeti.wassersteinEDist 1 μΩ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω) ≠ ⊤ :=
      ((hW_le_D x).trans_lt ENNReal.ofReal_lt_top).ne
    exact ⟨fun h ↦ ENNReal.toReal_le_of_le_ofReal hmt_nn h,
      fun h ↦ (ENNReal.le_ofReal_iff_toReal_le hne_top hmt_nn).mpr h⟩
  have hP_E₁ : P.real E₁ = PΩ.real {x : Fin N → ↥Ω | f x ≤ m + t} := by
    rw [Measure.real_def, Measure.real_def, ← hP_map, Measure.map_apply hemb_meas hE₁_meas, hpre_E₁]
  have hP_E₂ : P.real E₂ = PΩ.real {x : Fin N → ↥Ω | f x ≤ m + t} := by
    rw [Measure.real_def, Measure.real_def, ← hP_map, Measure.map_apply hemb_meas hE₂_meas, hpre_E₂]
  have hmain : 1 - δ ≤ PΩ.real {x : Fin N → ↥Ω | f x ≤ m + t} := by
    rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt1
    · simp [measureReal_nonneg]
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · have hf0 : ∀ x : Fin N → ↥Ω, f x = 0 := fun x ↦ by
        have hle0 : TauCeti.wassersteinEDist 1 μΩ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω) ≤ 0 := by
          simpa [← hD0] using hW_le_D x
        have h0 : TauCeti.wassersteinEDist 1 μΩ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ↥Ω) = 0 :=
          nonpos_iff_eq_zero.mp hle0
        dsimp only [f]; rw [h0, ENNReal.toReal_zero]
      have huniv : {x : Fin N → ↥Ω | f x ≤ m + t} = Set.univ := by
        ext x; simp [hf0 x, hmt_nn]
      rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
      linarith
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
      have hosc : ∀ (x : Fin N → ↥Ω) (i : Fin N) (b : ↥Ω),
          |f (Function.update x i b) - f x| ≤ D / N := fun x i b ↦ by
        have hemb_upd : emb (Function.update x i b) =
            Function.update (emb x) i (b : Matrix (Fin d) (Fin n) ℝ) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [emb]
          · simp [emb, Function.update_of_ne hj]
        have hne1 : TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype (emb x) : Measure _) ≠ ⊤ := by
          rw [hW_eq_enn]; exact ((hW_le_D x).trans_lt ENNReal.ofReal_lt_top).ne
        have hne2 : TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype
              (Function.update (emb x) i (b : Matrix (Fin d) (Fin n) ℝ)) : Measure _) ≠ ⊤ := by
          rw [← hemb_upd, hW_eq_enn]; exact ((hW_le_D _).trans_lt ENNReal.ofReal_lt_top).ne
        rw [← hf_eq (Function.update x i b), ← hf_eq x, hemb_upd]
        exact (abs_wassersteinEDist_toReal_empiricalMeasure_update_sub_le μ (emb x) i
          (b : Matrix (Fin d) (Fin n) ℝ) hne1 hne2).trans
          (div_le_div_of_nonneg_right (hdist_le (x i) b) hN_pos.le)
      have hsubG := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
        (fun _ : Fin N ↦ μΩ) f hf_meas (D / N) hosc
      have htail := hsubG.measure_ge_le ht_nn
      let v : ℝ≥0 := (N : ℝ≥0) * ((D / N).toNNReal / 2) ^ 2
      have hv_eq : 2 * (v : ℝ) = D ^ 2 / (2 * (N : ℝ)) := by
        dsimp only [v]
        rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
          Real.coe_toNNReal _ (by positivity)]
        field_simp
      have ht_sq : t ^ 2 = (D ^ 2 / (2 * (N : ℝ))) * Real.log (1 / δ) := by
        dsimp only [t]
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (div_nonneg hlog_nn hN_pos.le)]
        ring
      have hexp_eq : Real.exp (-t ^ 2 / (2 * (v : ℝ))) = δ := by
        have hden_ne : D ^ 2 / (2 * (N : ℝ)) ≠ 0 := by positivity
        rw [hv_eq, ht_sq, neg_mul_eq_mul_neg, mul_div_cancel_left₀ _ hden_ne,
          one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
      change PΩ.real {x : Fin N → ↥Ω | t ≤ f x - ∫ y, f y ∂PΩ} ≤
        Real.exp (-t ^ 2 / (2 * (v : ℝ))) at htail
      rw [← hm_eq, hexp_eq] at htail
      have hgood_meas : MeasurableSet {x : Fin N → ↥Ω | f x ≤ m + t} :=
        measurableSet_Iic.preimage hf_meas
      have hcompl_sub : {x : Fin N → ↥Ω | f x ≤ m + t}ᶜ ⊆ {x : Fin N → ↥Ω | t ≤ f x - m} := by
        intro x hx
        change ¬ (f x ≤ m + t) at hx
        change t ≤ f x - m
        linarith
      have hcompl_le : PΩ.real ({x : Fin N → ↥Ω | f x ≤ m + t}ᶜ) ≤ δ :=
        (measureReal_mono hcompl_sub).trans htail
      have hprob_compl :
          PΩ.real ({x : Fin N → ↥Ω | f x ≤ m + t}ᶜ) =
            1 - PΩ.real {x : Fin N → ↥Ω | f x ≤ m + t} := by
        rw [measureReal_compl hgood_meas, Measure.real_def, measure_univ, ENNReal.toReal_one]
      linarith
  exact ⟨hP_E₁ ▸ hmain, hP_E₂ ▸ hmain⟩

end McDiarmidWasserstein

/-! ### 2. Repaired High-Probability Sample Complexity -/

section SampleComplexity

/-- **Repaired compact-domain sample-complexity bound (`3 ≤ n * d`)**: for any probability measure
`μ` on `Matrix (Fin d) (Fin n) ℝ` supported on a compact set `Ω` (`μ Ωᶜ = 0`) in dimension
`3 ≤ n * d`, there exists `C_bar > 0` such that for every `N ≥ 1` and `0 < δ ≤ 1`, with probability
at least `1 - δ` under `μ^⊗N`,
`W_1(μ, μ̂_N) ≤ C_bar * N ^ (-1 / (n * d)) + (diam(Ω) / √2) * √(log(1/δ) / N)`. -/
theorem exists_sample_complexity_wassersteinEDist_one {d n : ℕ} (hnd : 3 ≤ n * d)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤
            ENNReal.ofReal (C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) +
              (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N))} := by
  obtain ⟨C_bar, hC_pos, hExp⟩ :=
    exists_integral_wassersteinEDist_empirical_le_of_three_le hnd μ hΩ hμ
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  have hconc := (measureReal_wassersteinEDist_empirical_le_expectation_add μ hΩ hμ N hδ0 hδ1).2
  have hexp_N := hExp N
  refine hconc.trans (measureReal_mono fun x hx ↦ hx.trans (ENNReal.ofReal_le_ofReal ?_))
  linarith

/-- **Compact-domain sample-complexity bound under `diam(Ω) ≤ √2` (`3 ≤ n * d`)**: when
`Metric.diam Ω ≤ √2`, the deviation factor `diam(Ω) / √2` is at most `1`, recovering the exact
unscaled radius `C_bar * N ^ (-1 / (n * d)) + √(log(1/δ) / N)`. -/
theorem exists_sample_complexity_wassersteinEDist_one_of_diam_le {d n : ℕ} (hnd : 3 ≤ n * d)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0)
    (hdiam : Metric.diam Ω ≤ Real.sqrt 2) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤
            ENNReal.ofReal (C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) +
              Real.sqrt (Real.log (1 / δ) / N))} := by
  obtain ⟨C_bar, hC_pos, hBound⟩ := exists_sample_complexity_wassersteinEDist_one hnd μ hΩ hμ
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  have hdiv_le : Metric.diam Ω / Real.sqrt 2 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr hdiam
  have hrad_le : (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N) ≤
      1 * Real.sqrt (Real.log (1 / δ) / N) :=
    mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg _)
  refine (hBound N hδ0 hδ1).trans (measureReal_mono fun x hx ↦ ?_)
  exact le_trans hx (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Companion high-probability sample-complexity bound (`n * d = 1`)**: when `n * d = 1`, with
probability at least `1 - δ` under `μ^⊗N`,
`W_1(μ, μ̂_N) ≤ C_bar * N ^ (-1 / 2) + (diam(Ω) / √2) * √(log(1/δ) / N)`. -/
theorem exists_sample_complexity_wassersteinEDist_one_of_mul_eq_one {d n : ℕ} (hnd : n * d = 1)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤
            ENNReal.ofReal (C_bar * (N : ℝ) ^ (-(1 : ℝ) / 2) +
              (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N))} := by
  obtain ⟨C_bar, hC_pos, hExp⟩ :=
    exists_integral_wassersteinEDist_empirical_le_of_mul_eq_one hnd μ hΩ hμ
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  have hconc := (measureReal_wassersteinEDist_empirical_le_expectation_add μ hΩ hμ N hδ0 hδ1).2
  have hexp_N := hExp N
  refine hconc.trans (measureReal_mono fun x hx ↦ hx.trans (ENNReal.ofReal_le_ofReal ?_))
  linarith

/-- **Companion high-probability sample-complexity bound (`n * d = 2`)**: when `n * d = 2`, with
probability at least `1 - δ` under `μ^⊗N`,
`W_1(μ, μ̂_N) ≤ C_bar * (1 + log N) * N ^ (-1 / 2) + (diam(Ω) / √2) * √(log(1/δ) / N)`. -/
theorem exists_sample_complexity_wassersteinEDist_one_of_mul_eq_two {d n : ℕ} (hnd : n * d = 2)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤
            ENNReal.ofReal (C_bar * (1 + Real.log N) * (N : ℝ) ^ (-(1 : ℝ) / 2) +
              (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N))} := by
  obtain ⟨C_bar, hC_pos, hExp⟩ :=
    exists_integral_wassersteinEDist_empirical_le_of_mul_eq_two hnd μ hΩ hμ
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  have hconc := (measureReal_wassersteinEDist_empirical_le_expectation_add μ hΩ hμ N hδ0 hδ1).2
  have hexp_N := hExp N
  refine hconc.trans (measureReal_mono fun x hx ↦ hx.trans (ENNReal.ofReal_le_ofReal ?_))
  linarith

end SampleComplexity

/-! ### 3. Statistical DRO Generalization Bounds for Peri-LN Transformers -/

section StatisticalDROGeneralization

private lemma layerNormMat_sub_frobenius_le_local {d n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β : Fin d → ℝ) {γ_max : ℝ} (hγ : ∀ l : Fin d, |γ l| ≤ γ_max)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂‖ ≤ 2 * Real.sqrt (n * d) * γ_max := by
  have hcancel : layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂ =
      layerNormMat eps γ 0 X₁ - layerNormMat eps γ 0 X₂ := by
    ext r j
    simp only [Matrix.sub_apply, layerNormMat_apply, NeuralNetwork.layerNorm_apply, Pi.zero_apply,
      add_zero]
    ring
  have h₁ : ‖layerNormMat eps γ 0 X₁‖ ≤ Real.sqrt (n * d) * γ_max := by
    simpa only [add_zero] using
      layerNormMat_frobenius_le (β_max := 0) heps γ 0 hγ (fun _ ↦ by simp) X₁
  have h₂ : ‖layerNormMat eps γ 0 X₂‖ ≤ Real.sqrt (n * d) * γ_max := by
    simpa only [add_zero] using
      layerNormMat_frobenius_le (β_max := 0) heps γ 0 hγ (fun _ ↦ by simp) X₂
  rw [hcancel]
  calc
    ‖layerNormMat eps γ 0 X₁ - layerNormMat eps γ 0 X₂‖
      ≤ ‖layerNormMat eps γ 0 X₁‖ + ‖layerNormMat eps γ 0 X₂‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (n * d) * γ_max + Real.sqrt (n * d) * γ_max := add_le_add h₁ h₂
    _ = 2 * Real.sqrt (n * d) * γ_max := by ring

private lemma periLNRolloutScaled_sub_frobenius_le_local {d k H d_ff n D : ℕ} {dt eps : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (X₀ Y₀ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNRolloutScaled dt eps blocks X₀ - periLNRolloutScaled dt eps blocks Y₀‖ ≤
      ‖X₀ - Y₀‖ + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks := by
  induction D with
  | zero =>
      change ‖X₀ - Y₀‖ ≤ ‖X₀ - Y₀‖ + 4 * dt * (0 : ℕ) * Real.sqrt (n * d) * periGammaMax blocks
      simp
  | succ D ih =>
      let blocks' : Fin D → PeriLNBlock d k H d_ff := fun i ↦ blocks i.castSucc
      let blk : PeriLNBlock d k H d_ff := blocks (Fin.last D)
      let X₁ := periLNRolloutScaled dt eps blocks' X₀
      let Y₁ := periLNRolloutScaled dt eps blocks' Y₀
      let UX := X₁ + dt • periLNAttn eps blk X₁
      let UY := Y₁ + dt • periLNAttn eps blk Y₁
      have hsub_γ : periGammaMax blocks' ≤ periGammaMax blocks := periGammaMax_castSucc_le blocks
      have hcoeff : 0 ≤ 4 * dt * (D : ℝ) * Real.sqrt (n * d) := by positivity
      have hih : ‖X₁ - Y₁‖ ≤
          ‖X₀ - Y₀‖ + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks :=
        (ih blocks').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_γ hcoeff))
      have ha : ‖periLNAttn eps blk X₁ - periLNAttn eps blk Y₁‖ ≤
          2 * Real.sqrt (n * d) * periGammaMax blocks := by
        rw [periLNAttn_def, periLNAttn_def, layerNormAffineMat_def]
        exact layerNormMat_sub_frobenius_le_local heps blk.lnAttnOut.gain blk.lnAttnOut.bias
          (fun l ↦ by simpa only [Real.norm_eq_abs] using
            periGammaMax_attn_apply_le blocks (Fin.last D) l) _ _
      have hf : ‖periLNFFN eps blk UX - periLNFFN eps blk UY‖ ≤
          2 * Real.sqrt (n * d) * periGammaMax blocks := by
        rw [periLNFFN_def, periLNFFN_def, layerNormAffineMat_def]
        exact layerNormMat_sub_frobenius_le_local heps blk.lnFFNOut.gain blk.lnFFNOut.bias
          (fun l ↦ by simpa only [Real.norm_eq_abs] using
            periGammaMax_ffn_apply_le blocks (Fin.last D) l) _ _
      have hnorm_dt : ‖dt‖ = dt := Real.norm_of_nonneg hdt
      have hstep_eq :
          periLNRolloutScaled dt eps blocks X₀ - periLNRolloutScaled dt eps blocks Y₀ =
            (X₁ - Y₁) + dt • (periLNAttn eps blk X₁ - periLNAttn eps blk Y₁) +
              dt • (periLNFFN eps blk UX - periLNFFN eps blk UY) := by
        change (UX + dt • periLNFFN eps blk UX) - (UY + dt • periLNFFN eps blk UY) = _
        dsimp only [UX, UY]
        simp only [smul_sub]
        abel
      rw [hstep_eq]
      calc
        ‖(X₁ - Y₁) + dt • (periLNAttn eps blk X₁ - periLNAttn eps blk Y₁) +
            dt • (periLNFFN eps blk UX - periLNFFN eps blk UY)‖
          ≤ ‖(X₁ - Y₁) + dt • (periLNAttn eps blk X₁ - periLNAttn eps blk Y₁)‖ +
              ‖dt • (periLNFFN eps blk UX - periLNFFN eps blk UY)‖ := norm_add_le _ _
        _ ≤ (‖X₁ - Y₁‖ + ‖dt • (periLNAttn eps blk X₁ - periLNAttn eps blk Y₁)‖) +
              ‖dt • (periLNFFN eps blk UX - periLNFFN eps blk UY)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖X₁ - Y₁‖ + dt * ‖periLNAttn eps blk X₁ - periLNAttn eps blk Y₁‖ +
              dt * ‖periLNFFN eps blk UX - periLNFFN eps blk UY‖ := by
            simp only [norm_smul, hnorm_dt]
        _ ≤ (‖X₀ - Y₀‖ + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) +
              dt * (2 * Real.sqrt (n * d) * periGammaMax blocks) +
              dt * (2 * Real.sqrt (n * d) * periGammaMax blocks) :=
            add_le_add (add_le_add hih (mul_le_mul_of_nonneg_left ha hdt))
              (mul_le_mul_of_nonneg_left hf hdt)
        _ = ‖X₀ - Y₀‖ +
              4 * dt * ((D + 1 : ℕ) : ℝ) * Real.sqrt (n * d) * periGammaMax blocks := by
            push_cast; ring

private lemma wassersteinEDist_one_map_periLNRolloutScaled_le_local {d k H d_ff n D : ℕ}
    {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist 1
      (μ₀.map (periLNRolloutScaled dt eps blocks))
      (ν₀.map (periLNRolloutScaled dt eps blocks)) ≤
      TauCeti.wassersteinEDist 1 μ₀ ν₀ +
        ENNReal.ofReal (4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  let T : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    periLNRolloutScaled dt eps blocks
  let B : ℝ := 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks
  have hT_meas : Measurable T := measurable_periLNRolloutScaled dt eps blocks hact
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top μ₀ ν₀ ⟨μ₀.prod ν₀, TauCeti.isCoupling_prod μ₀ ν₀⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hmap_le := TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist (p := 1)
    hπ measurable_edist hT_meas.aemeasurable hT_meas.aemeasurable
  have hpair_meas : Measurable (fun z : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
      edist (T z.1) (T z.2)) :=
    measurable_edist.comp (hT_meas.prodMap hT_meas)
  rw [eLpNorm_one_eq_lintegral_eNorm hpair_meas.aestronglyMeasurable] at hmap_le
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ_eq
  simp only [eNorm_eq_self] at hmap_le hπ_eq
  have hpt : ∀ z : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ,
      edist (T z.1) (T z.2) ≤ edist z.1 z.2 + ENNReal.ofReal B := fun z ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_add (norm_nonneg _)]
    · exact ENNReal.ofReal_le_ofReal
        (periLNRolloutScaled_sub_frobenius_le_local hdt heps blocks z.1 z.2)
    · dsimp only [B]
      have hγ_nn : 0 ≤ periGammaMax blocks := periGammaMax_nonneg blocks
      positivity
  refine hmap_le.trans ?_
  calc
    ∫⁻ z, edist (T z.1) (T z.2) ∂π
      ≤ ∫⁻ z, (edist z.1 z.2 + ENNReal.ofReal B) ∂π := lintegral_mono hpt
    _ = (∫⁻ z, edist z.1 z.2 ∂π) + ∫⁻ _z, ENNReal.ofReal B ∂π :=
        lintegral_add_right _ measurable_const
    _ = TauCeti.wassersteinEDist 1 μ₀ ν₀ + ENNReal.ofReal B := by
        rw [hπ_eq, lintegral_const, measure_univ, mul_one]

private lemma integrable_norm_of_wassersteinEDist_empirical_ne_top {d n N : ℕ} [NeZero N]
    (ν : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure ν]
    (x : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (hfin : TauCeti.wassersteinEDist 1 ν
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≠ ⊤) :
    Integrable (fun X₀ : Matrix (Fin d) (Fin n) ℝ ↦ ‖X₀‖) ν := by
  let ρ : Measure (Matrix (Fin d) (Fin n) ℝ) := TauCeti.Probability.empiricalMeasureOfFintype x
  let M : ℝ := ∑ j : Fin N, ‖x j‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnorm_meas : Measurable (fun X₀ : Matrix (Fin d) (Fin n) ℝ ↦ ‖X₀‖) :=
    continuous_norm.measurable
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top ν ρ ⟨ν.prod ρ, TauCeti.isCoupling_prod ν ρ⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ_eq
  simp only [eNorm_eq_self] at hπ_eq
  have hρ_ae : ∀ᵐ Y₀ ∂ρ, ‖Y₀‖ ≤ M := by
    have hsub : {Y₀ : Matrix (Fin d) (Fin n) ℝ | ¬ ‖Y₀‖ ≤ M} = {Y₀ | M < ‖Y₀‖} := by
      ext Y₀; simp
    rw [ae_iff, hsub]
    dsimp only [ρ]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (measurableSet_lt measurable_const hnorm_meas), mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hle_M : ‖x j‖ ≤ M :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k)) (Finset.mem_univ j)
    simp [not_lt.mpr hle_M]
  have hπ_ae : ∀ᵐ z ∂π, ‖z.2‖ ≤ M :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae hρ_ae
  have hbound_ae : ∀ᵐ z ∂π, ENNReal.ofReal ‖z.1‖ ≤ edist z.1 z.2 + ENNReal.ofReal M := by
    filter_upwards [hπ_ae] with z hz
    have htri : ‖z.1‖ ≤ ‖z.1 - z.2‖ + M := calc
      ‖z.1‖ = ‖(z.1 - z.2) + z.2‖ := by abel_nf
      _ ≤ ‖z.1 - z.2‖ + ‖z.2‖ := norm_add_le _ _
      _ ≤ ‖z.1 - z.2‖ + M := add_le_add le_rfl hz
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_add (norm_nonneg _) hM_nn]
    exact ENNReal.ofReal_le_ofReal htri
  have hlint_lt : ∫⁻ X₀, ‖‖X₀‖‖ₑ ∂ν < ⊤ := by
    have heq0 : ∫⁻ X₀, ‖‖X₀‖‖ₑ ∂ν = ∫⁻ X₀, ENNReal.ofReal ‖X₀‖ ∂ν :=
      lintegral_congr fun X₀ ↦ Real.eNorm_eq_ofReal (norm_nonneg _)
    have heq1 : ∫⁻ X₀, ENNReal.ofReal ‖X₀‖ ∂ν = ∫⁻ z, ENNReal.ofReal ‖z.1‖ ∂π :=
      (hπ.lintegral_comp_fst (ENNReal.measurable_ofReal.comp hnorm_meas).aemeasurable).symm
    rw [heq0, heq1]
    calc
      ∫⁻ z, ENNReal.ofReal ‖z.1‖ ∂π
        ≤ ∫⁻ z, (edist z.1 z.2 + ENNReal.ofReal M) ∂π := lintegral_mono_ae hbound_ae
      _ = (∫⁻ z, edist z.1 z.2 ∂π) + ∫⁻ _z, ENNReal.ofReal M ∂π :=
          lintegral_add_right _ measurable_const
      _ = TauCeti.wassersteinEDist 1 ν ρ + ENNReal.ofReal M := by
          rw [hπ_eq, lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩
  exact ⟨hnorm_meas.aestronglyMeasurable, hlint_lt⟩

private lemma integral_periLNRolloutScaled_le_add_of_wassersteinEDist_le_local
    {d k H d_ff n D : ℕ} {Y : Type*} {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ} {y : Y} {L : ℝ≥0}
    (hG : LipschitzWith L (fun X ↦ G X y))
    {N : ℕ} [NeZero N] (x : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (ν : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 ≤ r)
    (hW : TauCeti.wassersteinEDist 1 ν
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r) :
    ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
      ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
        ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
        (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  let T : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    periLNRolloutScaled dt eps blocks
  let ρ : Measure (Matrix (Fin d) (Fin n) ℝ) := TauCeti.Probability.empiricalMeasureOfFintype x
  let B : ℝ := 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hγ_nn : 0 ≤ periGammaMax blocks := periGammaMax_nonneg blocks
    positivity
  rcases eq_or_ne L 0 with rfl | hL_ne
  · have hconst : ∀ X : Matrix (Fin d) (Fin n) ℝ, G X y = G 0 y := fun X ↦ by
      have hd := hG.dist_le_mul X 0
      simpa [Real.dist_eq, sub_eq_zero] using hd
    simp_rw [hconst]
    simp [Measure.real_def]
  · have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL_ne)
    let φ : Matrix (Fin d) (Fin n) ℝ → ℝ := fun X ↦ (L : ℝ)⁻¹ * G X y
    have hφ_lip : LipschitzWith 1 φ :=
      lipschitzWith_iff_dist_le_mul.mpr fun X₁ X₂ ↦ by
        have hd := hG.dist_le_mul X₁ X₂
        simp only [φ, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_inv,
          abs_of_pos hL_pos] at hd ⊢
        exact (inv_mul_le_iff₀ hL_pos).mpr (by linarith)
    have hT_meas : Measurable T := measurable_periLNRolloutScaled dt eps blocks hact
    have hφ_meas : Measurable φ := hφ_lip.continuous.measurable
    have hint_norm_ν : Integrable (fun X₀ : Matrix (Fin d) (Fin n) ℝ ↦ ‖X₀‖) ν :=
      integrable_norm_of_wassersteinEDist_empirical_ne_top ν x
        ((hW.trans_lt ENNReal.ofReal_lt_top).ne)
    have hint_norm_ρ : Integrable (fun X₀ : Matrix (Fin d) (Fin n) ℝ ↦ ‖X₀‖) ρ :=
      integrable_norm_of_wassersteinEDist_empirical_ne_top ρ x
        (by rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
            exact ENNReal.zero_ne_top)
    let B_grow : ℝ := 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
      (periGammaMax blocks + periBetaMax blocks)
    have hint_comp : ∀ (η : Measure (Matrix (Fin d) (Fin n) ℝ)),
        Integrable (fun X₀ : Matrix (Fin d) (Fin n) ℝ ↦ ‖X₀‖) η → IsProbabilityMeasure η →
        Integrable (φ ∘ T) η := fun η hη_norm _ ↦ by
      refine (hη_norm.add (integrable_const (|φ 0| + B_grow))).mono'
        (hφ_meas.comp hT_meas).aestronglyMeasurable (ae_of_all _ fun X₀ ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs]
      have h1 : |φ (T X₀) - φ 0| ≤ ‖T X₀‖ := by
        simpa [Real.dist_eq, dist_zero_right] using hφ_lip.dist_le_mul (T X₀) 0
      have h2 : |φ (T X₀)| ≤ |φ 0| + ‖T X₀‖ := by
        have htri := abs_add_le (φ (T X₀) - φ 0) (φ 0)
        rw [sub_add_cancel] at htri
        linarith
      have h3 : ‖T X₀‖ ≤ ‖X₀‖ + B_grow :=
        periLNRolloutScaled_frobenius_le hdt heps blocks X₀
      dsimp only [Pi.add_apply]
      linarith
    have hφ_ν_comp : Integrable (φ ∘ T) ν := hint_comp ν hint_norm_ν inferInstance
    have hφ_ρ_comp : Integrable (φ ∘ T) ρ := hint_comp ρ hint_norm_ρ inferInstance
    have hφ_ν : Integrable φ (ν.map T) :=
      (integrable_map_measure hφ_meas.aestronglyMeasurable hT_meas.aemeasurable).mpr hφ_ν_comp
    have hφ_ρ : Integrable φ (ρ.map T) :=
      (integrable_map_measure hφ_meas.aestronglyMeasurable hT_meas.aemeasurable).mpr hφ_ρ_comp
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ_lip hφ_ν hφ_ρ
    have hpush := wassersteinEDist_one_map_periLNRolloutScaled_le_local hdt heps blocks hact ν ρ
    have hcomb : ENNReal.ofReal (∫ X, φ X ∂(ν.map T) - ∫ X, φ X ∂(ρ.map T)) ≤
        ENNReal.ofReal (r + B) :=
      hkr.trans (hpush.trans ((add_le_add hW le_rfl).trans_eq (ENNReal.ofReal_add hr hB_nn).symm))
    have hdiff_le : ∫ X₀, φ (T X₀) ∂ν - ∫ X₀, φ (T X₀) ∂ρ ≤ r + B := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
      rw [ENNReal.toReal_ofReal (add_nonneg hr hB_nn),
        integral_map hT_meas.aemeasurable hφ_meas.aestronglyMeasurable,
        integral_map hT_meas.aemeasurable hφ_meas.aestronglyMeasurable] at htr
      by_cases hpos : 0 ≤ ∫ X₀, φ (T X₀) ∂ν - ∫ X₀, φ (T X₀) ∂ρ
      · rwa [ENNReal.toReal_ofReal hpos] at htr
      · linarith [add_nonneg hr hB_nn]
    have hG_eq : ∀ X₀ : Matrix (Fin d) (Fin n) ℝ,
        G (periLNRolloutScaled dt eps blocks X₀) y = (L : ℝ) * φ (T X₀) := fun X₀ ↦ by
      dsimp only [φ, T]; rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    have hν_mul : ∫ X₀, (L : ℝ) * φ (T X₀) ∂ν = (L : ℝ) * ∫ X₀, φ (T X₀) ∂ν :=
      integral_const_mul _ _
    have hρ_mul : ∫ X₀, (L : ℝ) * φ (T X₀) ∂ρ = (L : ℝ) * ∫ X₀, φ (T X₀) ∂ρ :=
      integral_const_mul _ _
    change ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
      ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ρ + (L : ℝ) * (r + B)
    simp_rw [hG_eq]
    rw [hν_mul, hρ_mul]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hL_pos.le
    linarith

/-- **Statistical DRO generalization bound for `Δt`-scaled Peri-LN Transformers (`3 ≤ n * d`)**:
for any compactly supported data distribution `μ` on `Matrix (Fin d) (Fin n) ℝ` (`μ Ωᶜ = 0`) in
dimension `3 ≤ n * d`, measurable FFN activations, `0 ≤ dt`, `0 ≤ eps`, and `L`-Lipschitz loss
`X ↦ G X y`, there exists `C_bar > 0` such that for every `N ≥ 1` and `0 < δ ≤ 1`, letting
`r = C_bar * N ^ (-1 / (n * d)) + (diam(Ω) / √2) * √(log(1/δ) / N)`, with probability at least
`1 - δ` over `x ~ μ^⊗N`:
1. `μ` lies in the empirical `1`-Wasserstein ball `W_1(μ, μ̂_N) ≤ r`,
2. the in-distribution population risk under `μ` is bounded by the empirical risk plus
   `L * (r + 4 * dt * D * √(n * d) * periGammaMax blocks)`, and
3. the same risk bound holds uniformly over every probability distribution `ν` satisfying
   `W_1(ν, μ̂_N) ≤ r`. -/
theorem exists_high_prob_dro_generalization_periLNRolloutScaled {d k H d_ff n D : ℕ} {Y : Type*}
    (hnd : 3 ≤ n * d) {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0)
    {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ} {y : Y} {L : ℝ≥0}
    (hG : LipschitzWith L (fun X ↦ G X y)) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let r : ℝ := C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) +
        (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N)
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r ∧
          ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂μ ≤
            ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
              ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
              (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) ∧
          ∀ (ν : Measure (Matrix (Fin d) (Fin n) ℝ)), IsProbabilityMeasure ν →
            TauCeti.wassersteinEDist 1 ν
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r →
            ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
              ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
                ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
                (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks)} := by
  obtain ⟨C_bar, hC_pos, hSample⟩ := exists_sample_complexity_wassersteinEDist_one hnd μ hΩ hμ
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  intro r
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have hdiam_nn : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
    positivity
  refine (hSample N hδ0 hδ1).trans (measureReal_mono fun x hx ↦ ?_)
  have hdeter : ∀ (ν : Measure (Matrix (Fin d) (Fin n) ℝ)), IsProbabilityMeasure ν →
      TauCeti.wassersteinEDist 1 ν
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r →
      ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
        ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
          ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
          (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) :=
    fun ν hν_prob hW ↦
      integral_periLNRolloutScaled_le_add_of_wassersteinEDist_le_local hdt heps blocks hact
        hG x ν hr_nn hW
  exact ⟨hx, hdeter μ inferInstance hx, hdeter⟩

/-- **Statistical DRO generalization bound under `diam(Ω) ≤ √2` (`3 ≤ n * d`)**: specializes
`exists_high_prob_dro_generalization_periLNRolloutScaled` to the unscaled radius
`r = C_bar * N ^ (-1 / (n * d)) + √(log(1/δ) / N)` when `Metric.diam Ω ≤ √2`. -/
theorem exists_high_prob_dro_generalization_periLNRolloutScaled_of_diam_le
    {d k H d_ff n D : ℕ} {Y : Type*}
    (hnd : 3 ≤ n * d) {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0)
    (hdiam : Metric.diam Ω ≤ Real.sqrt 2)
    {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ} {y : Y} {L : ℝ≥0}
    (hG : LipschitzWith L (fun X ↦ G X y)) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let r : ℝ := C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) +
        Real.sqrt (Real.log (1 / δ) / N)
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r ∧
          ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂μ ≤
            ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
              ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
              (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) ∧
          ∀ (ν : Measure (Matrix (Fin d) (Fin n) ℝ)), IsProbabilityMeasure ν →
            TauCeti.wassersteinEDist 1 ν
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r →
            ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
              ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
                ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
                (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks)} := by
  obtain ⟨C_bar, hC_pos, hSample⟩ :=
    exists_sample_complexity_wassersteinEDist_one_of_diam_le hnd μ hΩ hμ hdiam
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  intro r
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  refine (hSample N hδ0 hδ1).trans (measureReal_mono fun x hx ↦ ?_)
  have hdeter : ∀ (ν : Measure (Matrix (Fin d) (Fin n) ℝ)), IsProbabilityMeasure ν →
      TauCeti.wassersteinEDist 1 ν
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r →
      ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
        ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y
          ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
          (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) :=
    fun ν hν_prob hW ↦
      integral_periLNRolloutScaled_le_add_of_wassersteinEDist_le_local hdt heps blocks hact
        hG x ν hr_nn hW
  exact ⟨hx, hdeter μ inferInstance hx, hdeter⟩

/-- **Statistical DRO generalization bound for standard (`Δt = 1`) Peri-LN Transformers
(`3 ≤ n * d`)**: specializes `exists_high_prob_dro_generalization_periLNRolloutScaled` to
`periLNRollout eps blocks`. -/
theorem exists_high_prob_dro_generalization_periLNRollout {d k H d_ff n D : ℕ} {Y : Type*}
    (hnd : 3 ≤ n * d) {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ : Measure (Matrix (Fin d) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {Ω : Set (Matrix (Fin d) (Fin n) ℝ)} (hΩ : IsCompact Ω) (hμ : μ Ωᶜ = 0)
    {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ} {y : Y} {L : ℝ≥0}
    (hG : LipschitzWith L (fun X ↦ G X y)) :
    ∃ C_bar > 0, ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let r : ℝ := C_bar * (N : ℝ) ^ (-(1 : ℝ) / (n * d : ℝ)) +
        (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N)
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → Matrix (Fin d) (Fin n) ℝ |
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r ∧
          ∫ X₀, G (periLNRollout eps blocks X₀) y ∂μ ≤
            ∫ X₀, G (periLNRollout eps blocks X₀) y
              ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
              (L : ℝ) * (r + 4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) ∧
          ∀ (ν : Measure (Matrix (Fin d) (Fin n) ℝ)), IsProbabilityMeasure ν →
            TauCeti.wassersteinEDist 1 ν
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r →
            ∫ X₀, G (periLNRollout eps blocks X₀) y ∂ν ≤
              ∫ X₀, G (periLNRollout eps blocks X₀) y
                ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
                (L : ℝ) * (r + 4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks)} := by
  obtain ⟨C_bar, hC_pos, hScaled⟩ :=
    exists_high_prob_dro_generalization_periLNRolloutScaled hnd zero_le_one heps blocks hact
      μ hΩ hμ hG
  refine ⟨C_bar, hC_pos, fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  simpa only [periLNRolloutScaled_one, mul_one] using hScaled N hδ0 hδ1

end StatisticalDROGeneralization

/-! ### 4. Compact-Domain Counterexample to Unscaled Deviation Tail and Non-Degenerate Witness -/

section CounterexampleAndWitness

/-- **Counterexample to unscaled sub-Gaussian tail in compact-domain sample complexity**: on
`Matrix (Fin 2) (Fin 2) ℝ` (`3 ≤ 2 * 2`), there exist a compact domain `Ω` and a probability
measure `μ` supported on `Ω` (`μ Ωᶜ = 0`) such that for **every** constant `C_bar : ℝ`, there exist
`N : ℕ` (`0 < N`), `NeZero N`, and `0 < δ < 1` for which the unscaled event
`W_1(μ, μ̂_N) ≤ C_bar * N ^ (-1 / (2 * 2)) + √(log(1/δ) / N)` has probability strictly less than
`1 - δ`. -/
theorem exists_counterexample_sample_complexity_unscaled_tail :
    ∃ (Ω : Set (Matrix (Fin 2) (Fin 2) ℝ)) (μ : Measure (Matrix (Fin 2) (Fin 2) ℝ)),
      IsCompact Ω ∧ IsProbabilityMeasure μ ∧ μ Ωᶜ = 0 ∧
      ∀ C_bar : ℝ, ∃ (N : ℕ) (_ : NeZero N) (δ : ℝ),
        0 < N ∧ 0 < δ ∧ δ < 1 ∧
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x : Fin N → Matrix (Fin 2) (Fin 2) ℝ |
            TauCeti.wassersteinEDist 1 μ
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤
              ENNReal.ofReal (C_bar * (N : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) * (2 : ℕ) : ℝ)) +
                Real.sqrt (Real.log (1 / δ) / N))} < 1 - δ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 3
  have hM_ne : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ M := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [M] at h00
  have hM_norm : ‖M‖ = 6 := by
    have hsq : ‖M‖ ^ 2 = 6 ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [M]
      norm_num
    calc
      ‖M‖ = Real.sqrt (‖M‖ ^ 2) := (Real.sqrt_sq (norm_nonneg M)).symm
      _ = Real.sqrt (6 ^ 2) := by rw [hsq]
      _ = 6 := Real.sqrt_sq (by norm_num)
  let Ω : Set (Matrix (Fin 2) (Fin 2) ℝ) := {0, M}
  have hΩ_compact : IsCompact Ω :=
    ((Set.finite_singleton M).insert 0).isCompact
  let μ : Measure (Matrix (Fin 2) (Fin 2) ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac M
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hμ_supp : μ Ωᶜ = 0 := by
    have h0_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Ω := mem_insert 0 {M}
    have hM_mem : M ∈ Ω := mem_insert_of_mem 0 (mem_singleton M)
    have hΩc_meas : MeasurableSet Ωᶜ := hΩ_compact.isClosed.measurableSet.compl
    simp [μ, Measure.dirac_apply' _ hΩc_meas, h0_mem, hM_mem]
  have hμ_M : μ {M} = (1 / 2 : ℝ≥0∞) := by
    have hM_meas : MeasurableSet ({M} : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
      measurableSet_singleton M
    simp [μ, Measure.dirac_apply' _ hM_meas, hM_ne]
  have hW_dirac : ENNReal.ofReal 3 ≤ TauCeti.wassersteinEDist 1 μ (Measure.dirac M) := by
    have hnorm_lip : LipschitzWith 1 (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖X‖) :=
      lipschitzWith_iff_dist_le_mul.mpr fun X Y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        exact abs_norm_sub_norm_le X Y
    have hint_M : Integrable (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖X‖) (Measure.dirac M) :=
      integrable_dirac (by simp)
    have hint_μ : Integrable (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖X‖) μ :=
      ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hnorm_lip hint_M hint_μ
    have hint_M_val : ∫ X : Matrix (Fin 2) (Fin 2) ℝ, ‖X‖ ∂Measure.dirac M = 6 := by
      rw [integral_dirac, hM_norm]
    have hint_μ_val : ∫ X : Matrix (Fin 2) (Fin 2) ℝ, ‖X‖ ∂μ = 3 := by
      dsimp only [μ]
      rw [integral_add_measure
          ((integrable_dirac (by simp)).smul_measure (by simp))
          ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        norm_zero, hM_norm]
      norm_num [ENNReal.toReal_inv]
    rw [hint_M_val, hint_μ_val, show (6 : ℝ) - 3 = 3 by norm_num,
      TauCeti.wassersteinEDist_comm measurable_edist] at hkr
    exact hkr
  refine ⟨Ω, μ, hΩ_compact, hμ_prob, hμ_supp, fun C_bar ↦ ?_⟩
  let N : ℕ := if C_bar ≤ 0 then 1 else Nat.ceil (C_bar ^ 4) + 1
  have hN_pos : 0 < N := by
    dsimp only [N]; split_ifs <;> positivity
  let hN_neZero : NeZero N := ⟨hN_pos.ne'⟩
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN_pos
  have hterm1 : C_bar * (N : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) * (2 : ℕ) : ℝ)) < 1 := by
    have hexp : -(1 : ℝ) / ((2 : ℕ) * (2 : ℕ) : ℝ) = -(1 / 4 : ℝ) := by norm_num
    rw [hexp]
    by_cases hC : C_bar ≤ 0
    · have hrpos : 0 < (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_posR _
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hC hrpos.le]
    · push Not at hC
      have hN_def : N = Nat.ceil (C_bar ^ 4) + 1 := by
        dsimp only [N]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hC.not_ge
      have hC4_lt_N : C_bar ^ 4 < (N : ℝ) := calc
        C_bar ^ 4 ≤ (Nat.ceil (C_bar ^ 4) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (C_bar ^ 4) : ℝ) + 1 := lt_add_one _
        _ = (N : ℝ) := by rw [hN_def]; push_cast; rfl
      have hC_lt : C_bar < (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hr := Real.rpow_lt_rpow (by positivity) hC4_lt_N (by norm_num : (0 : ℝ) < 1 / 4)
        rw [← Real.rpow_natCast C_bar 4, ← Real.rpow_mul hC.le] at hr
        norm_num at hr
        exact hr
      rw [Real.rpow_neg hN_posR.le]
      have hrpos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_posR _
      exact (mul_inv_lt_iff₀ hrpos).mpr (by linarith)
  let δ : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have hterm2 : Real.sqrt (Real.log (1 / δ) / N) < 2 := by
    have h1δ : 1 / δ = (2 : ℝ) ^ (N + 1) := by
      dsimp only [δ]; rw [one_div_pow, one_div_one_div]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa only [Real.log_exp] using Real.log_le_log zero_lt_two h2_le
    have hlog_le : Real.log (1 / δ) ≤ 2 * (N : ℝ) := by
      rw [h1δ, Real.log_pow]; push_cast; nlinarith
    have hdiv_le : Real.log (1 / δ) / N ≤ 2 :=
      (div_le_iff₀ hN_posR).mpr hlog_le
    calc
      Real.sqrt (Real.log (1 / δ) / N)
        < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt
          (div_nonneg (Real.log_nonneg (one_le_one_div hδ_pos hδ_lt1.le)) hN_posR.le)
          (by linarith)
      _ = 2 := Real.sqrt_sq zero_le_two
  let r : ℝ := C_bar * (N : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) * (2 : ℕ) : ℝ)) +
    Real.sqrt (Real.log (1 / δ) / N)
  have hr_lt3 : r < 3 := by dsimp only [r]; linarith
  let P : Measure (Fin N → Matrix (Fin 2) (Fin 2) ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let A : Set (Fin N → Matrix (Fin 2) (Fin 2) ℝ) := Set.univ.pi fun _ ↦ {M}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton M
  have hP_A : P.real A = (1 / 2 : ℝ) ^ N := by
    rw [Measure.real_def]
    dsimp only [P, A]
    rw [Measure.pi_pi]
    simp only [hμ_M, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  let good : Set (Fin N → Matrix (Fin 2) (Fin 2) ℝ) :=
    {x | TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r}
  have hsub_compl : good ⊆ Aᶜ := by
    intro x hx hxA
    have hx_eq : ∀ j : Fin N, x j = M := fun j ↦ mem_singleton_iff.mp (hxA j (mem_univ j))
    have hemp_M : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) =
        Measure.dirac M := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
      simp_rw [hx_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← smul_assoc, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N),
        one_smul]
    have h3_le : ENNReal.ofReal 3 ≤ ENNReal.ofReal r := by
      refine hW_dirac.trans ?_
      rwa [← hemp_M]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)).mpr hr_lt3).not_ge h3_le
  have hP_good_le : P.real good ≤ 1 - (1 / 2 : ℝ) ^ N := calc
    P.real good ≤ P.real Aᶜ := measureReal_mono hsub_compl
    _ = 1 - P.real A := by
      rw [measureReal_compl hA_meas, Measure.real_def, measure_univ, ENNReal.toReal_one]
    _ = 1 - (1 / 2 : ℝ) ^ N := by rw [hP_A]
  have hpow_gt : δ < (1 / 2 : ℝ) ^ N := by
    dsimp only [δ]; rw [pow_succ]
    have hp : 0 < (1 / 2 : ℝ) ^ N := by positivity
    linarith
  exact ⟨N, hN_neZero, δ, hN_pos, hδ_pos, hδ_lt1, by change P.real good < 1 - δ; linarith⟩

/-- Concrete non-degenerate witness instantiating the high-probability statistical DRO
generalization bound on a 2-layer (`d = 3, n = 2`, `3 ≤ 2 * 3`) `Real.tanh` Peri-LN Transformer,
nontrivial 2-point compactly supported distribution `μ`, and `1`-Lipschitz Frobenius loss. -/
theorem exists_nondegenerate_statistical_dro_periLN :
    ∃ (blocks : Fin 2 → PeriLNBlock 3 2 2 4)
      (Ω : Set (Matrix (Fin 3) (Fin 2) ℝ))
      (μ : Measure (Matrix (Fin 3) (Fin 2) ℝ))
      (C_bar : ℝ),
      0 < C_bar ∧
      IsCompact Ω ∧
      IsProbabilityMeasure μ ∧
      μ Ωᶜ = 0 ∧
      0 < periGammaMax blocks ∧
      ∀ (N : ℕ) [NeZero N] {δ : ℝ}, 0 < δ → δ ≤ 1 →
        let r : ℝ := C_bar * (N : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) * (3 : ℕ) : ℝ)) +
          (Metric.diam Ω / Real.sqrt 2) * Real.sqrt (Real.log (1 / δ) / N)
        1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
          {x : Fin N → Matrix (Fin 3) (Fin 2) ℝ |
            TauCeti.wassersteinEDist 1 μ
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ≤ ENNReal.ofReal r ∧
            ∫ X₀, ‖periLNRollout (n := 2) 1 blocks X₀‖ ∂μ ≤
              ∫ X₀, ‖periLNRollout (n := 2) 1 blocks X₀‖
                ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) +
                (r + 4 * (2 : ℝ) * Real.sqrt ((2 : ℕ) * (3 : ℕ)) * periGammaMax blocks)} := by
  obtain ⟨blocks, X₀, _, hnorm, _, hact, _, _, _⟩ := exists_nondegenerate_periLN_rollout
  let Ω : Set (Matrix (Fin 3) (Fin 2) ℝ) := {X₀, -X₀}
  have hΩ_compact : IsCompact Ω :=
    ((Set.finite_singleton (-X₀)).insert X₀).isCompact
  let μ : Measure (Matrix (Fin 3) (Fin 2) ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac X₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-X₀)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hμ_supp : μ Ωᶜ = 0 := by
    have h1 : X₀ ∈ Ω := mem_insert X₀ {-X₀}
    have h2 : -X₀ ∈ Ω := mem_insert_of_mem X₀ (mem_singleton (-X₀))
    have hc : MeasurableSet Ωᶜ := hΩ_compact.isClosed.measurableSet.compl
    simp [μ, Measure.dirac_apply' _ hc, h1, h2]
  have hmeas_act : ∀ i : Fin 2, Measurable (blocks i).ffn.act := fun i ↦ by
    rw [(hact i).2.2]
    exact (NeuralNetwork.contDiff_tanh (k := 0)).continuous.measurable
  have hγ_pos : 0 < periGammaMax blocks := by
    have h0 := (hnorm 0).1 0
    have hle : |(blocks 0).lnAttnOut.gain 0| ≤ periGammaMax blocks := by
      simpa only [Real.norm_eq_abs] using periGammaMax_attn_apply_le blocks 0 0
    exact lt_of_lt_of_le (abs_pos.mpr h0) hle
  let G : Matrix (Fin 3) (Fin 2) ℝ → Unit → ℝ := fun X _ ↦ ‖X‖
  have hG_lip : LipschitzWith 1 (fun X ↦ G X ()) :=
    lipschitzWith_iff_dist_le_mul.mpr fun X Y ↦ by
      dsimp only [G]
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le X Y
  obtain ⟨C_bar, hC_pos, hDRO⟩ := exists_high_prob_dro_generalization_periLNRollout
    (d := 3) (n := 2) (by norm_num) zero_le_one blocks hmeas_act μ hΩ_compact hμ_supp
    (y := ()) hG_lip
  refine ⟨blocks, Ω, μ, C_bar, hC_pos, hΩ_compact, hμ_prob, hμ_supp, hγ_pos,
    fun N _ {δ} hδ0 hδ1 ↦ ?_⟩
  intro r
  refine (hDRO N hδ0 hδ1).trans (measureReal_mono fun x hx ↦ ⟨hx.1, ?_⟩)
  have h21 := hx.2.1
  dsimp only [G] at h21
  have heq : 4 * ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) * (3 : ℕ)) * periGammaMax blocks =
      4 * (2 : ℝ) * Real.sqrt ((2 : ℕ) * (3 : ℕ)) * periGammaMax blocks := by norm_num
  rw [NNReal.coe_one, one_mul, heq] at h21
  exact h21

end CounterexampleAndWitness

end Papers.arxiv_2510_09904
