module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19273.Assouad

import Papers.arxiv_2501_19273.MomentBounds

/-!
# Self-Consuming KL Perturbation Bound and Minimax Lower Bounds

Formalization of KL-bound-to-risk bridges, Lemma 7 for self-consuming sample laws, the
self-consuming KL perturbation upper bound (Appendix A), and Theorem 1 (with $k = 1$ sharpness
disproofs) for `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_19273`:

* `assouadDelta_mem_Icc_quarter`, `iSup_integral_l2SqLoss_ge_of_klDiv_le`,
  `iSup_integral_l1Loss_ge_of_klDiv_le`, `iSup_integral_l2SqLoss_ge_of_klDiv_le_quarter`: reusable
  KL-bound-to-risk lower bound bridges for accumulation, oracle, and data-replacement analyses.
* `klDiv_selfConsumingMeasure_assouad_ne_top`, `minimaxL2SqRisk_ge_assouad_kl`,
  `minimaxL1Risk_ge_assouad_kl`: unconditional KL finiteness on $\delta \in [0, 1)$ and Lemma 7
  for self-consuming estimation.
* `klDiv_selfConsumingMeasure_assouad_le`, `toReal_klDiv_selfConsumingMeasure_assouad_le`:
  chain-rule KL upper bound for Assouad-perturbed self-consuming laws in terms of
  $\sum_{i=0}^t n_i \alpha_i^2 + h_t(1/(4k))$.
* `minimaxL2SqRisk_ge`, `minimaxL1Risk_ge`, `minimaxL2SqRisk_ge_of_le_quarter`: Theorem 1 for
  $\ell_2^2$ and $\ell_1$ minimax risks when $k \ge 2$ and the effective sample size plus
  cumulative error term is at least $k / 4$ (and the complementary $1 / (128 k)$ bound when
  $\le k / 4$).
* `not_minimaxL2SqRisk_ge_of_eq_one`, `not_minimaxL1Risk_ge_of_eq_one`: sharpness disproofs
  showing that Theorem 1 requires $k \ge 2$.

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Lemma 7 (lines 449–455, 668–701):
  `minimaxL2SqRisk_ge_assouad_kl`, `minimaxL1Risk_ge_assouad_kl`.
* Theorem 1 KL perturbation step (lines 466–492):
  `klDiv_selfConsumingMeasure_assouad_le`, `toReal_klDiv_selfConsumingMeasure_assouad_le`.
* Theorem 1 (lines 194–201, 493–496): `minimaxL2SqRisk_ge`,
  `minimaxL1Risk_ge`, `minimaxL2SqRisk_ge_of_le_quarter`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory

/-- Helper lemma proving `√(k / (64 * B)) ∈ [0, 1 / 4]` whenever `2 ≤ k` and `k / 4 ≤ B`. -/
theorem assouadDelta_mem_Icc_quarter {k : ℕ} (hk : 2 ≤ k) {B : ℝ} (hB : (k : ℝ) / 4 ≤ B) :
    Real.sqrt ((k : ℝ) / (64 * B)) ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma kl_le_one_half_of_bound {k : ℕ} (hk : 2 ≤ k) {B δ : ℝ} (hB_pos : 0 < B)
    (hδ_sq : δ ^ 2 = (k : ℝ) / (64 * B)) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4) :
    8 * δ ^ 2 * B / ((k : ℝ) * (9 / 16 - δ ^ 2)) ≤ 1 / 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hδ_sq_le : δ ^ 2 ≤ 1 / 16 := by nlinarith
  have hden_pos : 0 < (k : ℝ) * (9 / 16 - δ ^ 2) := by nlinarith
  have hnum : 8 * δ ^ 2 * B = (k : ℝ) / 8 := by
    rw [hδ_sq]; field_simp [hk_pos.ne', hB_pos.ne']; ring
  rw [hnum, div_le_iff₀ hden_pos]; nlinarith

private lemma kl_le_one_half_of_quarter {k : ℕ} (hk : 2 ≤ k) {B : ℝ} (hB : B ≤ (k : ℝ) / 4) :
    8 * (1 / 4 : ℝ) ^ 2 * B / ((k : ℝ) * (9 / 16 - (1 / 4 : ℝ) ^ 2)) ≤ 1 / 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity)]; linarith

private lemma assouad_one_sub_sqrt_kl_sum_ge_half {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) [NeZero k] (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : C ≤ 1 / 2)
    (hkl : ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
      InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v))
        (μ (assouadStdSimplex δ hδ (assouadFlip v j))) ≤ ENNReal.ofReal C) :
    1 / 2 ≤ 1 - Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) *
      ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
        (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
          (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal) := by
  have hhalf_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsup_each : ∀ j : Fin (k / 2), (⨆ v : {v : AssouadVertex k // v j = true},
      (InformationTheory.klDiv (μ (assouadStdSimplex δ hδ v.1))
        (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal) ≤ 1 / 2 := fun j ↦ by
    have : Nonempty {v : AssouadVertex k // v j = true} := ⟨⟨fun _ ↦ true, rfl⟩⟩
    exact ciSup_le fun v ↦ ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((hkl j v.1 v.2).trans (ENNReal.ofReal_le_ofReal hC))
  have hkl_sum : (1 / (2 * ((k / 2 : ℕ) : ℝ))) * ∑ j : Fin (k / 2), ⨆ v :
      {v : AssouadVertex k // v j = true}, (InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v.1)) (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal ≤
      1 / 4 := by
    calc _ ≤ (1 / (2 * ((k / 2 : ℕ) : ℝ))) * ∑ _j : Fin (k / 2), (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsup_each j) (by positivity)
      _ = 1 / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hhalf_pos.ne']; ring
  have hsqrt : Real.sqrt ((1 / (2 * ((k / 2 : ℕ) : ℝ))) * ∑ j : Fin (k / 2), ⨆ v :
      {v : AssouadVertex k // v j = true}, (InformationTheory.klDiv
        (μ (assouadStdSimplex δ hδ v.1)) (μ (assouadStdSimplex δ hδ (assouadFlip v.1 j)))).toReal) ≤
      1 / 2 :=
    (Real.sqrt_le_sqrt hkl_sum).trans (by rw [Real.sqrt_le_iff]; norm_num)
  linarith

/-- Reusable KL-bound-to-$\ell_2^2$-risk engine: if `2 ≤ k`, `(k : ℝ) / 4 ≤ B`, and at
`δ = √(k / (64 B))` every Assouad coordinate flip has KL divergence at most
`8 δ² B / (k (9/16 - δ²))`, then the worst-case $\ell_2^2$ risk of every measurable estimator is
at least `(1 / 512) / B`. -/
theorem iSup_integral_l2SqLoss_ge_of_klDiv_le {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] {B : ℝ} (hB : (k : ℝ) / 4 ≤ B)
    (hkl : let δ := Real.sqrt ((k : ℝ) / (64 * B))
      have hδ : δ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(assouadDelta_mem_Icc_quarter hk hB).1,
         (assouadDelta_mem_Icc_quarter hk hB).2.trans (by norm_num)⟩
      ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
        InformationTheory.klDiv (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
          (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≤
          ENNReal.ofReal (8 * δ ^ 2 * B / ((k : ℝ) * (9 / 16 - δ ^ 2))))
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    (1 / 512 : ℝ) / B ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l2SqLoss (est ω) p ∂(μ p) := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB
  let δ := Real.sqrt ((k : ℝ) / (64 * B))
  have hδq := assouadDelta_mem_Icc_quarter hk hB
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδq.1, hδq.2.trans (by norm_num)⟩
  have hδ_sq : δ ^ 2 = (k : ℝ) / (64 * B) := Real.sq_sqrt (by positivity)
  have hlhs : (1 / 512 : ℝ) / B = (δ ^ 2 / (4 * (k : ℝ))) * (1 / 2) := by
    rw [hδ_sq]; field_simp [hk_pos.ne', hB_pos.ne']; ring
  exact hlhs.symm ▸ (mul_le_mul_of_nonneg_left (assouad_one_sub_sqrt_kl_sum_ge_half hk μ δ hδ
    (kl_le_one_half_of_bound hk hB_pos hδ_sq hδq.1 hδq.2) hkl) (by positivity)).trans
    (iSup_integral_l2SqLoss_ge_assouad_kl_pinsker hk μ δ hδ
      (fun j v hv ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j v hv)) hest)

/-- Reusable KL-bound-to-$\ell_1$-risk engine: under the same KL upper bound as
`iSup_integral_l2SqLoss_ge_of_klDiv_le`, the worst-case $\ell_1$ risk of every measurable
estimator is at least `√((k / 4096) / B)`. -/
theorem iSup_integral_l1Loss_ge_of_klDiv_le {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] {B : ℝ} (hB : (k : ℝ) / 4 ≤ B)
    (hkl : let δ := Real.sqrt ((k : ℝ) / (64 * B))
      have hδ : δ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(assouadDelta_mem_Icc_quarter hk hB).1,
         (assouadDelta_mem_Icc_quarter hk hB).2.trans (by norm_num)⟩
      ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
        InformationTheory.klDiv (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
          (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≤
          ENNReal.ofReal (8 * δ ^ 2 * B / ((k : ℝ) * (9 / 16 - δ ^ 2))))
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    Real.sqrt (((k : ℝ) / 4096) / B) ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l1Loss (est ω) p ∂(μ p) := by
  have : NeZero k := ⟨by omega⟩
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB
  let δ := Real.sqrt ((k : ℝ) / (64 * B))
  have hδq := assouadDelta_mem_Icc_quarter hk hB
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδq.1, hδq.2.trans (by norm_num)⟩
  have hδ_sq : δ ^ 2 = (k : ℝ) / (64 * B) := Real.sq_sqrt (by positivity)
  have hlhs : Real.sqrt (((k : ℝ) / 4096) / B) = (δ / 4) * (1 / 2) := by
    have hsq : ((δ / 4) * (1 / 2)) ^ 2 = ((k : ℝ) / 4096) / B := by
      have h1 : ((δ / 4) * (1 / 2)) ^ 2 = δ ^ 2 / 64 := by ring
      rw [h1, hδ_sq, div_div, div_div]; congr 1; ring
    rw [← hsq, Real.sqrt_sq (mul_nonneg (div_nonneg hδ.1 (by norm_num)) (by norm_num))]
  exact hlhs.symm ▸ (mul_le_mul_of_nonneg_left (assouad_one_sub_sqrt_kl_sum_ge_half hk μ δ hδ
    (kl_le_one_half_of_bound hk hB_pos hδ_sq hδq.1 hδq.2) hkl)
    (div_nonneg hδ.1 (by norm_num))).trans (iSup_integral_l1Loss_ge_assouad_kl_pinsker hk μ δ hδ
      (fun j v hv ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j v hv)) hest)

/-- Small-effective-sample $\ell_2^2$ lower bound: if `2 ≤ k`, `B ≤ (k : ℝ) / 4`, and at
`δ = 1 / 4` every Assouad coordinate flip has KL divergence at most
`8 (1/4)² B / (k (9/16 - (1/4)²))`, then the worst-case $\ell_2^2$ risk of every measurable
estimator is at least `1 / (128 * k)`. -/
theorem iSup_integral_l2SqLoss_ge_of_klDiv_le_quarter {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hk : 2 ≤ k) (μ : Convexity.StdSimplex ℝ≥0 (Fin k) → MeasureTheory.Measure Ω)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)] {B : ℝ} (hB : B ≤ (k : ℝ) / 4)
    (hkl : let δ : ℝ := 1 / 4
      have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
        InformationTheory.klDiv (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
          (μ (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≤
          ENNReal.ofReal (8 * δ ^ 2 * B / ((k : ℝ) * (9 / 16 - δ ^ 2))))
    {est : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} (hest : Measurable est) :
    1 / (128 * (k : ℝ)) ≤
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k), ∫ ω, l2SqLoss (est ω) p ∂(μ p) := by
  have : NeZero k := ⟨by omega⟩
  let δ : ℝ := 1 / 4
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlhs : 1 / (128 * (k : ℝ)) = (δ ^ 2 / (4 * (k : ℝ))) * (1 / 2) := by dsimp [δ]; ring
  exact hlhs.symm ▸ (mul_le_mul_of_nonneg_left (assouad_one_sub_sqrt_kl_sum_ge_half hk μ δ hδ
    (kl_le_one_half_of_quarter hk hB) hkl) (by positivity)).trans
    (iSup_integral_l2SqLoss_ge_assouad_kl_pinsker hk μ δ hδ
      (fun j v hv ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j v hv)) hest)

private lemma coe_weights_mixStdSimplex_pos_of_pos_alpha {k : ℕ} [NeZero k]
    {δ α : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α)
    (v : AssouadVertex k) (p' : Convexity.StdSimplex ℝ≥0 (Fin k)) (j' : Fin k) :
    0 < ((mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v) p' α hα).weights j' : ℝ) := by
  rw [coe_weights_mixStdSimplex]
  linarith [mul_pos hα_pos (coe_weights_assouadStdSimplex_pos hδ v j'),
    mul_nonneg (sub_nonneg.mpr hα.2) (NNReal.coe_nonneg (p'.weights j'))]

private lemma lintegral_klDiv_mixStdSimplex_ne_top {k t : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α_next : ℝ) (hα_next : α_next ∈ Set.Icc (0 : ℝ) 1) (est : StageEstimator n k t)
    {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (v w : AssouadVertex k)
    (μ : MeasureTheory.Measure (SampleHistory n k t)) [MeasureTheory.IsProbabilityMeasure μ] :
    ∫⁻ x, InformationTheory.klDiv
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v) (est x) α_next hα_next))
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ w) (est x) α_next hα_next))
      ∂μ ≠ ⊤ := by
  rcases eq_or_lt_of_le hα_next.1 with hzero | hpos
  · have hconst : ∀ x, mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v) (est x) α_next
        hα_next = mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ w) (est x) α_next hα_next :=
      fun x ↦ by ext j : 2; exact NNReal.coe_injective (by simp [← hzero])
    simp [hconst]
  · let f : SampleHistory n k t → ℝ≥0∞ := fun x ↦ InformationTheory.klDiv
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v) (est x) α_next hα_next))
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ w) (est x) α_next hα_next))
    obtain ⟨x_max, _, hx_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (SampleHistory n k t)) f Finset.univ_nonempty
    exact ne_top_of_le_ne_top (klDiv_categoricalMeasure_ne_top_of_pos _ _
      (coe_weights_mixStdSimplex_pos_of_pos_alpha hδ hα_next hpos w (est x_max)))
      ((MeasureTheory.lintegral_mono fun x ↦ hx_max x (Finset.mem_univ x)).trans_eq
        (by rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]))

/-- Unconditional finiteness of KL divergence between Assouad-perturbed self-consuming laws for
any `δ ∈ [0, 1)`. -/
theorem klDiv_selfConsumingMeasure_assouad_ne_top {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ)
    (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    (v w : AssouadVertex k) :
    InformationTheory.klDiv
        (selfConsumingMeasure n α t hα pHat (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ v))
        (selfConsumingMeasure n α t hα pHat (assouadStdSimplex δ ⟨hδ.1, hδ.2.le⟩ w)) ≠ ⊤ := by
  induction t with
  | zero =>
    rw [klDiv_selfConsumingMeasure_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n 0))
      (klDiv_categoricalMeasure_ne_top_of_pos _ _ (coe_weights_assouadStdSimplex_pos hδ w))
  | succ t ih =>
    rw [klDiv_selfConsumingMeasure_succ]
    exact ENNReal.add_ne_top.mpr ⟨ih _ _, ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n (t + 1)))
      (lintegral_klDiv_mixStdSimplex_ne_top n (α (t + 1))
        (hα (t + 1) (Nat.succ_pos t) le_rfl) (pHat (Fin.last t)) hδ v w _)⟩

/-- Lemma 7 for $\ell_2^2$ minimax risk in the self-consuming
estimation model (`2 ≤ k`, `δ ∈ [0, 1)`). -/
theorem minimaxL2SqRisk_ge_assouad_kl {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    (δ ^ 2 / (4 * (k : ℝ))) * (1 - Real.sqrt ((2 / (k : ℝ)) *
      ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
        (InformationTheory.klDiv (selfConsumingMeasure n α t hα pHat
            (@assouadStdSimplex k ⟨by omega⟩ δ ⟨hδ.1, hδ.2.le⟩ v.1))
          (selfConsumingMeasure n α t hα pHat (@assouadStdSimplex k ⟨by omega⟩ δ
            ⟨hδ.1, hδ.2.le⟩ (assouadFlip v.1 j)))).toReal)) ≤
      minimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  rw [minimaxL2SqRisk_def, minimaxRisk_def]; refine le_ciInf fun est ↦ ?_; rw [worstCaseRisk_def]
  exact iSup_integral_l2SqLoss_ge_assouad_kl hk (selfConsumingMeasure n α t hα pHat) δ
    ⟨hδ.1, hδ.2.le⟩
    (fun j v _ ↦ klDiv_selfConsumingMeasure_assouad_ne_top n α t hα pHat hδ v (assouadFlip v j))
    (measurable_of_finite est)

/-- Lemma 7 for $\ell_1$ minimax risk in the self-consuming
estimation model (`2 ≤ k`, `δ ∈ [0, 1)`). -/
theorem minimaxL1Risk_ge_assouad_kl {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    (δ / 4) * (1 - Real.sqrt ((2 / (k : ℝ)) *
      ∑ j : Fin (k / 2), ⨆ v : {v : AssouadVertex k // v j = true},
        (InformationTheory.klDiv (selfConsumingMeasure n α t hα pHat
            (@assouadStdSimplex k ⟨by omega⟩ δ ⟨hδ.1, hδ.2.le⟩ v.1))
          (selfConsumingMeasure n α t hα pHat (@assouadStdSimplex k ⟨by omega⟩ δ
            ⟨hδ.1, hδ.2.le⟩ (assouadFlip v.1 j)))).toReal)) ≤
      minimaxL1Risk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  rw [minimaxL1Risk_def, minimaxRisk_def]; refine le_ciInf fun est ↦ ?_; rw [worstCaseRisk_def]
  exact iSup_integral_l1Loss_ge_assouad_kl hk (selfConsumingMeasure n α t hα pHat) δ
    ⟨hδ.1, hδ.2.le⟩
    (fun j v _ ↦ klDiv_selfConsumingMeasure_assouad_ne_top n α t hα pHat hδ v (assouadFlip v j))
    (measurable_of_finite est)

/-! ### 3. Self-Consuming KL Perturbation Upper Bound -/

private lemma sum_chiSq_assouad_split {k : ℕ} (f : Fin k → ℝ) (j : Fin (k / 2))
    (hf : ∀ j' : Fin k, j' ≠ ⟨j.1, by omega⟩ → j' ≠ ⟨j.1 + k / 2, by omega⟩ → f j' = 0) :
    ∑ j' : Fin k, f j' = f ⟨j.1, by omega⟩ + f ⟨j.1 + k / 2, by omega⟩ := by
  let j₁ : Fin k := ⟨j.1, by omega⟩; let j₂ : Fin k := ⟨j.1 + k / 2, by omega⟩
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₁),
    ← Finset.add_sum_erase (Finset.univ.erase j₁) f
      (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩),
    Finset.sum_eq_zero fun x hx ↦ hf x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      (Finset.mem_erase.mp hx).1, add_zero]

private lemma toReal_klDiv_categorical_assouad_le {k : ℕ} [NeZero k] {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (v : AssouadVertex k) (j : Fin (k / 2))
    (hv : v j = true) :
    (InformationTheory.klDiv (TauCeti.Probability.categoricalMeasure
        (assouadStdSimplex δ ⟨hδ.1, hδ.2.trans (by norm_num)⟩ v))
      (TauCeti.Probability.categoricalMeasure
        (assouadStdSimplex δ ⟨hδ.1, hδ.2.trans (by norm_num)⟩ (assouadFlip v j)))).toReal ≤
      8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2)) := by
  have hδ_ico : δ ∈ Set.Ico (0 : ℝ) 1 := ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
  have hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_ico.1, hδ_ico.2.le⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hchi := toReal_klDiv_categoricalMeasure_le_sum_sq_div
    (assouadStdSimplex δ hδ_icc v) (assouadStdSimplex δ hδ_icc (assouadFlip v j))
    (coe_weights_assouadStdSimplex_pos hδ_ico (assouadFlip v j))
  rw [sum_chiSq_assouad_split _ j (fun j' h1 h2 ↦ by
    rw [coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv j',
      ite_eq_right (fun h ↦ h1 (Fin.ext h)), ite_eq_right (fun h ↦ h2 (Fin.ext h))]; simp)] at hchi
  have h1 : (((assouadStdSimplex δ hδ_icc v).weights ⟨j.1, by omega⟩ : ℝ) -
      ((assouadStdSimplex δ hδ_icc (assouadFlip v j)).weights ⟨j.1, by omega⟩ : ℝ)) ^ 2 /
      ((assouadStdSimplex δ hδ_icc (assouadFlip v j)).weights ⟨j.1, by omega⟩ : ℝ) =
      (4 * δ ^ 2 / (k : ℝ)) * (1 / (1 - δ)) := by
    rw [coe_weights_assouadStdSimplex_first, coe_weights_assouadStdSimplex_first, assouadFlip_same,
      hv, assouadSign_true, Bool.not_true, assouadSign_false]
    have h1δ : (1 - δ : ℝ) ≠ 0 := (sub_pos.mpr hδ_ico.2).ne'
    rw [show ((1 + 1 * δ) / (k : ℝ) - (1 + -1 * δ) / (k : ℝ)) ^ 2 =
        4 * δ ^ 2 / (k : ℝ) ^ 2 by ring,
      show (1 + -1 * δ) / (k : ℝ) = (1 - δ) / (k : ℝ) by ring]
    field_simp [hk_pos.ne', h1δ]
  have h2 : (((assouadStdSimplex δ hδ_icc v).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) -
      ((assouadStdSimplex δ hδ_icc (assouadFlip v j)).weights ⟨j.1 + k / 2, by omega⟩ : ℝ)) ^ 2 /
      ((assouadStdSimplex δ hδ_icc (assouadFlip v j)).weights ⟨j.1 + k / 2, by omega⟩ : ℝ) =
      (4 * δ ^ 2 / (k : ℝ)) * (1 / (1 + δ)) := by
    rw [coe_weights_assouadStdSimplex_second, coe_weights_assouadStdSimplex_second,
      assouadFlip_same, hv, assouadSign_true, Bool.not_true, assouadSign_false]
    have h1δ : (1 + δ : ℝ) ≠ 0 := by linarith [hδ.1]
    field_simp [hk_pos.ne', h1δ]; ring
  rw [h1, h2, ← mul_add] at hchi
  exact (hchi.trans (mul_le_mul_of_nonneg_left (inv_one_sub_add_inv_one_add_le hδ)
    (by positivity))).trans_eq (by field_simp [hk_pos.ne']; ring)

private lemma toReal_lintegral_klDiv_mixStdSimplex_assouad_le {k t : ℕ} [NeZero k] (n : ℕ → ℕ)
    (α : ℕ → ℝ) (hα : ∀ i, 1 ≤ i → i ≤ t + 1 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin (t + 1), StageEstimator n k i.1) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (j : Fin (k / 2)) (v : AssouadVertex k) (hv : v j = true) :
    let hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
    let hα_prev : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)
    let pHat_prev : ∀ i : Fin t, StageEstimator n k i.1 := fun i ↦ pHat i.castSucc
    let hα_next := hα (t + 1) (Nat.succ_pos t) le_rfl
    let pv := assouadStdSimplex δ hδ_icc v
    let pw := assouadStdSimplex δ hδ_icc (assouadFlip v j)
    let μ := selfConsumingMeasure n α t hα_prev pHat_prev pv
    (∫⁻ x, InformationTheory.klDiv
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next))
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next))
      ∂μ).toReal ≤
      8 * δ ^ 2 *
          (α (t + 1) ^ 2 +
            α (t + 1) * stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ)))) /
        ((k : ℝ) * (9 / 16 - δ ^ 2)) := by
  intro hδ_icc hα_prev pHat_prev hα_next pv pw μ
  have hδ_ico : δ ∈ Set.Ico (0 : ℝ) 1 := ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rcases eq_or_lt_of_le hα_next.1 with hzero | hα_pos
  · have hconst : ∀ x,
        mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next =
          mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next := fun x ↦ by
      ext j' : 2; exact NNReal.coe_injective (by simp [← hzero])
    simp_rw [hconst, InformationTheory.klDiv_self, MeasureTheory.lintegral_zero,
      ENNReal.toReal_zero]
    simp [← hzero]
  · let f_enn : SampleHistory n k t → ℝ≥0∞ := fun x ↦ InformationTheory.klDiv
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next))
      (TauCeti.Probability.categoricalMeasure
        (mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next))
    have hlint_eq : (∫⁻ x, f_enn x ∂μ).toReal = ∫ x, (f_enn x).toReal ∂μ := by
      have h_eq : (fun x ↦ ENNReal.ofReal ((f_enn x).toReal)) = f_enn := by
        ext x; exact ENNReal.ofReal_toReal (klDiv_categoricalMeasure_ne_top_of_pos _ _
          (coe_weights_mixStdSimplex_pos_of_pos_alpha hδ_ico hα_next hα_pos (assouadFlip v j)
            (pHat (Fin.last t) x)))
      have h_int := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (μ := μ)
        (f := fun x ↦ (f_enn x).toReal) MeasureTheory.Integrable.of_finite
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      rw [h_eq] at h_int
      rw [← h_int, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦
        ENNReal.toReal_nonneg)]
    rw [hlint_eq]
    let j₁ : Fin k := ⟨j.1, by omega⟩; let j₂ : Fin k := ⟨j.1 + k / 2, by omega⟩
    let g₁ : SampleHistory n k t → ℝ := fun x ↦ 1 / ((α (t + 1) * (1 - δ) / (k : ℝ)) +
      (1 - α (t + 1)) * ((pHat (Fin.last t) x).weights j₁ : ℝ))
    let g₂ : SampleHistory n k t → ℝ := fun x ↦ 1 / ((α (t + 1) * (1 + δ) / (k : ℝ)) +
      (1 - α (t + 1)) * ((pHat (Fin.last t) x).weights j₂ : ℝ))
    have hpoint : ∀ x, (f_enn x).toReal ≤
        (4 * (α (t + 1) * δ) ^ 2 / (k : ℝ) ^ 2) * (g₁ x + g₂ x) := fun x ↦ by
      have hchi := toReal_klDiv_categoricalMeasure_le_sum_sq_div
        (mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next)
        (mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next)
        (coe_weights_mixStdSimplex_pos_of_pos_alpha hδ_ico hα_next hα_pos (assouadFlip v j)
          (pHat (Fin.last t) x))
      have hdiff : ∀ j' : Fin k,
          ((mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j' : ℝ) -
            ((mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j' : ℝ) =
            α (t + 1) * ((pv.weights j' : ℝ) - (pw.weights j' : ℝ)) := fun j' ↦ by
        simp only [coe_weights_mixStdSimplex]; ring
      rw [sum_chiSq_assouad_split _ j (fun j' hj'1 hj'2 ↦ by
        rw [hdiff j', coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv j',
          ite_eq_right (fun h ↦ hj'1 (Fin.ext h)), ite_eq_right (fun h ↦ hj'2 (Fin.ext h))]; simp)]
        at hchi
      have hterm1 : (((mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j₁ :
            ℝ) - ((mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j₁ : ℝ)) ^
          2 / ((mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j₁ : ℝ) =
          (4 * (α (t + 1) * δ) ^ 2 / (k : ℝ) ^ 2) * g₁ x := by
        rw [hdiff j₁, coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv j₁, ite_eq_left rfl,
          coe_weights_mixStdSimplex, coe_weights_assouadStdSimplex_first, assouadFlip_same, hv]
        simp only [Bool.not_true, assouadSign_false, neg_one_mul, g₁]; ring
      have hterm2 : (((mixStdSimplex pv (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j₂ :
            ℝ) - ((mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j₂ : ℝ)) ^
          2 / ((mixStdSimplex pw (pHat (Fin.last t) x) (α (t + 1)) hα_next).weights j₂ : ℝ) =
          (4 * (α (t + 1) * δ) ^ 2 / (k : ℝ) ^ 2) * g₂ x := by
        rw [hdiff j₂, coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv j₂,
          ite_eq_right (by dsimp [j₂]; omega), ite_eq_left rfl, coe_weights_mixStdSimplex,
          coe_weights_assouadStdSimplex_second, assouadFlip_same, hv]
        simp only [Bool.not_true, assouadSign_false, neg_one_mul, sub_neg_eq_add, g₂]; ring
      rw [hterm1, hterm2, ← mul_add] at hchi; exact hchi
    have hint_mono : ∫ x, (f_enn x).toReal ∂μ ≤
        (4 * (α (t + 1) * δ) ^ 2 / (k : ℝ) ^ 2) * ((∫ x, g₁ x ∂μ) + (∫ x, g₂ x ∂μ)) :=
      (MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite hpoint).trans_eq (by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add
            MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite])
    have ha₁ : 0 < α (t + 1) * (1 - δ) / (k : ℝ) :=
      div_pos (mul_pos hα_pos (sub_pos.mpr hδ_ico.2)) hk_pos
    have ha₂ : 0 < α (t + 1) * (1 + δ) / (k : ℝ) :=
      div_pos (mul_pos hα_pos (by linarith [hδ.1])) hk_pos
    have hb_nonneg : 0 ≤ 1 - α (t + 1) := sub_nonneg.mpr hα_next.2
    have hc₁ : 0 ≤ (pv.weights j₁ : ℝ) - 1 / (4 * (k : ℝ)) := by
      rw [coe_weights_assouadStdSimplex_first, hv, assouadSign_true, one_mul,
        show (1 + δ) / (k : ℝ) - 1 / (4 * (k : ℝ)) = (3 / 4 + δ) / (k : ℝ) by ring]
      exact div_nonneg (by linarith [hδ.1]) hk_pos.le
    have hc₂ : 0 ≤ (pv.weights j₂ : ℝ) - 1 / (4 * (k : ℝ)) := by
      rw [coe_weights_assouadStdSimplex_second, hv, assouadSign_true, one_mul,
        show (1 - δ) / (k : ℝ) - 1 / (4 * (k : ℝ)) = (3 / 4 - δ) / (k : ℝ) by ring]
      exact div_nonneg (by linarith [hδ.2]) hk_pos.le
    have hg₁_int := integral_inv_add_mul_le (Q := μ)
      (measurable_of_finite fun x ↦ ((pHat (Fin.last t) x).weights j₁ : ℝ)).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ NNReal.coe_nonneg _) ha₁ hb_nonneg hc₁
    have hg₂_int := integral_inv_add_mul_le (Q := μ)
      (measurable_of_finite fun x ↦ ((pHat (Fin.last t) x).weights j₂ : ℝ)).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ NNReal.coe_nonneg _) ha₂ hb_nonneg hc₂
    have hprob₁ := measureReal_lt_sub_le_stageErrorProb n α (t + 1) hα pHat (Nat.succ_pos t) le_rfl
      (1 / (4 * (k : ℝ))) pv j₁
    have hprob₂ := measureReal_lt_sub_le_stageErrorProb n α (t + 1) hα pHat (Nat.succ_pos t) le_rfl
      (1 / (4 * (k : ℝ))) pv j₂
    have hpvj₁ : (pv.weights j₁ : ℝ) - 1 / (4 * (k : ℝ)) = (3 / 4 + δ) / (k : ℝ) := by
      rw [coe_weights_assouadStdSimplex_first, hv, assouadSign_true, one_mul]; ring
    have hpvj₂ : (pv.weights j₂ : ℝ) - 1 / (4 * (k : ℝ)) = (3 / 4 - δ) / (k : ℝ) := by
      rw [coe_weights_assouadStdSimplex_second, hv, assouadSign_true, one_mul]; ring
    rw [hpvj₁] at hg₁_int hprob₁; rw [hpvj₂] at hg₂_int hprob₂
    have hg₁_scaled : ∫ x, g₁ x ∂μ ≤
        (k : ℝ) * (stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) /
          (α (t + 1) * (1 - δ)) + 1 / (α (t + 1) * (1 - δ) + (1 - α (t + 1)) * (3 / 4 + δ))) :=
      (hg₁_int.trans (add_le_add (div_le_div_of_nonneg_right hprob₁ ha₁.le) le_rfl)).trans_eq
        (by field_simp [hk_pos.ne'])
    have hg₂_scaled : ∫ x, g₂ x ∂μ ≤
        (k : ℝ) * (stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) /
          (α (t + 1) * (1 + δ)) + 1 / (α (t + 1) * (1 + δ) + (1 - α (t + 1)) * (3 / 4 - δ))) :=
      (hg₂_int.trans (add_le_add (div_le_div_of_nonneg_right hprob₂ ha₂.le) le_rfl)).trans_eq
        (by field_simp [hk_pos.ne'])
    have hsum_scaled : (∫ x, g₁ x ∂μ) + (∫ x, g₂ x ∂μ) ≤ (k : ℝ) * ((2 * stageErrorProb n α (t + 1)
        hα pHat (t + 1) (1 / (4 * (k : ℝ))) / α (t + 1) + 2) / (9 / 16 - δ ^ 2)) := by
      have hadd := add_le_add hg₁_scaled hg₂_scaled
      rw [show (k : ℝ) * (stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) /
            (α (t + 1) * (1 - δ)) + 1 / (α (t + 1) * (1 - δ) + (1 - α (t + 1)) * (3 / 4 + δ))) +
          (k : ℝ) * (stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) /
            (α (t + 1) * (1 + δ)) + 1 / (α (t + 1) * (1 + δ) + (1 - α (t + 1)) * (3 / 4 - δ))) =
          (k : ℝ) * ((stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) / α (t + 1)) *
            (1 / (1 - δ) + 1 / (1 + δ)) +
            (1 / (α (t + 1) * (1 - δ) + (1 - α (t + 1)) * (3 / 4 + δ)) +
              1 / (α (t + 1) * (1 + δ) + (1 - α (t + 1)) * (3 / 4 - δ)))) by
        field_simp [hα_pos.ne']; ring] at hadd
      refine hadd.trans (mul_le_mul_of_nonneg_left ?_ hk_pos.le)
      calc _ ≤ (stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) / α (t + 1)) *
              (2 / (9 / 16 - δ ^ 2)) + 2 / (9 / 16 - δ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (inv_one_sub_add_inv_one_add_le hδ)
              (div_nonneg (stageErrorProb_nonneg n α (t + 1) hα pHat (t + 1) _) hα_pos.le))
              (inv_mix_sub_add_inv_mix_add_le hα_next hδ)
        _ = _ := by ring
    refine hint_mono.trans ((mul_le_mul_of_nonneg_left hsum_scaled (by positivity)).trans_eq ?_)
    field_simp [hk_pos.ne', hα_pos.ne']; ring

/-- Explicit real-valued KL perturbation upper bound for Assouad-perturbed self-consuming laws:
for `2 ≤ k`, `α 0 = 1`, `δ ∈ [0, 1 / 4]`, `j : Fin (k / 2)`, and `v` with `v j = true`,
`klDiv (selfConsumingMeasure ... p_v) (selfConsumingMeasure ... p_{flip v j}) ≤ ...`. -/
theorem toReal_klDiv_selfConsumingMeasure_assouad_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ)
    (α : ℕ → ℝ) (t : ℕ) (hα₀ : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (j : Fin (k / 2)) (v : AssouadVertex k) (hv : v j = true) :
    let hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
    (InformationTheory.klDiv
        (selfConsumingMeasure n α t hα pHat (@assouadStdSimplex k ⟨by omega⟩ δ hδ_icc v))
        (selfConsumingMeasure n α t hα pHat
          (@assouadStdSimplex k ⟨by omega⟩ δ hδ_icc (assouadFlip v j)))).toReal ≤
      8 * δ ^ 2 * ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
          cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) /
        ((k : ℝ) * (9 / 16 - δ ^ 2)) := by
  intro hδ_icc
  have : NeZero k := ⟨by omega⟩
  have hδ_ico : δ ∈ Set.Ico (0 : ℝ) 1 := ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
  induction t with
  | zero =>
    rw [klDiv_selfConsumingMeasure_zero, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      Finset.range_one, Finset.sum_singleton, cumulErrorTerm_zero, add_zero, hα₀, one_pow, mul_one]
    exact (mul_le_mul_of_nonneg_left (toReal_klDiv_categorical_assouad_le hδ v j hv)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  | succ t ih =>
    let hα_prev : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)
    let pHat_prev : ∀ i : Fin t, StageEstimator n k i.1 := fun i ↦ pHat i.castSucc
    let pv := assouadStdSimplex δ hδ_icc v; let pw := assouadStdSimplex δ hδ_icc (assouadFlip v j)
    have htoReal :
        (InformationTheory.klDiv (selfConsumingMeasure n α (t + 1) hα pHat pv)
          (selfConsumingMeasure n α (t + 1) hα pHat pw)).toReal =
          (InformationTheory.klDiv (selfConsumingMeasure n α t hα_prev pHat_prev pv)
            (selfConsumingMeasure n α t hα_prev pHat_prev pw)).toReal +
          (n (t + 1) : ℝ) * (∫⁻ x, InformationTheory.klDiv
            (TauCeti.Probability.categoricalMeasure (mixStdSimplex pv (pHat (Fin.last t) x)
              (α (t + 1)) (hα (t + 1) (Nat.succ_pos t) le_rfl)))
            (TauCeti.Probability.categoricalMeasure (mixStdSimplex pw (pHat (Fin.last t) x)
              (α (t + 1)) (hα (t + 1) (Nat.succ_pos t) le_rfl)))
            ∂selfConsumingMeasure n α t hα_prev pHat_prev pv).toReal := by
      rw [klDiv_selfConsumingMeasure_succ]
      exact (ENNReal.toReal_add (klDiv_selfConsumingMeasure_assouad_ne_top n α t hα_prev pHat_prev
        hδ_ico v (assouadFlip v j)) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n (t + 1)))
        (lintegral_klDiv_mixStdSimplex_ne_top n (α (t + 1)) (hα (t + 1) (Nat.succ_pos t) le_rfl)
          (pHat (Fin.last t)) hδ_ico v (assouadFlip v j)
          (selfConsumingMeasure n α t hα_prev pHat_prev pv)))).trans
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl)
    have hcumul_succ : cumulErrorTerm n α (t + 1) hα pHat (1 / (4 * (k : ℝ))) =
        cumulErrorTerm n α t hα_prev pHat_prev (1 / (4 * (k : ℝ))) + (n (t + 1) : ℝ) * α (t + 1) *
          stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ))) := by
      rw [cumulErrorTerm_def, cumulErrorTerm_def, Finset.sum_range_succ]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ congrArg (fun z ↦ (n i : ℝ) * α i * z)
        (stageErrorProb_prefix_eq n α (Nat.le_succ t) hα pHat
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (1 / (4 * (k : ℝ)))).symm
    calc (InformationTheory.klDiv (selfConsumingMeasure n α (t + 1) hα pHat pv)
          (selfConsumingMeasure n α (t + 1) hα pHat pw)).toReal = _ := htoReal
      _ ≤ 8 * δ ^ 2 * ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
            cumulErrorTerm n α t hα_prev pHat_prev (1 / (4 * (k : ℝ)))) /
            ((k : ℝ) * (9 / 16 - δ ^ 2)) + (n (t + 1) : ℝ) * (8 * δ ^ 2 * (α (t + 1) ^ 2 +
            α (t + 1) * stageErrorProb n α (t + 1) hα pHat (t + 1) (1 / (4 * (k : ℝ)))) /
            ((k : ℝ) * (9 / 16 - δ ^ 2))) :=
          add_le_add (ih hα_prev pHat_prev) (mul_le_mul_of_nonneg_left
            (toReal_lintegral_klDiv_mixStdSimplex_assouad_le n α hα pHat hδ j v hv)
            (Nat.cast_nonneg _))
      _ = _ := by
          rw [hcumul_succ, Finset.sum_range_succ (f := fun i ↦ (n i : ℝ) * α i ^ 2) (t + 1)]; ring

/-- Extended-nonnegative-real KL perturbation upper bound for Assouad-perturbed self-consuming
laws (Appendix A, line 491). -/
theorem klDiv_selfConsumingMeasure_assouad_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ)
    (t : ℕ) (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (j : Fin (k / 2)) (v : AssouadVertex k) (hv : v j = true) :
    let hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
    InformationTheory.klDiv
        (selfConsumingMeasure n α t hα pHat (@assouadStdSimplex k ⟨by omega⟩ δ hδ_icc v))
        (selfConsumingMeasure n α t hα pHat
          (@assouadStdSimplex k ⟨by omega⟩ δ hδ_icc (assouadFlip v j))) ≤
      ENNReal.ofReal (8 * δ ^ 2 * ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) / ((k : ℝ) * (9 / 16 - δ ^ 2))) := by
  intro hδ_icc; have : NeZero k := ⟨by omega⟩
  rw [← ENNReal.ofReal_toReal (klDiv_selfConsumingMeasure_assouad_ne_top n α t hα pHat
    ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩ v (assouadFlip v j))]
  exact ENNReal.ofReal_le_ofReal
    (toReal_klDiv_selfConsumingMeasure_assouad_le hk n α t hα₀ hα pHat hδ j v hv)

/-! ### 4. Theorem 1 and `k = 1` Sharpness Disproofs -/

/-- Theorem 1 for $\ell_2^2$ minimax risk: for `2 ≤ k`, `α 0 = 1`,
and `(k : ℝ) / 4 ≤ ∑ i ≤ t, n i * α i ^ 2 + cumulErrorTerm n α t hα pHat (1 / (4 * k))`,
`(1 / 512) / (∑ i ≤ t, n i * α i ^ 2 + cumulErrorTerm n α t hα pHat (1 / (4 * k))) ≤
minimaxL2SqRisk n α t hα pHat`. -/
theorem minimaxL2SqRisk_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (hthresh : (k : ℝ) / 4 ≤
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) :
    (1 / 512 : ℝ) / ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) ≤ minimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  rw [minimaxL2SqRisk_def, minimaxRisk_def]; refine le_ciInf fun est ↦ ?_; rw [worstCaseRisk_def]
  exact iSup_integral_l2SqLoss_ge_of_klDiv_le hk (selfConsumingMeasure n α t hα pHat) hthresh
    (fun j v hv ↦ klDiv_selfConsumingMeasure_assouad_le hk n α t hα₀ hα pHat
      (assouadDelta_mem_Icc_quarter hk hthresh) j v hv) (measurable_of_finite est)

/-- Theorem 1 for $\ell_1$ minimax risk: for `2 ≤ k`, `α 0 = 1`,
and `(k : ℝ) / 4 ≤ ∑ i ≤ t, n i * α i ^ 2 + cumulErrorTerm n α t hα pHat (1 / (4 * k))`,
`√((k / 4096) / (∑ i ≤ t, n i * α i ^ 2 + cumulErrorTerm n α t hα pHat (1 / (4 * k)))) ≤
minimaxL1Risk n α t hα pHat`. -/
theorem minimaxL1Risk_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (hthresh : (k : ℝ) / 4 ≤
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) :
    Real.sqrt (((k : ℝ) / 4096) / ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))))) ≤ minimaxL1Risk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  rw [minimaxL1Risk_def, minimaxRisk_def]; refine le_ciInf fun est ↦ ?_; rw [worstCaseRisk_def]
  exact iSup_integral_l1Loss_ge_of_klDiv_le hk (selfConsumingMeasure n α t hα pHat) hthresh
    (fun j v hv ↦ klDiv_selfConsumingMeasure_assouad_le hk n α t hα₀ hα pHat
      (assouadDelta_mem_Icc_quarter hk hthresh) j v hv) (measurable_of_finite est)

/-- Complementary constant-order $\ell_2^2$ minimax lower bound when `2 ≤ k`, `α 0 = 1`, and the
effective sample size plus cumulative error term is at most `k / 4`:
`1 / (128 * k) ≤ minimaxL2SqRisk n α t hα pHat`. -/
theorem minimaxL2SqRisk_ge_of_le_quarter {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1)
    (hle : (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
      cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ≤ (k : ℝ) / 4) :
    1 / (128 * (k : ℝ)) ≤ minimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  rw [minimaxL2SqRisk_def, minimaxRisk_def]; refine le_ciInf fun est ↦ ?_; rw [worstCaseRisk_def]
  exact iSup_integral_l2SqLoss_ge_of_klDiv_le_quarter hk (selfConsumingMeasure n α t hα pHat) hle
    (fun j v hv ↦ klDiv_selfConsumingMeasure_assouad_le hk n α t hα₀ hα pHat ⟨by norm_num, le_rfl⟩
      j v hv) (measurable_of_finite est)

/-- Sharpness of `2 ≤ k` in Theorem 1 ($\ell_2^2$ bound): at `k = 1`,
`t = 0`, `n _ = 1`, `α _ = 1`, the threshold `(k : ℝ) / 4 ≤ ∑ n_i α_i² + h_t(1/(4k))` holds
(`1 / 4 ≤ 1`), yet `(1 / 512) / (∑ n_i α_i² + h_t(1/(4k))) > minimaxL2SqRisk = 0`. -/
theorem not_minimaxL2SqRisk_ge_of_eq_one :
    ∃ (k : ℕ) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
      (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
      (pHat : ∀ i : Fin t, StageEstimator n k i.1),
      α 0 = 1 ∧ (k : ℝ) / 4 ≤ (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ∧
      ¬ ((1 / 512 : ℝ) / ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
          cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) ≤ minimaxL2SqRisk n α t hα pHat) := by
  let hα : ∀ i, 1 ≤ i → i ≤ 0 → (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  let pHat : ∀ i : Fin 0, StageEstimator (fun _ ↦ 1) 1 i.1 := fun i ↦ Fin.elim0 i
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, 0, hα, pHat, rfl,
    by simp [cumulErrorTerm_zero]; norm_num, ?_⟩
  rw [minimaxL2SqRisk_eq_zero_of_eq_one rfl (fun _ ↦ 1) (fun _ ↦ 1) 0 hα pHat]
  simp [cumulErrorTerm_zero]

/-- Sharpness of `2 ≤ k` in Theorem 1 ($\ell_1$ bound): at `k = 1`,
`t = 0`, `n _ = 1`, `α _ = 1`, the threshold `(k : ℝ) / 4 ≤ ∑ n_i α_i² + h_t(1/(4k))` holds
(`1 / 4 ≤ 1`), yet `√((k / 4096) / (∑ n_i α_i² + h_t(1/(4k)))) > minimaxL1Risk = 0`. -/
theorem not_minimaxL1Risk_ge_of_eq_one :
    ∃ (k : ℕ) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
      (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
      (pHat : ∀ i : Fin t, StageEstimator n k i.1),
      α 0 = 1 ∧ (k : ℝ) / 4 ≤ (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ∧
      ¬ (Real.sqrt (((k : ℝ) / 4096) /
          ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
            cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))))) ≤
          minimaxL1Risk n α t hα pHat) := by
  let hα : ∀ i, 1 ≤ i → i ≤ 0 → (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  let pHat : ∀ i : Fin 0, StageEstimator (fun _ ↦ 1) 1 i.1 := fun i ↦ Fin.elim0 i
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, 0, hα, pHat, rfl,
    by simp [cumulErrorTerm_zero]; norm_num, ?_⟩
  rw [minimaxL1Risk_eq_zero_of_eq_one rfl (fun _ ↦ 1) (fun _ ↦ 1) 0 hα pHat]
  simp [cumulErrorTerm_zero]

end Papers.arxiv_2501_19273
