module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09007.LocalAsymptoticNormality

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Uniform Wilks Theorem and Possibilistic Bernstein-von Mises (Display 1)

This module establishes the uniform Wilks chi-squared approximation for the likelihood-ratio
deviance and possibilistic IM contour over compact parameter sets, together with the first
possibilistic Bernstein-von Mises theorem (Display 1 of Theorem 3 in `arXiv:2507.09007v2`):

1. **Uniform Wilks chi-squared approximation**: `tendsto_unif_wilks_chiSquared_forall`,
   `tendsto_unif_wilks_chiSquared`, and `tendsto_unif_possibilisticIMContour_sub_chiSquared`,
   showing that both the sampling survival distribution of `sampleDeviance` and the contour
   `possibilisticIMContourOnTT` converge uniformly over compact `𝒯 ⊆ TT` to
   `1 - cdf (chiSquaredMeasure d)`.
2. **Possibilistic Bernstein-von Mises (Display 1)**: `possibilistic_bernstein_von_mises` and
   `possibilistic_bernstein_von_mises_sSup`, proving uniform approximation in `P_{θ₀}^{⊗ (n+1)}`
   probability of `possibilisticIMContourOnTT TT P p (n + 1) z θ` by the local Gaussian
   possibility contour centered at `θ₀ + (n + 1)⁻¹/² Δ_{θ₀}(z)` with covariance
   `(n + 1)⁻¹ (fisherInfo θ₀)⁻¹`.

## Main declarations

- `Papers.arxiv_2507_09007.possibilisticIMContourOnTT_nonneg`,
  `Papers.arxiv_2507_09007.possibilisticIMContourOnTT_le_one`
- `Papers.arxiv_2507_09007.tendsto_unif_wilks_chiSquared_forall`,
  `Papers.arxiv_2507_09007.tendsto_unif_wilks_chiSquared`,
  `Papers.arxiv_2507_09007.tendsto_unif_possibilisticIMContour_sub_chiSquared`
- `Papers.arxiv_2507_09007.possibilistic_bernstein_von_mises`,
  `Papers.arxiv_2507_09007.possibilistic_bernstein_von_mises_sSup`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 3.3.2 and Appendix C, Remark 3 (`imreview.tex:517-519, 1006-1011`):
  `tendsto_unif_wilks_chiSquared_forall`, `tendsto_unif_wilks_chiSquared`,
  `tendsto_unif_possibilisticIMContour_sub_chiSquared`.
- Theorem 3 Display 1 (`imreview.tex:523-532`):
  `possibilistic_bernstein_von_mises`, `possibilistic_bernstein_von_mises_sSup`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Contour Bounds and Uniform Wilks Chi-Squared Approximation -/

section UniformWilks

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Nonnegativity of `possibilisticIMContourOnTT`. -/
lemma possibilisticIMContourOnTT_nonneg (P : EuclideanSpace ℝ (Fin d) → Measure Z)
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ possibilisticIMContourOnTT TT P p n z θ := by
  by_cases hθ : θ ∈ TT
  · rw [possibilisticIMContourOnTT_of_mem P p n z hθ, possibilisticIMContour_def]
    exact measureReal_nonneg
  · rw [possibilisticIMContourOnTT_of_notMem P p n z hθ]

/-- Upper bound `≤ 1` for `possibilisticIMContourOnTT` under `IsRegularIIDModel`. -/
lemma possibilisticIMContourOnTT_le_one
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (n : ℕ) (z : Fin n → Z)
    (θ : EuclideanSpace ℝ (Fin d)) :
    possibilisticIMContourOnTT TT P p n z θ ≤ 1 := by
  by_cases hθ : θ ∈ TT
  · let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ hθ
    rw [possibilisticIMContourOnTT_of_mem P p n z hθ, possibilisticIMContour_def]
    exact measureReal_le_one
  · rw [possibilisticIMContourOnTT_of_notMem P p n z hθ]
    exact zero_le_one

private lemma bddAbove_range_abs_surv_sub_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → ℝ) (d : ℕ) :
    BddAbove (Set.range fun t : ℝ ↦
      |ν.real {w : Ω | t ≤ f w} - (1 - cdf (chiSquaredMeasure d) t)|) := by
  refine ⟨ν.real univ + 2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : |ν.real {w : Ω | t ≤ f w}| ≤ ν.real univ := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  have h2 : |1 - cdf (chiSquaredMeasure d) t| ≤ 2 := by
    refine abs_le.mpr ⟨by linarith [cdf_le_one (chiSquaredMeasure d) t],
      by linarith [cdf_nonneg (chiSquaredMeasure d) t]⟩
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Uniform Wilks chi-squared survival convergence** (pointwise `eventually` form): over any
compact subset `𝒯 ⊆ TT`, the sampling tail probability of `sampleDeviance` converges uniformly
in `θ ∈ 𝒯` and `t : ℝ` to `1 - cdf (chiSquaredMeasure d) t`. -/
theorem tendsto_unif_wilks_chiSquared_forall
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {𝒯 : Set (EuclideanSpace ℝ (Fin d))} (h𝒯_comp : IsCompact 𝒯) (h𝒯_sub : 𝒯 ⊆ TT)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ ∈ 𝒯, ∀ t : ℝ,
      |(iidLaw P (n + 1) θ).real {w : Fin (n + 1) → Z | t ≤ sampleDeviance TT p (n + 1) w θ} -
        (1 - cdf (chiSquaredMeasure d) t)| < ε := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ θ ∈ 𝒯, ∃ t : ℝ,
      ε ≤ |(iidLaw P (n + 1) θ).real
          {w : Fin (n + 1) → Z | t ≤ sampleDeviance TT p (n + 1) w θ} -
        (1 - cdf (chiSquaredMeasure d) t)| :=
    hnot.mono fun n hn ↦ by push Not at hn; exact hn
  obtain ⟨m, hm_mono, hm_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose θ_seq hθ_mem t_seq ht_ge using hm_prop
  obtain ⟨θ_star, hθ_star_mem, φ, hφ_mono, hφ_lim⟩ := h𝒯_comp.isSeqCompact hθ_mem
  let r₀ := (hreg.local_score_and_concavity θ_star (h𝒯_sub hθ_star_mem)).choose
  have hr₀_pos : 0 < r₀ :=
    (hreg.local_score_and_concavity θ_star (h𝒯_sub hθ_star_mem)).choose_spec.1
  have hball : Metric.closedBall θ_star r₀ ⊆ TT :=
    (hreg.local_score_and_concavity θ_star (h𝒯_sub hθ_star_mem)).choose_spec.2.1
  obtain ⟨J₀, hJ₀⟩ :=
    eventually_atTop.mp (hφ_lim.eventually (Metric.ball_mem_nhds θ_star (half_pos hr₀_pos)))
  let m' : ℕ → ℕ := fun j ↦ m (φ (j + J₀))
  let θ' : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ θ_seq (φ (j + J₀))
  let t' : ℕ → ℝ := fun j ↦ t_seq (φ (j + J₀))
  have hm'_lim : Tendsto m' atTop atTop :=
    hm_mono.tendsto_atTop.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat J₀))
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall θ_star (r₀ / 2)
  have hK_comp : IsCompact K := isCompact_closedBall _ _
  have hK_ball : K ⊆ Metric.ball θ_star r₀ := fun x hx ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hr₀_pos))
  have hK_sub : K ⊆ TT := hK_ball.trans (Metric.ball_subset_closedBall.trans hball)
  have hθ'_K (j : ℕ) : θ' j ∈ K :=
    Metric.ball_subset_closedBall (hJ₀ (j + J₀) (Nat.le_add_left J₀ j))
  let _ (j : ℕ) : IsProbabilityMeasure (P (θ' j)) := hreg.isProb (θ' j) (hK_sub (hθ'_K j))
  let _ (j : ℕ) : IsProbabilityMeasure (iidLaw P (m' j + 1) (θ' j)) := inferInstance
  let U : (j : ℕ) → (Fin (m' j + 1) → Z) → EuclideanSpace ℝ (Fin d) := fun j w ↦
    ((m' j + 1 : ℝ).sqrt)⁻¹ • ((CFC.sqrt (fisherInfo (θ' j)))⁻¹).toEuclideanLin
      (∑ i : Fin (m' j + 1), score (θ' j) (w i))
  let W : (j : ℕ) → (Fin (m' j + 1) → Z) → ℝ := fun j w ↦
    ‖((CFC.sqrt (fisherInfo (θ' j)))⁻¹).toEuclideanLin
      (((m' j + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (m' j + 1), score (θ' j) (w i))‖ ^ 2
  let D : (j : ℕ) → (Fin (m' j + 1) → Z) → ℝ := fun j w ↦
    sampleDeviance TT p (m' j + 1) w (θ' j)
  have hW_eq (j : ℕ) : W j = fun w ↦ ‖U j w‖ ^ 2 := by
    ext w; dsimp only [W, U]; rw [map_smul]
  have hU_clt := tendstoInDistribution_whitened_score_subseq hreg hK_sub hK_comp hm'_lim hθ'_K
  have hW_clt : TendstoInDistribution W atTop (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (fun j ↦ iidLaw P (m' j + 1) (θ' j))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have hW_fn : W = fun j w ↦ ‖U j w‖ ^ 2 := funext hW_eq
    rw [hW_fn]
    exact hU_clt.continuous_comp (continuous_norm.pow 2)
  have hD_clt : TendstoInDistribution D atTop (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (fun j ↦ iidLaw P (m' j + 1) (θ' j))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_clt
      (fun j ↦ (measurable_sampleDeviance hreg (m' j + 1) (hK_sub (hθ'_K j))).aemeasurable)
      fun η hη ↦ ?_
    have hdev_unif := (tendsto_unif_sampleDeviance_sub_whitened_score_ball hreg
      (h𝒯_sub hθ_star_mem) hK_comp hK_ball hη).comp hm'_lim
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_) hdev_unif
    have hbdd : BddAbove ((fun θ ↦ (iidLaw P (m' j + 1) θ).real
        {w : Fin (m' j + 1) → Z | η ≤ |sampleDeviance TT p (m' j + 1) w θ -
          ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin
            (((m' j + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))‖ ^ 2|}) '' K) :=
      ⟨1, by
        rintro _ ⟨θ, hθK, rfl⟩; dsimp only
        let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
        exact measureReal_le_one⟩
    have hset_eq : {w : Fin (m' j + 1) → Z | η ≤ dist (D j w) (W j w)} =
        {w : Fin (m' j + 1) → Z | η ≤ |sampleDeviance TT p (m' j + 1) w (θ' j) -
          ‖((CFC.sqrt (fisherInfo (θ' j)))⁻¹).toEuclideanLin
            (((m' j + 1 : ℝ).sqrt)⁻¹ • ∑ i, score (θ' j) (w i))‖ ^ 2|} := by
      ext w; simp only [Set.mem_ofPred_eq, D, W, Real.dist_eq]
    rw [hset_eq]
    exact le_csSup hbdd (mem_image_of_mem _ (hθ'_K j))
  have hmap_chi :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)).map
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
        chiSquaredMeasure d := by
    have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
        mahalanobisForm (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext x; rw [mahalanobisForm_one]
    rw [h1, map_mahalanobisForm_multivariateGaussian_zero Matrix.PosDef.one, Fintype.card_fin]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  let _ : NullSingletonClass
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)).map
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)) := by
    rw [hmap_chi]; exact nullSingletonClass_chiSquaredMeasure hd_pos
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun j ↦ (measurable_sampleDeviance hreg (m' j + 1) (hK_sub (hθ'_K j))).aemeasurable)
    (continuous_norm.pow 2).measurable.aemeasurable).mp hD_clt
  have hcdf_lim : Tendsto (fun j ↦ sSup (Set.range fun t : ℝ ↦
      |(iidLaw P (m' j + 1) (θ' j)).real {w | D j w ≤ t} - cdf (chiSquaredMeasure d) t|))
      atTop (𝓝 0) := by
    refine hpolya.congr fun j ↦ ?_
    congr 2; ext t; congr 2
    have hc : cdf (chiSquaredMeasure d) t =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)).real
          {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 ≤ t} := by
      rw [← hmap_chi, Measure.cdf_map (multivariateGaussian 0 1)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        (continuous_norm.pow 2).measurable.aemeasurable]; rfl
    exact hc.symm
  obtain ⟨δ_c, hδc_pos, hδc⟩ :=
    Metric.uniformContinuous_iff.mp (uniformContinuous_one_sub_cdf_chiSquared d)
      (ε / 3) (by positivity)
  have hev := hcdf_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
  obtain ⟨j, hj⟩ := hev.exists
  have hbdd_j : BddAbove (Set.range fun s : ℝ ↦
      |(iidLaw P (m' j + 1) (θ' j)).real {w | D j w ≤ s} - cdf (chiSquaredMeasure d) s|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hm : |(iidLaw P (m' j + 1) (θ' j)).real {w | D j w ≤ s}| ≤ 1 :=
      (abs_of_nonneg (measureReal_nonneg (μ := iidLaw P (m' j + 1) (θ' j)))).trans_le
        measureReal_le_one
    have hc : |cdf (chiSquaredMeasure d) s| ≤ 1 :=
      (abs_of_nonneg (cdf_nonneg (chiSquaredMeasure d) s)).trans_le
        (cdf_le_one (chiSquaredMeasure d) s)
    exact (abs_sub _ _).trans (by linarith only [hm, hc])
  have h_pt (s : ℝ) :
      |(iidLaw P (m' j + 1) (θ' j)).real {w | D j w ≤ s} - cdf (chiSquaredMeasure d) s| <
        ε / 3 :=
    (le_csSup hbdd_j ⟨s, rfl⟩).trans_lt hj
  let t : ℝ := t' j
  have hD_meas : Measurable (D j) := measurable_sampleDeviance hreg (m' j + 1) (hK_sub (hθ'_K j))
  have hcompl : (iidLaw P (m' j + 1) (θ' j)).real {w | t ≤ D j w} =
      1 - (iidLaw P (m' j + 1) (θ' j)).real {w | D j w < t} := by
    have hset : {w : Fin (m' j + 1) → Z | t ≤ D j w} = {w | D j w < t}ᶜ := by
      ext w; simp [not_lt]
    rw [hset, measureReal_compl (measurableSet_lt hD_meas measurable_const), probReal_univ]
  have hle_t : (iidLaw P (m' j + 1) (θ' j)).real {w | D j w < t} ≤
      (iidLaw P (m' j + 1) (θ' j)).real {w | D j w ≤ t} :=
    measureReal_mono fun _ hw ↦ (Set.mem_ofPred.mp hw).le
  have hge_t : (iidLaw P (m' j + 1) (θ' j)).real {w | D j w ≤ t - δ_c / 2} ≤
      (iidLaw P (m' j + 1) (θ' j)).real {w | D j w < t} :=
    measureReal_mono fun _ hw ↦ (Set.mem_ofPred.mp hw).trans_lt (by linarith)
  have hcdf_shift :
      |(1 - cdf (chiSquaredMeasure d) (t - δ_c / 2)) - (1 - cdf (chiSquaredMeasure d) t)| <
        ε / 3 := by
    simpa only [Real.dist_eq] using hδc (by
      rw [Real.dist_eq, show (t - δ_c / 2) - t = -(δ_c / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδc_pos)]
      exact half_lt_self hδc_pos)
  have h1 := (abs_lt.mp (h_pt t)).2
  have h2 := (abs_lt.mp (h_pt (t - δ_c / 2))).1
  have h3 := abs_lt.mp hcdf_shift
  have h_lower : -(ε / 3) < (iidLaw P (m' j + 1) (θ' j)).real {w | t ≤ D j w} -
      (1 - cdf (chiSquaredMeasure d) t) := by linarith
  have h_upper : (iidLaw P (m' j + 1) (θ' j)).real {w | t ≤ D j w} -
      (1 - cdf (chiSquaredMeasure d) t) < 2 * ε / 3 := by linarith
  have hlt_eps : |(iidLaw P (m' j + 1) (θ' j)).real {w | t ≤ D j w} -
      (1 - cdf (chiSquaredMeasure d) t)| < ε :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  exact not_lt_of_ge (ht_ge (φ (j + J₀))) hlt_eps

/-- **Uniform Wilks chi-squared survival convergence** (`sSup` form): over any compact subset
`𝒯 ⊆ TT`, `sup_{θ ∈ 𝒯} sup_{t ∈ ℝ} |P_θ^{⊗(n+1)}{t ≤ D_{n+1}(W, θ)} - (1 - F_{χ²_d}(t))| → 0`.
-/
theorem tendsto_unif_wilks_chiSquared
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {𝒯 : Set (EuclideanSpace ℝ (Fin d))} (h𝒯_comp : IsCompact 𝒯) (h𝒯_sub : 𝒯 ⊆ TT) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ sSup (Set.range fun t : ℝ ↦
      |(iidLaw P (n + 1) θ).real {w : Fin (n + 1) → Z | t ≤ sampleDeviance TT p (n + 1) w θ} -
        (1 - cdf (chiSquaredMeasure d) t)|)) '' 𝒯)) atTop (𝓝 0) := by
  rcases 𝒯.eq_empty_or_nonempty with rfl | h𝒯_ne
  · simp_rw [Set.image_empty, Real.sSup_empty]; exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_unif_wilks_chiSquared_forall hreg h𝒯_comp h𝒯_sub (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ sSup ((fun θ ↦ sSup (Set.range fun t : ℝ ↦
      |(iidLaw P (n + 1) θ).real {w : Fin (n + 1) → Z | t ≤ sampleDeviance TT p (n + 1) w θ} -
        (1 - cdf (chiSquaredMeasure d) t)|)) '' 𝒯) := by
    obtain ⟨θ₀, hθ₀⟩ := h𝒯_ne
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ (h𝒯_sub hθ₀)
    have hbdd_θ : BddAbove ((fun θ ↦ sSup (Set.range fun t : ℝ ↦
        |(iidLaw P (n + 1) θ).real {w | t ≤ sampleDeviance TT p (n + 1) w θ} -
          (1 - cdf (chiSquaredMeasure d) t)|)) '' 𝒯) := by
      refine ⟨3, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (h𝒯_sub hθ)
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      have h_nn : 0 ≤ 1 - cdf (chiSquaredMeasure d) t := sub_nonneg.mpr (cdf_le_one _ _)
      have h_le : 1 - cdf (chiSquaredMeasure d) t ≤ 1 := sub_le_self 1 (cdf_nonneg _ _)
      exact ((abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
        ((abs_of_nonneg h_nn).trans_le h_le))).trans (by norm_num)
    have h0 : 0 ≤ sSup (Set.range fun t : ℝ ↦ |(iidLaw P (n + 1) θ₀).real
        {w | t ≤ sampleDeviance TT p (n + 1) w θ₀} - (1 - cdf (chiSquaredMeasure d) t)|) :=
      le_trans (abs_nonneg _)
        (le_csSup (bddAbove_range_abs_surv_sub_chiSquared (iidLaw P (n + 1) θ₀)
          (fun w ↦ sampleDeviance TT p (n + 1) w θ₀) d) ⟨0, rfl⟩)
    exact h0.trans (le_csSup hbdd_θ (mem_image_of_mem _ hθ₀))
  have hle : sSup ((fun θ ↦ sSup (Set.range fun t : ℝ ↦
      |(iidLaw P (n + 1) θ).real {w : Fin (n + 1) → Z | t ≤ sampleDeviance TT p (n + 1) w θ} -
        (1 - cdf (chiSquaredMeasure d) t)|)) '' 𝒯) ≤ ε / 2 := by
    refine csSup_le (h𝒯_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact (hN n hn θ hθ t).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt (half_lt_self hε)

/-- **Deterministic uniform Wilks contour approximation**: over any compact subset `𝒯 ⊆ TT`,
`possibilisticIMContourOnTT TT P p (n + 1) z θ` is eventually within `ε` of
`1 - cdf (chiSquaredMeasure d) (sampleDeviance TT p (n + 1) z θ)` uniformly over ALL samples
`z : Fin (n + 1) → Z` and all `θ ∈ 𝒯`. -/
theorem tendsto_unif_possibilisticIMContour_sub_chiSquared
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {𝒯 : Set (EuclideanSpace ℝ (Fin d))} (h𝒯_comp : IsCompact 𝒯) (h𝒯_sub : 𝒯 ⊆ TT)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Fin (n + 1) → Z, ∀ θ ∈ 𝒯,
      |possibilisticIMContourOnTT TT P p (n + 1) z θ -
        (1 - cdf (chiSquaredMeasure d) (sampleDeviance TT p (n + 1) z θ))| < ε := by
  filter_upwards [tendsto_unif_wilks_chiSquared_forall hreg h𝒯_comp h𝒯_sub hε] with n hn z θ hθ
  rw [possibilisticIMContourOnTT_of_mem P p (n + 1) z (h𝒯_sub hθ),
    possibilisticIMContour_eq_measureReal_sampleDeviance_ge hreg (n + 1) z ⟨θ, h𝒯_sub hθ⟩]
  exact hn θ hθ (sampleDeviance TT p (n + 1) z θ)

end UniformWilks

/-! ### 2. Possibilistic Bernstein-von Mises Theorem (Display 1) -/

section PossibilisticBvMDisplay1

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private lemma gaussianIMContour_local_inv_eq [NeZero d]
    {I₀ : Matrix (Fin d) (Fin d) ℝ} (hI : I₀.PosDef) (n : ℕ)
    (θ₀ Δ θ : EuclideanSpace ℝ (Fin d)) :
    gaussianIMContour (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ) (((n + 1 : ℝ)⁻¹) • I₀⁻¹) θ =
      1 - cdf (chiSquaredMeasure d)
        ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
          I₀.toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫ := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcov_pos : (((n + 1 : ℝ)⁻¹) • I₀⁻¹).PosDef := hI.inv.smul (inv_pos.mpr hn_pos)
  rw [gaussianIMContour_eq_one_sub_cdf_chiSquared _ hcov_pos]
  congr 2
  have hu : IsUnit I₀.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hinv_eq : (((n + 1 : ℝ)⁻¹) • I₀⁻¹)⁻¹ = (n + 1 : ℝ) • I₀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
      Matrix.nonsing_inv_mul _ hu]
  have hsmul_lin (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
      (c • I₀).toEuclideanLin v = c • I₀.toEuclideanLin v :=
    PiLp.ext fun a ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hn_sqrt_ne : (n + 1 : ℝ).sqrt ≠ 0 := by positivity
  have hvec : θ - (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ) =
      ((n + 1 : ℝ).sqrt)⁻¹ • ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn_sqrt_ne, one_smul]; abel
  rw [mahalanobisForm_def, hinv_eq, hsmul_lin, hvec, map_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right]
  have hcoef : ((n + 1 : ℝ).sqrt)⁻¹ * (n + 1 : ℝ) * ((n + 1 : ℝ).sqrt)⁻¹ = 1 := by
    have hsq : (n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt = (n + 1 : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc ((n + 1 : ℝ).sqrt)⁻¹ * (n + 1 : ℝ) * ((n + 1 : ℝ).sqrt)⁻¹
        = (n + 1 : ℝ) * (((n + 1 : ℝ).sqrt)⁻¹ * ((n + 1 : ℝ).sqrt)⁻¹) := by ring
      _ = ((n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt) *
            ((n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt)⁻¹ := by rw [mul_inv, hsq]
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero hn_sqrt_ne hn_sqrt_ne)
  rw [← mul_assoc, ← mul_assoc, hcoef, one_mul]

/-- **Possibilistic Bernstein-von Mises Theorem (Display 1 of Theorem 3, `arXiv:2507.09007v2`)**:
under `IsRegularIIDModel`, for `θ₀ ∈ TT` and any compact subset `𝒯 ⊆ TT`, the possibilistic IM
contour `possibilisticIMContourOnTT TT P p (n + 1) z θ` converges in `iidLaw P (n + 1) θ₀`
probability uniformly over `θ ∈ 𝒯` to the local Gaussian possibility contour centered at
`θ₀ + (n + 1)⁻¹/² Δ_{θ₀}(z)` with covariance `(n + 1)⁻¹ (fisherInfo θ₀)⁻¹`. -/
theorem possibilistic_bernstein_von_mises
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {𝒯 : Set (EuclideanSpace ℝ (Fin d))} (h𝒯_comp : IsCompact 𝒯) (h𝒯_sub : 𝒯 ⊆ TT)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ∃ θ ∈ 𝒯,
        ε ≤ |possibilisticIMContourOnTT TT P p (n + 1) z θ -
          gaussianIMContour
            (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
            (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  have hI₀ : (fisherInfo θ₀).PosDef := hreg.posDef_fisherInfo θ₀ hθ₀
  obtain ⟨c₀, hc₀_pos, _, _, hquad⟩ := exists_fisherInfo_quad_bounds hreg
    (singleton_subset_iff.mpr hθ₀) isCompact_singleton
  obtain ⟨r, hr_pos, hball, _, κ, _, _, c_κ, C_κ, _, _, hκ_meas, hc_κ, _, _, hκ_int, _, _, hconc⟩ :=
    hreg.local_score_and_concavity θ₀ hθ₀
  let δ₀ : ℝ := r / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hr_pos
  obtain ⟨δ_cdf, hδcdf_pos, hδcdf⟩ :=
    Metric.uniformContinuous_iff.mp (uniformContinuous_one_sub_cdf_chiSquared d)
      (ε / 3) (by positivity)
  obtain ⟨T_tail, hT_tail⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (chiSquaredMeasure d)).eventually
      (lt_mem_nhds (by linarith : 1 - ε / 4 < 1)))
  let T_pos : ℝ := max T_tail 1
  have hT_pos : ∀ t : ℝ, T_pos ≤ t → 0 ≤ 1 - cdf (chiSquaredMeasure d) t ∧
      1 - cdf (chiSquaredMeasure d) t < ε / 4 := fun t ht ↦ by
    refine ⟨sub_nonneg.mpr (cdf_le_one _ _), ?_⟩
    have hlt := hT_tail t (le_trans (le_max_left _ _) ht)
    linarith
  obtain ⟨η_out, hη_out_pos, hwald⟩ := tendsto_unif_wald_outer_separation hreg
    (singleton_subset_iff.mpr hθ₀) isCompact_singleton (singleton_nonempty θ₀) hδ₀_pos
  simp only [image_singleton, csSup_singleton] at hwald
  obtain ⟨C_sc, _, hsc⟩ := measureReal_iid_norm_score_sum_ge_le hreg
    (singleton_subset_iff.mpr hθ₀) isCompact_singleton
  obtain ⟨C_eff, _, heff⟩ := measureReal_iid_norm_efficientScoreSeq_ge_le hreg
    (singleton_subset_iff.mpr hθ₀) isCompact_singleton
  rw [Metric.tendsto_atTop]; intro δ_prob hδ_prob
  let M_U : ℝ := Real.sqrt (7 * C_sc / δ_prob) + 1
  have hMU_pos : 0 < M_U := by positivity
  let M_Δ : ℝ := Real.sqrt (7 * C_eff / δ_prob) + 1
  have hMΔ_pos : 0 < M_Δ := by positivity
  have hU_lt : C_sc / M_U ^ 2 < δ_prob / 6 := by
    have hsq : 7 * C_sc / δ_prob < M_U ^ 2 := by
      have hs0 : Real.sqrt (7 * C_sc / δ_prob) ^ 2 = 7 * C_sc / δ_prob :=
        Real.sq_sqrt (by positivity)
      dsimp [M_U]; nlinarith [Real.sqrt_nonneg (7 * C_sc / δ_prob)]
    rcases eq_or_lt_of_le (show 0 ≤ C_sc by positivity) with h0 | hpos
    · rw [← h0, zero_div]; positivity
    · calc C_sc / M_U ^ 2 ≤ C_sc / (7 * C_sc / δ_prob) :=
            div_le_div_of_nonneg_left hpos.le (by positivity) hsq.le
        _ < δ_prob / 6 := by
            rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hpos hδ_prob]
  have hΔ_lt : C_eff / M_Δ ^ 2 < δ_prob / 6 := by
    have hsq : 7 * C_eff / δ_prob < M_Δ ^ 2 := by
      have hs0 : Real.sqrt (7 * C_eff / δ_prob) ^ 2 = 7 * C_eff / δ_prob :=
        Real.sq_sqrt (by positivity)
      dsimp [M_Δ]; nlinarith [Real.sqrt_nonneg (7 * C_eff / δ_prob)]
    rcases eq_or_lt_of_le (show 0 ≤ C_eff by positivity) with h0 | hpos
    · rw [← h0, zero_div]; positivity
    · calc C_eff / M_Δ ^ 2 ≤ C_eff / (7 * C_eff / δ_prob) :=
            div_le_div_of_nonneg_left hpos.le (by positivity) hsq.le
        _ < δ_prob / 6 := by
            rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hpos hδ_prob]
  let R : ℝ := max (max (8 * M_U / c_κ + 1) (Real.sqrt (4 * T_pos / c_κ) + 1))
    (M_Δ + Real.sqrt (T_pos / c₀) + 1)
  have hR_pos : 0 < R := by positivity
  have hR_ge1 : 8 * M_U / c_κ + 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge2 : Real.sqrt (4 * T_pos / c_κ) + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_ge3 : M_Δ + Real.sqrt (T_pos / c₀) + 1 ≤ R := le_max_right _ _
  have hwilks_ev := tendsto_unif_possibilisticIMContour_sub_chiSquared hreg
    h𝒯_comp h𝒯_sub (ε := ε / 3) (by positivity)
  have hshift_ev := (tendsto_prob_sampleDeviance_local_shift hreg hθ₀ (R := R) hδcdf_pos).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 6))
  have hwald_ev := hwald.eventually (gt_mem_nhds (by positivity : 0 < δ_prob / 6))
  have hkap_ev : ∀ᶠ n : ℕ in atTop,
      (iidLaw P (n + 1) θ₀).real
        {z | c_κ / 2 ≤ |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), κ (z i) - ∫ x, κ x ∂(P θ₀)|} <
        δ_prob / 6 := by
    have hθ₀_cb : θ₀ ∈ Metric.closedBall θ₀ r := Metric.mem_closedBall_self hr_pos.le
    have hlim : Tendsto (fun n : ℕ ↦
        max C_κ 0 / ((n + 1 : ℝ) * (c_κ / 2) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have h1 : (fun n : ℕ ↦ max C_κ 0 / ((n + 1 : ℝ) * (c_κ / 2) ^ 2)) =
          fun n : ℕ ↦ (max C_κ 0 * ((c_κ / 2) ^ 2)⁻¹) * (n + 1 : ℝ)⁻¹ := by
        ext n; rw [div_eq_mul_inv, mul_inv]; ring
      rw [h1]
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := max C_κ 0 * ((c_κ / 2) ^ 2)⁻¹)).mul h0
    refine (hlim.eventually (gt_mem_nhds (by positivity : 0 < δ_prob / 6))).mono fun n hn ↦ ?_
    rw [iidLaw_def]
    exact (measureReal_iid_avg_sub_integral_ge_le hκ_meas (hκ_int θ₀ hθ₀_cb).1
      (hκ_int θ₀ hθ₀_cb).2.2 n (half_pos hc_κ)).trans_lt hn
  have hT_out_ev : ∀ᶠ n : ℕ in atTop, T_pos ≤ 2 * η_out * (n + 1 : ℝ) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * η_out * (n + 1 : ℝ)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity)
    exact hlim.eventually (eventually_ge_atTop T_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hwilks_ev.and (hshift_ev.and (hwald_ev.and (hkap_ev.and hT_out_ev))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hwilks_n, hshift_n, hwald_n, hkap_n, hT_out_n⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E_shift : Set (Fin (n + 1) → Z) :=
    {z | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      δ_cdf ≤ |sampleDeviance TT p (n + 1) z (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • u) -
        ⟪u - efficientScoreSeq score fisherInfo (n + 1) θ₀ z,
          (fisherInfo θ₀).toEuclideanLin
            (u - efficientScoreSeq score fisherInfo (n + 1) θ₀ z)⟫|}
  let E_wald : Set (Fin (n + 1) → Z) :=
    {z | ∃ ϑ ∈ TT, δ₀ ≤ ‖ϑ - θ₀‖ ∧
      -η_out * (n + 1 : ℝ) ≤ sampleLogLik p (n + 1) ϑ z - sampleLogLik p (n + 1) θ₀ z}
  let E_kap : Set (Fin (n + 1) → Z) :=
    {z | c_κ / 2 ≤ |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), κ (z i) - ∫ x, κ x ∂(P θ₀)|}
  let E_U : Set (Fin (n + 1) → Z) :=
    {z | M_U ≤ ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ₀ (z i)‖}
  let E_Δ : Set (Fin (n + 1) → Z) :=
    {z | M_Δ ≤ ‖efficientScoreSeq score fisherInfo (n + 1) θ₀ z‖}
  have hsub : {z : Fin (n + 1) → Z | ∃ θ ∈ 𝒯,
      ε ≤ |possibilisticIMContourOnTT TT P p (n + 1) z θ -
        gaussianIMContour
          (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
          (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ|} ⊆
      E_shift ∪ E_wald ∪ E_kap ∪ E_U ∪ E_Δ := by
    rintro z ⟨θ, hθ𝒯, hge⟩
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hz_shift, hz_wald⟩, hz_kap⟩, hz_U⟩, hz_Δ⟩ := hnot
    dsimp only [E_shift, E_wald, E_kap, Set.mem_ofPred_eq] at hz_shift hz_wald hz_kap
    dsimp only [E_U, E_Δ, Set.mem_ofPred_eq] at hz_U hz_Δ
    push Not at hz_shift hz_wald hz_kap hz_U hz_Δ
    let Δ := efficientScoreSeq score fisherInfo (n + 1) θ₀ z
    have hγ_eq : gaussianIMContour (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ)
        (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ =
        1 - cdf (chiSquaredMeasure d)
          ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
            (fisherInfo θ₀).toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫ :=
      gaussianIMContour_local_inv_eq hI₀ n θ₀ Δ θ
    have hπ_chi := hwilks_n z θ hθ𝒯
    have hπ_nn : 0 ≤ possibilisticIMContourOnTT TT P p (n + 1) z θ :=
      possibilisticIMContourOnTT_nonneg P p (n + 1) z θ
    have hdev_ge (hll : sampleLogLik p (n + 1) θ z - sampleLogLik p (n + 1) θ₀ z ≤ -T_pos / 2) :
        T_pos ≤ sampleDeviance TT p (n + 1) z θ := by
      have hsup_ge : sampleLogLik p (n + 1) θ₀ z ≤
          sSup ((fun ϑ ↦ sampleLogLik p (n + 1) ϑ z) '' TT) :=
        le_csSup (bddAbove_sampleLogLik_on_paramSet hreg ⟨θ₀, hθ₀⟩ (n + 1) z)
          (mem_image_of_mem _ hθ₀)
      rw [sampleDeviance_def]
      linarith
    by_cases hdist_R : R / (n + 1 : ℝ).sqrt ≤ ‖θ - θ₀‖
    · have hdev_large : T_pos ≤ sampleDeviance TT p (n + 1) z θ := by
        by_cases hdist_δ₀ : δ₀ ≤ ‖θ - θ₀‖
        · have hll := hz_wald θ (h𝒯_sub hθ𝒯) hdist_δ₀
          refine hdev_ge ?_
          linarith
        · push Not at hdist_δ₀
          have hθ_cb : θ ∈ Metric.closedBall θ₀ r := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact hdist_δ₀.le.trans (by dsimp [δ₀]; linarith)
          have hθ₀_cb : θ₀ ∈ Metric.closedBall θ₀ r := Metric.mem_closedBall_self hr_pos.le
          have hlog_pt (i : Fin (n + 1)) : Real.log (p θ (z i)) - Real.log (p θ₀ (z i)) ≤
              ⟪θ - θ₀, score θ₀ (z i)⟫ - (1 / 2) * κ (z i) * ‖θ - θ₀‖ ^ 2 := by
            linarith [hconc (z i) θ₀ hθ₀_cb θ hθ_cb]
          have hsum_ll : sampleLogLik p (n + 1) θ z - sampleLogLik p (n + 1) θ₀ z ≤
              ⟪θ - θ₀, ∑ i : Fin (n + 1), score θ₀ (z i)⟫ -
                (1 / 2) * (∑ i : Fin (n + 1), κ (z i)) * ‖θ - θ₀‖ ^ 2 := by
            rw [sampleLogLik_def, sampleLogLik_def, ← Finset.sum_sub_distrib]
            refine (Finset.sum_le_sum fun i _ ↦ hlog_pt i).trans_eq ?_
            rw [Finset.sum_sub_distrib, ← inner_sum]
            congr 1
            have h1 : (∑ i : Fin (n + 1), (1 / 2) * κ (z i) * ‖θ - θ₀‖ ^ 2) =
                (∑ i : Fin (n + 1), (1 / 2) * κ (z i)) * ‖θ - θ₀‖ ^ 2 := by
              rw [Finset.sum_mul]
            rw [h1, ← Finset.mul_sum]
          have hkap_lo : (n + 1 : ℝ) * (c_κ / 2) ≤ ∑ i : Fin (n + 1), κ (z i) := by
            have h1 := (abs_lt.mp hz_kap).1
            have h2 := (hκ_int θ₀ hθ₀_cb).2.1
            have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
            have havg : c_κ / 2 ≤ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), κ (z i) := by
              linarith only [h1, h2]
            calc (n + 1 : ℝ) * (c_κ / 2)
                ≤ (n + 1 : ℝ) * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), κ (z i)) :=
                  mul_le_mul_of_nonneg_left havg hn_pos.le
              _ = ∑ i : Fin (n + 1), κ (z i) := by field_simp [hn_pos.ne']
          have hscore_norm : ‖∑ i : Fin (n + 1), score θ₀ (z i)‖ ≤
              (n + 1 : ℝ).sqrt * M_U := by
            have hn_sqrt_pos : 0 < (n + 1 : ℝ).sqrt := by positivity
            have h1 : ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ₀ (z i)‖ =
                ((n + 1 : ℝ).sqrt)⁻¹ * ‖∑ i : Fin (n + 1), score θ₀ (z i)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_sqrt_pos]
            rw [h1] at hz_U
            calc ‖∑ i : Fin (n + 1), score θ₀ (z i)‖
                = (n + 1 : ℝ).sqrt * (((n + 1 : ℝ).sqrt)⁻¹ *
                    ‖∑ i : Fin (n + 1), score θ₀ (z i)‖) := by field_simp [hn_sqrt_pos.ne']
              _ ≤ (n + 1 : ℝ).sqrt * M_U :=
                  mul_le_mul_of_nonneg_left hz_U.le hn_sqrt_pos.le
          let x : ℝ := (n + 1 : ℝ).sqrt * ‖θ - θ₀‖
          have hx_ge : R ≤ x := by
            have hn_sqrt_pos : 0 < (n + 1 : ℝ).sqrt := by positivity
            calc R = (n + 1 : ℝ).sqrt * (R / (n + 1 : ℝ).sqrt) := by
                  field_simp [hn_sqrt_pos.ne']
              _ ≤ x := mul_le_mul_of_nonneg_left hdist_R hn_sqrt_pos.le
          have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hx_ge
          have hlin_ub : ⟪θ - θ₀, ∑ i : Fin (n + 1), score θ₀ (z i)⟫ ≤ M_U * x := by
            calc ⟪θ - θ₀, ∑ i : Fin (n + 1), score θ₀ (z i)⟫
                ≤ ‖θ - θ₀‖ * ‖∑ i : Fin (n + 1), score θ₀ (z i)‖ :=
                  real_inner_le_norm _ _
              _ ≤ ‖θ - θ₀‖ * ((n + 1 : ℝ).sqrt * M_U) :=
                  mul_le_mul_of_nonneg_left hscore_norm (norm_nonneg _)
              _ = M_U * x := by dsimp [x]; ring
          have hquad_lb : (c_κ / 4) * x ^ 2 ≤
              (1 / 2) * (∑ i : Fin (n + 1), κ (z i)) * ‖θ - θ₀‖ ^ 2 := by
            have hsq : (n + 1 : ℝ) * ‖θ - θ₀‖ ^ 2 = x ^ 2 := by
              dsimp [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]
            calc (c_κ / 4) * x ^ 2
                = (1 / 2) * ((n + 1 : ℝ) * (c_κ / 2)) * ‖θ - θ₀‖ ^ 2 := by
                  rw [← hsq]; ring
              _ ≤ (1 / 2) * (∑ i : Fin (n + 1), κ (z i)) * ‖θ - θ₀‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hkap_lo (by norm_num)) (sq_nonneg _)
          have hmux : M_U * x ≤ (c_κ / 8) * x ^ 2 := by
            have hcx : 8 * M_U ≤ c_κ * x := by
              have h1 : 8 * M_U / c_κ ≤ x := by linarith only [hR_ge1, hx_ge]
              calc 8 * M_U = c_κ * (8 * M_U / c_κ) := by field_simp [hc_κ.ne']
                _ ≤ c_κ * x := mul_le_mul_of_nonneg_left h1 hc_κ.le
            calc M_U * x = ((8 * M_U) * x) / 8 := by ring
              _ ≤ ((c_κ * x) * x) / 8 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcx hx_pos.le)
                    (by norm_num)
              _ = (c_κ / 8) * x ^ 2 := by ring
          have hR_sq : 4 * T_pos / c_κ ≤ x ^ 2 := by
            have h1 : Real.sqrt (4 * T_pos / c_κ) ≤ x := by linarith only [hR_ge2, hx_ge]
            calc 4 * T_pos / c_κ = (Real.sqrt (4 * T_pos / c_κ)) ^ 2 :=
                  (Real.sq_sqrt (by positivity)).symm
              _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          have hcx_ge : T_pos / 2 ≤ (c_κ / 8) * x ^ 2 := by
            calc T_pos / 2 = (c_κ / 8) * (4 * T_pos / c_κ) := by field_simp [hc_κ.ne']; ring
              _ ≤ (c_κ / 8) * x ^ 2 := mul_le_mul_of_nonneg_left hR_sq (by positivity)
          exact hdev_ge (by linarith only [hsum_ll, hlin_ub, hquad_lb, hmux, hcx_ge])
      have hπ_tail := hT_pos (sampleDeviance TT p (n + 1) z θ) hdev_large
      have hdiff_norm : Real.sqrt (T_pos / c₀) ≤ ‖(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ‖ := by
        have hn_sqrt_pos : 0 < (n + 1 : ℝ).sqrt := by positivity
        have hsmul : R ≤ ‖(n + 1 : ℝ).sqrt • (θ - θ₀)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_sqrt_pos]
          calc R = (n + 1 : ℝ).sqrt * (R / (n + 1 : ℝ).sqrt) := by field_simp [hn_sqrt_pos.ne']
            _ ≤ (n + 1 : ℝ).sqrt * ‖θ - θ₀‖ := mul_le_mul_of_nonneg_left hdist_R hn_sqrt_pos.le
        have hsub_ge : ‖(n + 1 : ℝ).sqrt • (θ - θ₀)‖ - ‖Δ‖ ≤
            ‖(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ‖ :=
          norm_sub_norm_le ((n + 1 : ℝ).sqrt • (θ - θ₀)) Δ
        linarith only [hR_ge3, hz_Δ, hsmul, hsub_ge]
      have hquad_large :
          T_pos ≤ ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
            (fisherInfo θ₀).toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫ := by
        have hsq : T_pos / c₀ ≤ ‖(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ‖ ^ 2 := by
          calc T_pos / c₀ = (Real.sqrt (T_pos / c₀)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ ‖(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ‖ ^ 2 :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_norm 2
        have hq := (hquad θ₀ (mem_singleton θ₀) ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)).1
        calc T_pos = c₀ * (T_pos / c₀) := by field_simp [hc₀_pos.ne']
          _ ≤ c₀ * ‖(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hc₀_pos.le
          _ ≤ ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
                (fisherInfo θ₀).toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫ := hq
      have hγ_tail := hT_pos _ hquad_large
      rw [hγ_eq] at hge
      have hπ_lt : possibilisticIMContourOnTT TT P p (n + 1) z θ < ε / 3 + ε / 4 := by
        linarith only [(abs_lt.mp hπ_chi).2, hπ_tail.2]
      have h_abs : |possibilisticIMContourOnTT TT P p (n + 1) z θ -
          (1 - cdf (chiSquaredMeasure d)
            ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
              (fisherInfo θ₀).toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫)| <
          ε / 3 + ε / 4 :=
        abs_lt.mpr ⟨by linarith only [hπ_nn, hγ_tail.2, hε], by linarith only [hπ_lt, hγ_tail.1]⟩
      exact not_lt_of_ge hge (lt_trans h_abs (by linarith only [hε]))
    · push Not at hdist_R
      let u : EuclideanSpace ℝ (Fin d) := (n + 1 : ℝ).sqrt • (θ - θ₀)
      have hn_sqrt_pos : 0 < (n + 1 : ℝ).sqrt := by positivity
      have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_sqrt_pos]
        calc (n + 1 : ℝ).sqrt * ‖θ - θ₀‖
            ≤ (n + 1 : ℝ).sqrt * (R / (n + 1 : ℝ).sqrt) :=
              mul_le_mul_of_nonneg_left hdist_R.le hn_sqrt_pos.le
          _ = R := by field_simp [hn_sqrt_pos.ne']
      have hu_eq : θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • u = θ := by
        dsimp [u]; rw [smul_smul, inv_mul_cancel₀ hn_sqrt_pos.ne', one_smul]; abel
      have hloc := hz_shift u hu_mem
      rw [hu_eq] at hloc
      have hcdf_err :
          |(1 - cdf (chiSquaredMeasure d) (sampleDeviance TT p (n + 1) z θ)) -
            (1 - cdf (chiSquaredMeasure d) ⟪u - Δ, (fisherInfo θ₀).toEuclideanLin (u - Δ)⟫)| <
            ε / 3 := by
        simpa only [Real.dist_eq] using hδcdf (by simpa only [Real.dist_eq] using hloc)
      dsimp only [u] at hcdf_err
      rw [hγ_eq] at hge
      have htri := (abs_sub_le (possibilisticIMContourOnTT TT P p (n + 1) z θ)
        (1 - cdf (chiSquaredMeasure d) (sampleDeviance TT p (n + 1) z θ))
        (1 - cdf (chiSquaredMeasure d)
          ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
            (fisherInfo θ₀).toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫)).trans_lt
        (add_lt_add hπ_chi hcdf_err)
      exact not_lt_of_ge hge (lt_trans htri (by linarith only [hε]))
  have hp_shift : (iidLaw P (n + 1) θ₀).real E_shift < δ_prob / 6 := hshift_n
  have hp_wald : (iidLaw P (n + 1) θ₀).real E_wald < δ_prob / 6 := hwald_n
  have hp_kap : (iidLaw P (n + 1) θ₀).real E_kap < δ_prob / 6 := hkap_n
  have hp_U : (iidLaw P (n + 1) θ₀).real E_U < δ_prob / 6 := by
    have h1 := hsc θ₀ (mem_singleton θ₀) n hMU_pos
    exact h1.trans_lt hU_lt
  have hp_Δ : (iidLaw P (n + 1) θ₀).real E_Δ < δ_prob / 6 := by
    have h1 := heff θ₀ (mem_singleton θ₀) n hMΔ_pos
    exact h1.trans_lt hΔ_lt
  refine (measureReal_mono hsub).trans_lt ?_
  have hun : (iidLaw P (n + 1) θ₀).real (E_shift ∪ E_wald ∪ E_kap ∪ E_U ∪ E_Δ) ≤
      (iidLaw P (n + 1) θ₀).real E_shift + (iidLaw P (n + 1) θ₀).real E_wald +
        (iidLaw P (n + 1) θ₀).real E_kap + (iidLaw P (n + 1) θ₀).real E_U +
        (iidLaw P (n + 1) θ₀).real E_Δ := by
    linarith only [
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_shift ∪ E_wald ∪ E_kap ∪ E_U) E_Δ,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_shift ∪ E_wald ∪ E_kap) E_U,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E_shift ∪ E_wald) E_kap,
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) E_shift E_wald]
  linarith only [hun, hp_shift, hp_wald, hp_kap, hp_U, hp_Δ, hδ_prob]

/-- **`sSup` formulation of Display 1 (`possibilistic_bernstein_von_mises_sSup`)**:
for any compact `𝒯 ⊆ TT`, the uniform distance `sup_{θ ∈ 𝒯} |π_{Z^{n+1}}(θ) - γ_{Z^{n+1}}(θ)|`
converges to `0` in `iidLaw P (n + 1) θ₀`-probability. -/
theorem possibilistic_bernstein_von_mises_sSup
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {𝒯 : Set (EuclideanSpace ℝ (Fin d))} (h𝒯_comp : IsCompact 𝒯) (h𝒯_sub : 𝒯 ⊆ TT)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ε ≤ sSup ((fun θ ↦
        |possibilisticIMContourOnTT TT P p (n + 1) z θ -
          gaussianIMContour
            (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
            (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ|) '' 𝒯)}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  rcases 𝒯.eq_empty_or_nonempty with rfl | h𝒯_ne
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    symm; rw [measureReal_eq_zero_iff]
    have hemp : {z : Fin (n + 1) → Z | ε ≤ sSup ((fun θ ↦
        |possibilisticIMContourOnTT TT P p (n + 1) z θ -
          gaussianIMContour
            (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
            (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ|) '' ∅)} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.image_empty, Real.sSup_empty,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    rw [hemp, measure_empty]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (possibilistic_bernstein_von_mises hreg hθ₀ h𝒯_comp h𝒯_sub (half_pos hε))
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hlt : ε / 2 < sSup ((fun θ ↦ |possibilisticIMContourOnTT TT P p (n + 1) z θ -
      gaussianIMContour
        (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
        (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ|) '' 𝒯) :=
    (half_lt_self hε).trans_le hz
  obtain ⟨_, ⟨θ, hθ𝒯, rfl⟩, hθ_gt⟩ := exists_lt_of_lt_csSup (h𝒯_ne.image _) hlt
  exact ⟨θ, hθ𝒯, hθ_gt.le⟩

end PossibilisticBvMDisplay1

end Papers.arxiv_2507_09007
