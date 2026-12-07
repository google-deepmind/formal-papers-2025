module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.OneSidedBlockEmbedding
public import Papers.arxiv_2507_19290.OneSidedHiddenGaussian
public import Papers.arxiv_2507_19290.OneSidedMatvecReduction

import all Papers.arxiv_2507_19290.QueryModel
import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lower Bound for One-Sided Adaptive Matvec and VMV Queries

Formalizes `\label{thm:lower_bound_onesided}` of Appendix A.2 of
`arXiv:2507.19290v2` on top of `GaussianAntiConcentration`, `OneSidedHiddenGaussian`,
`OneSidedMatvecReduction`, and `OneSidedBlockEmbedding`:

1. **Large-`k` volumetric construction (`onesided_lower_bound_large_k`)**: For `60 log γ ≤ k ≤`
   `n log γ`, embeds a volumetric `α`-cover (`α = √z / (4γ)`) of the radius-`√(2z)` ball inside
   the top-left `z × z` block (`z = ⌊k / log γ⌋₊`) as rank-1 first-row matrices `e₁ xᵀ`, proving
   `k / 2 ≤ log |F| ≤ 31 k`, `log γ ≤ log |F|`, and failure probability `≥ 9 / 10` for any
   measurable one-sided matvec algorithm with `< (1 / 105) log |F| / log γ` queries.
2. **Main one-sided lower bound (`thm_lower_bound_onesided`)**: Combines the small-`k`
   (`< 60 log γ`) and large-`k` (`≥ 60 log γ`) regimes for `n > 0`, `γ ≥ 1.1`, and
   `1 ≤ k ≤ n log γ`.
3. **Corollaries (`lower_bound_onesided_sqrt_corollary`, `vmv_lower_bound_of_onesided`)**:
   - Derives the paper's literal `m < c √(log |F|) / √(log γ)` threshold unconditionally for all
     `1 ≤ k ≤ n log γ`.
   - Transfers the lower bound to adaptive vector-matrix-vector (`AdaptiveVmvAlg`) algorithms.
   - Records `not_lower_bound_onesided_of_card_one` for the `k = 0` boundary (`|F| = 1`).

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{thm:lower_bound_onesided}` (L1033–1040, L1097–1132): `thm_lower_bound_onesided`,
    `lower_bound_onesided_sqrt_corollary`, `vmv_lower_bound_of_onesided`.

## Formalization Notes

- `\label{thm:lower_bound_onesided}` (`main.tex` L1035–1036):
  1. L1036 states `< c √(log |F|) / √(log γ)` while the proof (L1123) and prose (L984, L1039)
     use `m < c log |F| / log γ`; the `√` version holds as a strictly weaker corollary
     (`lower_bound_onesided_sqrt_corollary`), since `log γ ≤ log |F|` in the large-`k` regime and
     `c √(log |F|) / √(log γ) < 1` forces `m = 0` in the small-`k` regime.
  2. L1035 omits `k ≥ 1`: when `k = 0` (forcing `|F| = 1`), any `0`-query algorithm returning the
     unique member `B₀ ∈ F` achieves `‖A - B₀‖_F = optFrob A F < γ * optFrob A F` whenever `A ≠ B₀`
     (`not_lower_bound_onesided_of_card_one`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_19290

/-! ### 1. Large-`k` Volumetric Hard Instance (`60 log γ ≤ k ≤ n log γ`) -/

section LargeK

private lemma onesided_lower_bound_large_k {n : ℕ} {γ : ℝ} (hγ : 11 / 10 ≤ γ)
    {k : ℝ} (hk_ge : 60 * Real.log γ ≤ k) (hk_le : k ≤ (n : ℝ) * Real.log γ) :
    ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
      F.Nonempty ∧ IsProbabilityMeasure μ ∧
      (k / 2 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 31 * k) ∧
      Real.log γ ≤ Real.log (F.card : ℝ) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        alg.IsOneSided → alg.IsMeasurable →
        (m : ℝ) < (1 / 105 : ℝ) * Real.log (F.card : ℝ) / Real.log γ →
        (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  have hγ_pos : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by linarith)
  have hk_nn : 0 ≤ k := by linarith
  let z : ℕ := Nat.floor (k / Real.log γ)
  have hz60 : 60 ≤ z := Nat.le_floor ((le_div_iff₀ hlogγ_pos).mpr hk_ge)
  have hz_pos : 0 < z := by omega
  have hzn : z ≤ n := by
    have hz_real : (z : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le (div_nonneg hk_nn hlogγ_pos.le)).trans ((div_le_iff₀ hlogγ_pos).mpr hk_le)
    exact_mod_cast hz_real
  have hz_log_le_k : (z : ℝ) * Real.log γ ≤ k :=
    (le_div_iff₀ hlogγ_pos).mp (Nat.floor_le (div_nonneg hk_nn hlogγ_pos.le))
  have hk_lt_z1 : k < ((z : ℝ) + 1) * Real.log γ :=
    (div_lt_iff₀ hlogγ_pos).mp (Nat.lt_floor_add_one _)
  let R : ℝ := Real.sqrt (2 * (z : ℝ))
  let α : ℝ := Real.sqrt (z : ℝ) / (4 * γ)
  have hz_real_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hz_real_pos) (by positivity)
  obtain ⟨N, _, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_net_closedBall_euclidean z hR_pos hα_pos
  have hN_ne : N.Nonempty := by
    obtain ⟨y, hy, _⟩ := hN_cov 0 (by simp [hR_pos.le])
    exact ⟨y, hy⟩
  let embedVec : EuclideanSpace ℝ (Fin z) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ padTopLeftMat z n (rankOneFirstRow x.ofLp)
  have hembed_inj : Function.Injective embedVec := by
    intro x₁ x₂ h
    have h1 := padTopLeftMat_injective hzn h
    ext i
    have hrow := congrFun (congrFun h1 ⟨0, hz_pos⟩) i
    rw [rankOneFirstRow_def, rankOneFirstRow_def] at hrow
    simpa using hrow
  have hembed_meas : Measurable embedVec :=
    (measurable_padTopLeftMat z n).comp
      (measurable_rankOneFirstRow.comp (WithLp.measurable_ofLp 2 _))
  let F : Finset (Matrix (Fin n) (Fin n) ℝ) := N.image embedVec
  have hF_card : F.card = N.card := Finset.card_image_of_injective N hembed_inj
  have hF_ne : F.Nonempty := hN_ne.image embedVec
  let μ : Measure (Matrix (Fin n) (Fin n) ℝ) :=
    (stdGaussian (EuclideanSpace ℝ (Fin z))).map embedVec
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hembed_meas.aemeasurable).mpr inferInstance
  have hN_lb : (4 * γ) ^ z ≤ (N.card : ℝ) := by
    have hcov_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin z)) R ⊆
        ⋃ y ∈ N, Metric.closedBall y α := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      obtain ⟨y, hyN, hy_dist⟩ := hN_cov x hx
      refine Set.mem_iUnion₂.mpr ⟨y, hyN, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy_dist
    have hvol_le : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin z)) R) ≤
        ∑ y ∈ N, volume (Metric.closedBall y α) :=
      (measure_mono hcov_ball).trans (measure_biUnion_finset_le N fun y ↦ Metric.closedBall y α)
    have : Nonempty (Fin z) := ⟨⟨0, hz_pos⟩⟩
    have hvol0 := EuclideanSpace.volume_closedBall (Fin z) (0 : EuclideanSpace ℝ (Fin z)) R
    have hvoly (y : EuclideanSpace ℝ (Fin z)) := EuclideanSpace.volume_closedBall (Fin z) y α
    simp only [Fintype.card_fin] at hvol0 hvoly
    rw [hvol0] at hvol_le
    simp_rw [hvoly] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul] at hvol_le
    let cVol : ℝ := √Real.pi ^ z / Real.Gamma ((z : ℝ) / 2 + 1)
    have hcVol_pos : 0 < cVol := by positivity
    have hfin : (N.card : ℝ≥0∞) * (ENNReal.ofReal α ^ z *
        ENNReal.ofReal (√Real.pi ^ z / Real.Gamma ((z : ℝ) / 2 + 1))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    have hreal := ENNReal.toReal_mono hfin hvol_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR_pos.le, ENNReal.toReal_ofReal hα_pos.le,
      ENNReal.toReal_ofReal
        (show 0 ≤ √Real.pi ^ z / Real.Gamma ((z : ℝ) / 2 + 1) by positivity)] at hreal
    change R ^ z * cVol ≤ (N.card : ℝ) * (α ^ z * cVol) at hreal
    rw [← mul_assoc] at hreal
    have hRα_pow : R ^ z ≤ (N.card : ℝ) * α ^ z :=
      le_of_mul_le_mul_right hreal hcVol_pos
    have hdiv_pow : (R / α) ^ z ≤ (N.card : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hα_pos z)]
      exact hRα_pow
    have h4g_le : 4 * γ ≤ R / α := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hratio : R / α = 4 * Real.sqrt 2 * γ := by
        simp only [R, α]
        have hz_ne : Real.sqrt (z : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hz_real_pos).ne'
        rw [Real.sqrt_mul zero_le_two]
        field_simp [hz_ne, show (0 : ℝ) < 4 * γ by linarith]
      rw [hratio]
      nlinarith
    exact (pow_le_pow_left₀ (by linarith) h4g_le z).trans hdiv_pow
  have hN_ub : (N.card : ℝ) ≤ γ ^ (31 * z) := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2Rα : 1 + 2 * R / α ≤ 13 * γ := by
      have hratio : 2 * R / α = 8 * Real.sqrt 2 * γ := by
        simp only [R, α]
        have hz_ne : Real.sqrt (z : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hz_real_pos).ne'
        rw [Real.sqrt_mul zero_le_two]
        field_simp [hz_ne, show (0 : ℝ) < 4 * γ by linarith]; ring
      rw [hratio]
      nlinarith
    have h13 : (13 : ℝ) * γ ≤ γ ^ 31 := by
      calc (13 : ℝ) * γ ≤ γ ^ 30 * γ :=
            mul_le_mul_of_nonneg_right (thirteen_le_pow_thirty hγ) hγ_pos.le
        _ = γ ^ 31 := by ring
    calc (N.card : ℝ)
        ≤ (1 + 2 * R / α) ^ z := hN_card
      _ ≤ (γ ^ 31) ^ z := pow_le_pow_left₀ (by positivity) (h2Rα.trans h13) z
      _ = γ ^ (31 * z) := by rw [← pow_mul]
  have hlog_ge_z : (z : ℝ) * Real.log γ ≤ Real.log (F.card : ℝ) := by
    rw [hF_card]
    have hgz : γ ^ z ≤ (N.card : ℝ) :=
      (pow_le_pow_left₀ hγ_pos.le (by linarith : γ ≤ 4 * γ) z).trans hN_lb
    have hlog_gz := Real.log_le_log (pow_pos hγ_pos z) hgz
    simpa [Real.log_pow] using hlog_gz
  have hlogγ_le_logF : Real.log γ ≤ Real.log (F.card : ℝ) := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    exact (le_mul_of_one_le_left hlogγ_pos.le hz1).trans hlog_ge_z
  have hk2_le_logF : k / 2 ≤ Real.log (F.card : ℝ) := by
    have hz60_real : (60 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz60
    have hk_le_2z : k ≤ 2 * (z : ℝ) * Real.log γ := by
      have h1 : ((z : ℝ) + 1) ≤ 2 * (z : ℝ) := by linarith
      nlinarith [hk_lt_z1]
    linarith
  have hlog_le_31z : Real.log (F.card : ℝ) ≤ 31 * (z : ℝ) * Real.log γ := by
    rw [hF_card]
    have hlog_ub := Real.log_le_log (by positivity : (0 : ℝ) < (N.card : ℝ)) hN_ub
    simpa [Real.log_pow, mul_assoc] using hlog_ub
  have hlogF_le_31k : Real.log (F.card : ℝ) ≤ 31 * k := by linarith
  refine ⟨F, μ, hF_ne, hμ_prob, ⟨hk2_le_logF, hlogF_le_31k⟩, hlogγ_le_logF, ?_⟩
  intro Ω _ P _ m alg halg hm_alg hm_lt
  have hm_half : 2 * m < z := by
    have h1 : (m : ℝ) < (31 / 105 : ℝ) * (z : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hlog_le_31z hlogγ_pos.le
      rw [mul_div_cancel_right₀ _ hlogγ_pos.ne'] at hdiv
      calc (m : ℝ) < (1 / 105 : ℝ) * Real.log (F.card : ℝ) / Real.log γ := hm_lt
        _ = (1 / 105 : ℝ) * (Real.log (F.card : ℝ) / Real.log γ) := by ring
        _ ≤ (1 / 105 : ℝ) * (31 * (z : ℝ)) := by gcongr
        _ = (31 / 105 : ℝ) * (z : ℝ) := by ring
    have hm_real : (2 * m : ℝ) < (z : ℝ) := by linarith
    exact_mod_cast hm_real
  have hm2z : m + 2 ≤ z := by omega
  let Ω' := Ω × EuclideanSpace ℝ (Fin z)
  let P' : Measure Ω' := P.prod (stdGaussian (EuclideanSpace ℝ (Fin z)))
  have hP'_prob : IsProbabilityMeasure P' := Measure.prod.instIsProbabilityMeasure _ _
  let ω : Ω' → Ω := Prod.fst
  let g : Ω' → Fin z → ℝ := fun p ↦ p.2.ofLp
  have hω_meas : Measurable ω := measurable_fst
  have hg_meas : Measurable g := (WithLp.measurable_ofLp 2 _).comp measurable_snd
  have hg_law : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin z))) P' := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    change P'.map Prod.snd = _
    simp [P', Measure.map_snd_prod, measure_univ]
  have hg_ind : IndepFun ω g P' :=
    indepFun_prod measurable_id (WithLp.measurable_ofLp 2 _)
  let algZ := embedTopLeftAlg hzn alg
  have halgZ_one : algZ.IsOneSided := isOneSided_embedTopLeftAlg hzn alg
  have halgZ_meas : algZ.IsMeasurable := isMeasurable_embedTopLeftAlg hzn alg hm_alg
  have hanticonc := prob_rankOneFirstRow_norm_sub_le_of_isOneSided hm2z algZ halgZ_one
    halgZ_meas hω_meas hg_meas hg_law hg_ind (ε := Real.sqrt (z : ℝ) / 4) (by positivity)
  have hr30 : 30 ≤ z - m := by omega
  have hz2r : (z : ℝ) ≤ 2 * ((z - m : ℕ) : ℝ) := by
    have : z ≤ 2 * (z - m) := by omega
    exact_mod_cast this
  have hanti_num : P'.real {p : Ω' | (open scoped Matrix.Norms.Frobenius in
      ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) ≤
      Real.sqrt (z : ℝ) / 4} ≤ 1 / 20 := by
    refine hanticonc.trans ?_
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 20 by norm_num)]
    apply Real.sqrt_le_sqrt
    let r : ℕ := z - m
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hpi4 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    have hbase_le : Real.exp 1 * (Real.sqrt (z : ℝ) / 4) ^ 2 / (r : ℝ) ≤ 3 / 8 := by
      have hsq : (Real.sqrt (z : ℝ) / 4) ^ 2 = (z : ℝ) / 16 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [hsq]
      have hzr : (z : ℝ) / 16 / (r : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ hr_pos]
        linarith
      calc Real.exp 1 * ((z : ℝ) / 16) / (r : ℝ)
          = Real.exp 1 * ((z : ℝ) / 16 / (r : ℝ)) := by ring
        _ ≤ 3 * (1 / 8) :=
            mul_le_mul Real.exp_one_lt_three.le hzr (by positivity) (by norm_num)
        _ = 3 / 8 := by norm_num
    have hpow_le : (Real.exp 1 * (Real.sqrt (z : ℝ) / 4) ^ 2 / (r : ℝ)) ^ r ≤ (3 / 8 : ℝ) ^ r :=
      pow_le_pow_left₀ (by positivity) hbase_le r
    calc (r : ℝ) / (4 * Real.pi) *
          (Real.exp 1 * (Real.sqrt (z : ℝ) / 4) ^ 2 / (r : ℝ)) ^ r
        ≤ (r : ℝ) * (3 / 8 : ℝ) ^ r :=
          mul_le_mul (div_le_self (by positivity) hpi4) hpow_le (by positivity) (by positivity)
      _ ≤ 1 / 400 := nat_mul_three_eighths_pow_le hr30
      _ = (1 / 20 : ℝ) ^ 2 := by norm_num
  have hchi_num : P'.real {p : Ω' | Real.sqrt (2 * (z : ℝ)) < ‖p.2‖} ≤ 1 / 20 := by
    have hpre : {p : Ω' | Real.sqrt (2 * (z : ℝ)) < ‖p.2‖} =
        Prod.snd ⁻¹' {x : EuclideanSpace ℝ (Fin z) | Real.sqrt (2 * (z : ℝ)) < ‖x‖} := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd
      (measurableSet_lt measurable_const continuous_norm.measurable),
      show P'.map Prod.snd = stdGaussian (EuclideanSpace ℝ (Fin z)) by
        simp [P', Measure.map_snd_prod, measure_univ]]
    exact prob_norm_stdGaussian_gt_sqrt_two_mul_le hz60
  let Aof : Ω' → Matrix (Fin n) (Fin n) ℝ := fun p ↦ embedVec p.2
  have hopt_good : ∀ p : Ω', ¬ Real.sqrt (2 * (z : ℝ)) < ‖p.2‖ → optFrob (Aof p) F ≤ α := by
    intro p hp
    rw [not_lt] at hp
    obtain ⟨y, hyN, hy_dist⟩ := hN_cov p.2 hp
    refine (optFrob_le_norm_sub (Aof p) (Finset.mem_image_of_mem embedVec hyN)).trans ?_
    change (open scoped Matrix.Norms.Frobenius in
      ‖padTopLeftMat z n (rankOneFirstRow p.2.ofLp) -
        padTopLeftMat z n (rankOneFirstRow y.ofLp)‖) ≤ α
    rw [← padTopLeftMat_sub, frobenius_norm_padTopLeftMat hzn, rankOneFirstRow_sub,
      frobenius_norm_rankOneFirstRow hz_pos]
    simpa [dist_eq_norm] using hy_dist
  have hgood_sub : ({p : Ω' | Real.sqrt (2 * (z : ℝ)) < ‖p.2‖} ∪
      {p : Ω' | (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) ≤
        Real.sqrt (z : ℝ) / 4})ᶜ ⊆
      {p : Ω' | γ * optFrob (Aof p) F ≤
        (open scoped Matrix.Norms.Frobenius in ‖Aof p - alg.run (ω p) (Aof p)‖)} := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hp
    have hopt := hopt_good p (not_lt.mpr hp.1)
    have halg_gt : Real.sqrt (z : ℝ) / 4 < (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) :=
      not_le.mp hp.2
    have hblock : (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖Aof p - alg.run (ω p) (Aof p)‖) := by
      have hrun := run_embedTopLeftAlg_padTopLeftMat hzn alg halg (ω p) (rankOneFirstRow (g p))
      change (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖padTopLeftMat z n (rankOneFirstRow (g p)) -
            alg.run (ω p) (padTopLeftMat z n (rankOneFirstRow (g p)))‖)
      rw [hrun]
      exact frobenius_norm_sub_unpadMat_le hzn _ _
    have hga : γ * α = Real.sqrt (z : ℝ) / 4 := by
      simp only [α]
      field_simp [show (0 : ℝ) < 4 * γ by linarith]
    calc γ * optFrob (Aof p) F
        ≤ γ * α := mul_le_mul_of_nonneg_left hopt hγ_pos.le
      _ = Real.sqrt (z : ℝ) / 4 := hga
      _ ≤ (open scoped Matrix.Norms.Frobenius in ‖Aof p - alg.run (ω p) (Aof p)‖) :=
          halg_gt.le.trans hblock
  have hbad_meas : MeasurableSet ({p : Ω' | Real.sqrt (2 * (z : ℝ)) < ‖p.2‖} ∪
      {p : Ω' | (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) ≤
        Real.sqrt (z : ℝ) / 4}) :=
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd)).union
      (measurableSet_frobenius_norm_sub_le
        (f₁ := fun p ↦ rankOneFirstRow (g p))
        (f₂ := fun p ↦ algZ.run (ω p) (rankOneFirstRow (g p)))
        (measurable_rankOneFirstRow.comp hg_meas)
        (halgZ_meas.measurable_run.comp
          (hω_meas.prodMk (measurable_rankOneFirstRow.comp hg_meas))) _)
  have hgood_prob : (9 / 10 : ℝ) ≤ P'.real {p : Ω' | γ * optFrob (Aof p) F ≤
      (open scoped Matrix.Norms.Frobenius in ‖Aof p - alg.run (ω p) (Aof p)‖)} := by
    have hcompl_ge : (9 / 10 : ℝ) ≤ P'.real ({p : Ω' | Real.sqrt (2 * (z : ℝ)) < ‖p.2‖} ∪
        {p : Ω' | (open scoped Matrix.Norms.Frobenius in
          ‖rankOneFirstRow (g p) - algZ.run (ω p) (rankOneFirstRow (g p))‖) ≤
          Real.sqrt (z : ℝ) / 4})ᶜ := by
      rw [measureReal_compl hbad_meas, probReal_univ]
      have hun := (measureReal_union_le _ _).trans (add_le_add hchi_num hanti_num)
      linarith
    exact hcompl_ge.trans (measureReal_mono hgood_sub)
  have hAof_meas : Measurable Aof := hembed_meas.comp measurable_snd
  have hmap_prod : P'.map (fun p : Ω' ↦ (ω p, Aof p)) = P.prod μ := by
    have hind : IndepFun ω Aof P' := indepFun_prod measurable_id hembed_meas
    change P'.map (fun p : Ω' ↦ (ω p, Aof p)) = P.prod μ
    rw [hind.map_prod_eq_prod_map_map hω_meas.aemeasurable hAof_meas.aemeasurable]
    have h1 : P'.map ω = P := by
      change Measure.map Prod.fst (P.prod (stdGaussian (EuclideanSpace ℝ (Fin z)))) = P
      exact measurePreserving_fst.map_eq
    have h2 : P'.map Aof = μ := by
      change P'.map (embedVec ∘ Prod.snd) = _
      rw [← Measure.map_map hembed_meas measurable_snd]
      simp [P', μ, Measure.map_snd_prod, measure_univ]
    rw [h1, h2]
  have hS_meas : MeasurableSet {q : Ω × Matrix (Fin n) (Fin n) ℝ | γ * optFrob q.2 F ≤
      (open scoped Matrix.Norms.Frobenius in ‖q.2 - alg.run q.1 q.2‖)} :=
    measurableSet_gamma_optFrob_le alg hm_alg F hF_ne hγ_pos.le
  refine hgood_prob.trans_eq ?_
  rw [measureReal_def, measureReal_def, ← hmap_prod,
    Measure.map_apply (hω_meas.prodMk hAof_meas) hS_meas]
  rfl

end LargeK

/-! ### 2. Main Theorems and Corollaries -/

section MainTheorems

private theorem exists_hard_family_onesided {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 11 / 10 ≤ γ)
    {k : ℝ} (hk1 : 1 ≤ k) (hk_le : k ≤ (n : ℝ) * Real.log γ) :
    ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
      F.Nonempty ∧ IsProbabilityMeasure μ ∧
      (k / 2 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 31 * k) ∧
      (Real.log γ ≤ Real.log (F.card : ℝ) ∨
        (1 / 105 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) < 1) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
        (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
        alg.IsOneSided → alg.IsMeasurable →
        (m : ℝ) < (1 / 105 : ℝ) * Real.log (F.card : ℝ) / Real.log γ →
        (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
          (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by linarith)
  by_cases hsplit : k < 60 * Real.log γ
  · obtain ⟨F, μ, hF_ne, hμ_prob, ⟨hk_le_log, hlog_le_4k⟩, hlog_lt_71, hrun⟩ :=
      onesided_lower_bound_small_k hn hγ hk1 hsplit
    have hlog_nonneg : 0 ≤ Real.log (F.card : ℝ) := by linarith
    have hsqrt_lt : (1 / 105 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) /
        Real.sqrt (Real.log γ) < 1 := by
      have hdiv_lt : Real.log (F.card : ℝ) / Real.log γ < (11025 : ℝ) := by
        rw [div_lt_iff₀ hlogγ_pos]
        linarith
      have hsq : Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) < 105 := by
        rw [← Real.sqrt_div hlog_nonneg, Real.sqrt_lt' (by norm_num)]
        linarith
      rw [mul_div_assoc]
      linarith
    refine ⟨F, μ, hF_ne, hμ_prob, ⟨by linarith, by linarith⟩, Or.inr hsqrt_lt, ?_⟩
    intro Ω _ P _ m alg _ hm_alg hm_lt
    have hm_lt1 : (m : ℝ) < 1 := by
      have h1 : (1 / 105 : ℝ) * Real.log (F.card : ℝ) / Real.log γ < 1 := by
        rw [div_lt_one hlogγ_pos]
        linarith
      exact hm_lt.trans h1
    have hm_nat : m < 1 := by exact_mod_cast hm_lt1
    have hm0 : m = 0 := by omega
    exact hrun alg hm_alg hm0
  · push Not at hsplit
    obtain ⟨F, μ, hF_ne, hμ_prob, hlog_bd, hlogγ_le, hrun⟩ :=
      onesided_lower_bound_large_k hγ hsplit hk_le
    exact ⟨F, μ, hF_ne, hμ_prob, hlog_bd, Or.inl hlogγ_le, hrun⟩

/-- **Appendix A.2** — tight `log |F| / log γ` query lower
bound: for every `n > 0`, `γ ≥ 1.1`, and `1 ≤ k ≤ n log γ`, there exist a nonempty finite matrix
family `F ⊆ ℝ^{n × n}` with `k / 2 ≤ log |F| ≤ 31 k` and a distribution `μ` over `ℝ^{n × n}` such
that any measurable one-sided adaptive matvec algorithm making fewer than
`(1 / 105) log |F| / log γ` queries fails to achieve a `γ`-approximation with probability at least
`9 / 10`. -/
theorem thm_lower_bound_onesided :
    ∃ (c' c : ℝ), 0 < c' ∧ 0 < c ∧
      ∀ {n : ℕ}, 0 < n → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        ∀ {k : ℝ}, 1 ≤ k → k ≤ c' * (n : ℝ) * Real.log γ →
        ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
          F.Nonempty ∧ IsProbabilityMeasure μ ∧
          (k / 2 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 31 * k) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsOneSided → alg.IsMeasurable →
            (m : ℝ) < c * Real.log (F.card : ℝ) / Real.log γ →
            (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  refine ⟨1, 1 / 105, one_pos, by norm_num, fun {n} hn {γ} hγ {k} hk1 hk_le ↦ ?_⟩
  rw [one_mul] at hk_le
  obtain ⟨F, μ, hF_ne, hμ_prob, hlog_bd, _, hrun⟩ :=
    exists_hard_family_onesided hn hγ hk1 hk_le
  exact ⟨F, μ, hF_ne, hμ_prob, hlog_bd, hrun⟩

/-- **Appendix A.2 (`\label{thm:lower_bound_onesided}`, literal `√` statement)**: corollary under
the paper's printed threshold `m < c √(log |F|) / √(log γ)` for all `1 ≤ k ≤ n log γ`. -/
theorem lower_bound_onesided_sqrt_corollary :
    ∃ (c' c : ℝ), 0 < c' ∧ 0 < c ∧
      ∀ {n : ℕ}, 0 < n → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        ∀ {k : ℝ}, 1 ≤ k → k ≤ c' * (n : ℝ) * Real.log γ →
        ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
          F.Nonempty ∧ IsProbabilityMeasure μ ∧
          (k / 2 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 31 * k) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsOneSided → alg.IsMeasurable →
            (m : ℝ) < c * Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) →
            (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  refine ⟨1, 1 / 105, one_pos, by norm_num, fun {n} hn {γ} hγ {k} hk1 hk_le ↦ ?_⟩
  rw [one_mul] at hk_le
  obtain ⟨F, μ, hF_ne, hμ_prob, hlog_bd, hregime, hrun⟩ :=
    exists_hard_family_onesided hn hγ hk1 hk_le
  refine ⟨F, μ, hF_ne, hμ_prob, hlog_bd, fun {Ω} _ {P} _ {m} alg halg hm_alg hm_lt ↦ ?_⟩
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by linarith)
  have hm_lin : (m : ℝ) < (1 / 105 : ℝ) * Real.log (F.card : ℝ) / Real.log γ := by
    rcases hregime with hle | hlt1
    · have hratio : 1 ≤ Real.log (F.card : ℝ) / Real.log γ :=
        (one_le_div hlogγ_pos).mpr hle
      have hsqrt_le : Real.sqrt (Real.log (F.card : ℝ) / Real.log γ) ≤
          Real.log (F.card : ℝ) / Real.log γ := by
        conv_rhs => rw [← Real.sqrt_sq (zero_le_one.trans hratio)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.sqrt_div (hlogγ_pos.le.trans hle)] at hsqrt_le
      calc (m : ℝ)
          < (1 / 105 : ℝ) * Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ) := hm_lt
        _ = (1 / 105 : ℝ) * (Real.sqrt (Real.log (F.card : ℝ)) / Real.sqrt (Real.log γ)) := by
            ring
        _ ≤ (1 / 105 : ℝ) * (Real.log (F.card : ℝ) / Real.log γ) := by gcongr
        _ = (1 / 105 : ℝ) * Real.log (F.card : ℝ) / Real.log γ := by ring
    · have hm_nat : m < 1 := by exact_mod_cast hm_lt.trans hlt1
      have hm0 : m = 0 := by omega
      subst hm0
      have hlogF_pos : 0 < Real.log (F.card : ℝ) := by linarith [hlog_bd.1]
      rw [Nat.cast_zero]
      exact div_pos (mul_pos (by norm_num) hlogF_pos) hlogγ_pos
  exact hrun alg halg hm_alg hm_lin

/-- **Vector-matrix-vector lower bound** deduced from `thm_lower_bound_onesided`: any
measurable `AdaptiveVmvAlg` making fewer than `c log |F| / log γ` VMV queries fails to
`γ`-approximate `A` on `F` with probability at least `9 / 10`. -/
theorem vmv_lower_bound_of_onesided :
    ∃ (c' c : ℝ), 0 < c' ∧ 0 < c ∧
      ∀ {n : ℕ}, 0 < n → ∀ {γ : ℝ}, 11 / 10 ≤ γ →
        ∀ {k : ℝ}, 1 ≤ k → k ≤ c' * (n : ℝ) * Real.log γ →
        ∃ (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (μ : Measure (Matrix (Fin n) (Fin n) ℝ)),
          F.Nonempty ∧ IsProbabilityMeasure μ ∧
          (k / 2 ≤ Real.log (F.card : ℝ) ∧ Real.log (F.card : ℝ) ≤ 31 * k) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
            (alg : AdaptiveVmvAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
            alg.IsMeasurable →
            (m : ℝ) < c * Real.log (F.card : ℝ) / Real.log γ →
            (9 / 10 : ℝ) ≤ (P.prod μ).real {p | γ * optFrob p.2 F ≤
              (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  obtain ⟨c', c, hc', hc, hmain⟩ := thm_lower_bound_onesided
  refine ⟨c', c, hc', hc, fun {n} hn {γ} hγ {k} hk1 hk_le ↦ ?_⟩
  obtain ⟨F, μ, hF_ne, hμ_prob, hlog_bd, hrun⟩ := hmain hn hγ hk1 hk_le
  refine ⟨F, μ, hF_ne, hμ_prob, hlog_bd, fun {Ω} _ {P} _ {m} alg halg hm_lt ↦ ?_⟩
  have hres := hrun (P := P) alg.toOneSidedMatvecAlg
    alg.isOneSided_toOneSidedMatvecAlg halg.toOneSidedMatvecAlg hm_lt
  simpa only [AdaptiveVmvAlg.run_toOneSidedMatvecAlg] using hres

/-- Erratum witness for `\label{thm:lower_bound_onesided}` L1035: when `k = 0` forces `|F| = 1`,
every `0`-query algorithm outputting the unique member `B₀ ∈ F` achieves `optFrob A F` exactly,
so no `γ > 1` lower bound can hold whenever `A ≠ B₀`. -/
theorem not_lower_bound_onesided_of_card_one {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} (hγ : 1 < γ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ≠ B₀) :
    let alg : AdaptiveMatvecAlg n 0 PUnit (Matrix (Fin n) (Fin n) ℝ) :=
      { step := fun k ↦ Fin.elim0 k, output := fun _ _ ↦ B₀ }
    (open scoped Matrix.Norms.Frobenius in ‖A - alg.run PUnit.unit A‖) < γ * optFrob A {B₀} := by
  open scoped Matrix.Norms.Frobenius in
  intro alg
  have hopt : optFrob A ({B₀} : Finset (Matrix (Fin n) (Fin n) ℝ)) = ‖A - B₀‖ := by
    obtain ⟨B, hB, hBopt⟩ :=
      exists_mem_frobenius_norm_eq_optFrob A ⟨B₀, Finset.mem_singleton_self _⟩
    rw [Finset.mem_singleton.mp hB] at hBopt
    exact hBopt.symm
  have hpos : 0 < ‖A - B₀‖ := norm_sub_pos_iff.mpr hA
  change ‖A - B₀‖ < γ * optFrob A {B₀}
  rw [hopt]
  exact lt_mul_of_one_lt_left hpos hγ

end MainTheorems

end Papers.arxiv_2507_19290

end
