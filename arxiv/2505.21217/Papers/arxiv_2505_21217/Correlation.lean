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

public import PaperLib.MeasureTheory.Geometric.FrostmanLemma
public import Papers.arxiv_2505_21217.Defs

/-!
# Frostman Characterizations, Lower Correlation Dimension, and Riesz Energy

This module formalizes Section 1.1 and Section 2.1.1 of Falconer and Zhang's study of Frostman-type
characterizations of fractal dimensions: Frostman's probability-measure equivalence for analytic and
Borel sets, Frostman characterizations of Hausdorff dimension, the dyadic-sum extraction lemma and
$\dim_{\mathrm{H}} E = \underline{\dim}_{\mathrm{C}} E$, the measure Frostman dimension
bounds, and the Riesz $s$-energy characterization.

## Main declarations

- **Frostman equivalence & measure Frostman dimension**:
  `exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos_of_analyticSet`,
  `exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos`, `frostmanDim_eq_iSup_exists_const`,
  `frostmanDim_le_lowerCorrelationDim`, `frostmanDim_le_upperCorrelationDim`.
- **Hausdorff & lower correlation dimension**:
  `dimH_eq_iSup_frostmanDim_of_analyticSet`, `dimH_eq_iSup_frostmanDim`,
  `dimH_eq_iSup_liminf_iInf_mem_of_analyticSet`, `dimH_eq_iSup_liminf_iInf_mem`,
  `exists_measurableSet_subset_frostman_of_ballCorrelation_le`,
  `exists_probMeasuresOn_frostman_of_ballCorrelation_le`, `lowerCorrelationDimSet_le_dimH`,
  `dimH_eq_lowerCorrelationDimSet_of_analyticSet`, `dimH_eq_lowerCorrelationDimSet`.
- **Riesz $s$-energy characterization**:
  `ballCorrelation_le_rpow_mul_rieszEnergy`,
  `ofReal_le_lowerCorrelationDim_of_rieszEnergy_lt_top`, `rieszEnergy_lt_top_of_frostman`,
  `dimH_eq_iSup_rieszEnergy_lt_top_of_analyticSet`, `dimH_eq_iSup_rieszEnergy_lt_top`,
  `lowerCorrelationDimSet_eq_iSup_rieszEnergy_lt_top_of_analyticSet`,
  `lowerCorrelationDimSet_eq_iSup_rieszEnergy_lt_top`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §§1.1 & 2.1.1:
- `\label{frost}` (ll. 169–173), `\label{frostdim}` (ll. 175–178), `\label{infsum}`,
  `\label{haucor}` (ll. 249–260), `\label{energy}` (ll. 265–280), and measure Frostman
  dimension bounds (ll. 306–311). For `rieszEnergy_lt_top_of_frostman`, the proof splits the
  distance range at $r = 1$ via dyadic annuli on $(0, 1]$ and the trivial bound on $(1, \infty)$.
-/

@[expose] public section

namespace Papers.arxiv_2505_21217


open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Private Auxiliary Lemmas -/

section PrivateHelpers

private lemma le_of_forall_pos_ofReal_lt {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < a → ENNReal.ofReal s ≤ b) : a ≤ b := by
  by_contra! hba
  obtain ⟨c, hbc, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hba
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt hbc))
  exact hbc.not_ge <| by simpa using h c hc_pos (by simpa [ENNReal.ofReal_coe_nnreal] using hca)

private lemma le_of_forall_pos_lt_ofReal {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 < s → b < ENNReal.ofReal s → a ≤ ENNReal.ofReal s) : a ≤ b := by
  by_contra! hba
  obtain ⟨c, hbc, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hba
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt hbc))
  exact hca.not_ge <| by simpa using h c hc_pos (by simpa [ENNReal.ofReal_coe_nnreal] using hbc)

private lemma ofReal_le_of_forall_pos_lt {s : ℝ} {d : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → t < s → ENNReal.ofReal t ≤ d) : ENNReal.ofReal s ≤ d :=
  le_of_forall_pos_ofReal_lt fun t ht0 hts ↦ h t ht0 <| by
    have hs0 : 0 < s := by
      by_contra hs; rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hs)] at hts
      exact not_lt_of_ge zero_le hts
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mp hts

private lemma exists_btwn_of_ofReal_lt {s : ℝ} {d : ℝ≥0∞} (hs_lt : ENNReal.ofReal s < d) :
    ∃ t : ℝ, s < t ∧ ENNReal.ofReal t < d := by
  obtain ⟨c, hsc, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs_lt
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt hsc))
  exact ⟨c, (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp (by simpa using hsc),
    by simpa [ENNReal.ofReal_coe_nnreal] using hc_lt⟩

private lemma hausdorffMeasure_pos_of_ofReal_lt_dimH {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} {s : ℝ} (hs0 : 0 ≤ s)
    (hs_lt : ENNReal.ofReal s < dimH E) : 0 < μH[s] E := by
  let s' : ℝ≥0 := ⟨s, hs0⟩
  have htop : μH[(s' : ℝ)] E = ⊤ :=
    hausdorffMeasure_of_lt_dimH (by rwa [← ENNReal.ofReal_coe_nnreal (p := s')])
  rw [show s = (s' : ℝ) from rfl, htop]; exact ENNReal.zero_lt_top

private lemma eventually_mul_rpow_le_rpow {c t s : ℝ} (hc : 0 < c) (hts : t < s) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c * r ^ s ≤ r ^ t := by
  have hd : 0 < s - t := sub_pos.mpr hts
  have htend : Tendsto (fun r : ℝ ↦ r ^ (s - t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using
      ((Real.continuous_rpow_const hd.le).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  filter_upwards [htend.eventually (gt_mem_nhds (inv_pos.mpr hc)), self_mem_nhdsWithin] with
    r hr hrpos
  have h1 : c * r ^ (s - t) ≤ 1 := by
    simpa [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hr.le hc.le
  calc c * r ^ s = (c * r ^ (s - t)) * r ^ t := by
        rw [mul_assoc, ← Real.rpow_add hrpos, sub_add_cancel]
    _ ≤ 1 * r ^ t := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hrpos t).le
    _ = r ^ t := one_mul _

private lemma tendsto_ofReal_mul_rpow_zero {c s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (c * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ c * r ^ s) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hs.ne'] using
      (((Real.continuous_rpow_const hs.le).tendsto 0).const_mul c).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1

private lemma tsum_ofReal_two_inv_rpow_lt_top {ε : ℝ} (hε : 0 < ε) :
    (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ ε)) < ⊤ := by
  have hq0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
  have hq1 : (2 : ℝ)⁻¹ ^ ε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hterm : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ ε) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ε) * (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ε)) ^ k := fun k ↦ by
    rw [← ENNReal.ofReal_pow hq0.le, ← ENNReal.ofReal_mul hq0.le, ← pow_succ']
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ ε), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ← Real.rpow_natCast ((2 : ℝ)⁻¹), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_comm]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_))
  simpa [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hq1

private lemma exists_measurableSet_subset_of_mem_probMeasuresOn {X : Type*} [MeasurableSpace X]
    {E : Set X} {μ : Measure X} (hμ : μ ∈ probMeasuresOn E) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ E ∧ μ Bᶜ = 0 :=
  ⟨(toMeasurable μ Eᶜ)ᶜ, (measurableSet_toMeasurable μ Eᶜ).compl,
    compl_subset_comm.mp (subset_toMeasurable μ Eᶜ),
    by rw [compl_compl, measure_toMeasurable, hμ.2]⟩

private lemma exists_measurableSet_sublevel_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {B : Set X} (hB : MeasurableSet B) (hμB : 0 < μ B)
    {f : X → ℝ≥0∞} (hint : ∫⁻ x, f x ∂μ < ⊤) :
    ∃ M : ℝ, 0 < M ∧ 0 < μ (B ∩ {x | f x ≤ ENNReal.ofReal M}) := by
  by_contra! hzero
  have hnull : μ (B ∩ {x | f x < ⊤}) = 0 := by
    have hsub : B ∩ {x | f x < ⊤} ⊆ ⋃ n : ℕ, B ∩ {x | f x ≤ ENNReal.ofReal ((n : ℝ) + 1)} := by
      rintro x ⟨hxB, hxf⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hxf.ne
      exact mem_iUnion.mpr ⟨n, hxB, hn.le.trans <| by
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    exact measure_mono_null hsub <| measure_iUnion_null fun n ↦
      nonpos_iff_eq_zero.mp (hzero ((n : ℝ) + 1) (by positivity))
  have hae : ∀ᵐ x ∂(μ.restrict B), f x = ⊤ := by
    rw [ae_iff, Measure.restrict_apply' hB,
      show {x | ¬ f x = ⊤} ∩ B = B ∩ {x | f x < ⊤} by ext x; simp [lt_top_iff_ne_top, and_comm]]
    exact hnull
  exact hint.ne <| top_unique <| by
    calc (⊤ : ℝ≥0∞) = ⊤ * μ B := (ENNReal.top_mul hμB.ne').symm
      _ = ∫⁻ _ in B, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const B ⊤).symm
      _ = ∫⁻ x in B, f x ∂μ := (lintegral_congr_ae hae).symm
      _ ≤ ∫⁻ x, f x ∂μ := setLIntegral_le_lintegral B f

private lemma normalized_restrict_mem_probMeasuresOn {X : Type*} [MeasurableSpace X]
    {E E' : Set X} {μ : Measure X} [IsFiniteMeasure μ] (hE'_meas : MeasurableSet E')
    (hE'E : E' ⊆ E) (hE'_pos : 0 < μ E') :
    (μ E')⁻¹ • μ.restrict E' ∈ probMeasuresOn E :=
  ⟨⟨by simp [ENNReal.inv_mul_cancel hE'_pos.ne' (measure_ne_top μ E')]⟩,
    measure_mono_null (compl_subset_compl.mpr hE'E)
      (by simp [Measure.restrict_apply hE'_meas.compl])⟩

private lemma exists_sublevel_of_weighted_ballCorrelation_tsum {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) {s ε : ℝ}
    (hsum : (∑' k : ℕ, ENNReal.ofReal ((r k) ^ (ε - s)) * ballCorrelation μ (r k)) < ⊤) :
    ∃ E' : Set X, MeasurableSet E' ∧ E' ⊆ E ∧ 0 < μ E' ∧ ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ E', ∀ k : ℕ, μ (Metric.closedBall x (r k)) ≤ ENNReal.ofReal (M * (r k) ^ (s - ε)) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  let f : X → ℝ≥0∞ := fun x ↦
    ∑' k : ℕ, ENNReal.ofReal ((r k) ^ (ε - s)) * μ (Metric.closedBall x (r k))
  have hf_meas : Measurable f := Measurable.tsum fun k ↦
    (measurable_measure_closedBall μ _).const_mul _
  have hint : ∫⁻ x, f x ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ ((measurable_measure_closedBall μ _).const_mul _).aemeasurable]
    simpa only [lintegral_const_mul _ (measurable_measure_closedBall μ _), ← ballCorrelation_def]
  obtain ⟨B, hB_meas, hBE, hBc⟩ := exists_measurableSet_subset_of_mem_probMeasuresOn hμ
  have hμB : 0 < μ B := by
    rw [measure_eq_one_of_mem_probMeasuresOn ⟨hprob, hBc⟩]; exact zero_lt_one
  obtain ⟨M, hM_pos, hE'_pos⟩ := exists_measurableSet_sublevel_pos hB_meas hμB hint
  refine ⟨B ∩ {x | f x ≤ ENNReal.ofReal M}, hB_meas.inter (hf_meas measurableSet_Iic),
    inter_subset_left.trans hBE, hE'_pos, M, hM_pos, fun x hx k ↦ ?_⟩
  have hterm : ENNReal.ofReal ((r k) ^ (ε - s)) * μ (Metric.closedBall x (r k)) ≤
      ENNReal.ofReal M :=
    (le_tsum (fun j ↦ ENNReal.ofReal ((r j) ^ (ε - s)) * μ (Metric.closedBall x (r j))) k).trans
      hx.2
  calc μ (Metric.closedBall x (r k))
      = ENNReal.ofReal ((r k) ^ (s - ε)) *
          (ENNReal.ofReal ((r k) ^ (ε - s)) * μ (Metric.closedBall x (r k))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hr_pos k) _).le,
          ← Real.rpow_add (hr_pos k), show (s - ε) + (ε - s) = 0 by ring, Real.rpow_zero,
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((r k) ^ (s - ε)) * ENNReal.ofReal M := mul_le_mul_right hterm _
    _ = ENNReal.ofReal (M * (r k) ^ (s - ε)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hr_pos k) _).le, mul_comm]

private lemma normalized_restrict_closedBall_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {E' : Set X} (hE'_pos : 0 < μ E')
    {x : X} {r M t : ℝ} (hr : 0 < r)
    (hball : ∀ y ∈ E', μ (Metric.closedBall y (2 * r)) ≤ ENNReal.ofReal (M * (2 * r) ^ t)) :
    ((μ E')⁻¹ • μ.restrict E') (Metric.closedBall x r) ≤
      ENNReal.ofReal (((μ E')⁻¹.toReal * M * (2 : ℝ) ^ t) * r ^ t) := by
  rcases (Metric.closedBall x r ∩ E').eq_empty_or_nonempty with hemp | ⟨y, hyB, hyE'⟩
  · simp [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, hemp]
  · have hsub : Metric.closedBall x r ⊆ Metric.closedBall y (2 * r) := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hyB hz ⊢; linarith [dist_triangle z x y, dist_comm x y]
    calc ((μ E')⁻¹ • μ.restrict E') (Metric.closedBall x r)
        = (μ E')⁻¹ * μ (Metric.closedBall x r ∩ E') := by
          simp [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
      _ ≤ (μ E')⁻¹ * ENNReal.ofReal (M * (2 * r) ^ t) :=
          mul_le_mul_right ((measure_mono (inter_subset_left.trans hsub)).trans (hball y hyE')) _
      _ = ENNReal.ofReal ((μ E')⁻¹.toReal * (M * (2 * r) ^ t)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hE'_pos.ne')]
      _ = ENNReal.ofReal (((μ E')⁻¹.toReal * M * (2 : ℝ) ^ t) * r ^ t) := by
          congr 1; rw [Real.mul_rpow zero_le_two hr.le]; ring

end PrivateHelpers

/-! ### 1. Frostman Equivalence and Measure Frostman Dimension -/


section FrostmanEquivalence

private lemma isFrostmanMeasure_of_forall_closedBall_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ s)) :
    IsFrostmanMeasure μ s (ENNReal.ofReal c) 1 := by
  refine isFrostmanMeasure_of_closedBall_le (r₀ := 1) zero_lt_one ENNReal.ofReal_ne_top
    fun x r _ ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simpa using (measure_mono (Metric.closedBall_subset_closedBall zero_le_one)).trans
        (hball x 1 zero_lt_one)
    · simp only [ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hs_pos, mul_zero, nonpos_iff_eq_zero]
      exact nonpos_iff_eq_zero.mp <| ge_of_tendsto (tendsto_ofReal_mul_rpow_zero hs_pos) <|
        eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
          (measure_mono (Metric.closedBall_subset_closedBall hδ.le)).trans (hball x δ hδ)
  · have hr' : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    calc μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c * (r : ℝ) ^ s) := hball x r hr'
      _ = ENNReal.ofReal c * ENNReal.ofReal ((r : ℝ) ^ s) := ENNReal.ofReal_mul hc.le
      _ = ENNReal.ofReal c * (r : ℝ≥0∞) ^ s := by
          rw [← ENNReal.ofReal_rpow_of_pos hr', ENNReal.ofReal_coe_nnreal]

/-- Frostman's equivalence for analytic sets: for an analytic set
$E \subseteq \mathbb{R}^d$ and $s \ge 0$, there exists a probability measure
$\mu \in \mathcal{P}(E)$ satisfying a global $s$-Frostman bound if and only if
$\mathcal{H}^s(E) > 0$. -/
theorem exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) {s : ℝ} (hs : 0 ≤ s) :
    (∃ μ ∈ probMeasuresOn E, ∃ c : ℝ, 0 < c ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ s)) ↔ 0 < μH[s] E := by
  constructor
  · rintro ⟨μ, hμ, c, hc, hball⟩
    have hFrost := isFrostmanMeasure_of_forall_closedBall_le hs hc hball
    have hμE : μ E ≠ 0 := by rw [measure_eq_one_of_mem_probMeasuresOn hμ]; exact one_ne_zero
    exact pos_iff_ne_zero.mpr (hFrost.hausdorffMeasure_ne_zero hμE)
  · intro hpos
    obtain ⟨ν, C, hfin, hcompl, hνE, hFrost⟩ := exists_frostmanMeasure_of_analyticSet hs hE hpos
    have hνu_pos : 0 < ν Set.univ := hνE.trans_le (measure_mono (subset_univ E))
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := (ν Set.univ)⁻¹ • ν
    let C' : ℝ≥0∞ := (ν Set.univ)⁻¹ * C
    have hC'_top : C' ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hνu_pos.ne') hFrost.const_ne_top
    refine ⟨μ, ⟨⟨by simp [μ, ENNReal.inv_mul_cancel hνu_pos.ne' (measure_ne_top ν _)]⟩,
      by simp [μ, hcompl]⟩, C'.toReal + 1, by positivity, fun x r hr ↦ ?_⟩
    calc μ (Metric.closedBall x r) = (ν Set.univ)⁻¹ * ν (Metric.closedBall x r) := by simp [μ]
      _ ≤ C' * ENNReal.ofReal (r ^ s) := by
          rw [mul_assoc, ← ENNReal.ofReal_rpow_of_pos hr]
          exact mul_le_mul_right (hFrost.measure_closedBall_le_of_top x hr.le) _
      _ ≤ ENNReal.ofReal (C'.toReal + 1) * ENNReal.ofReal (r ^ s) := mul_le_mul_left
          ((ENNReal.ofReal_toReal hC'_top).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))) _
      _ = ENNReal.ofReal ((C'.toReal + 1) * r ^ s) := (ENNReal.ofReal_mul (by positivity)).symm

/-- Frostman's equivalence for Borel sets: for a Borel set
$E \subseteq \mathbb{R}^d$ and $s \ge 0$, there exists a probability measure
$\mu \in \mathcal{P}(E)$ satisfying a global $s$-Frostman bound if and only if
$\mathcal{H}^s(E) > 0$. -/
theorem exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) {s : ℝ} (hs : 0 ≤ s) :
    (∃ μ ∈ probMeasuresOn E, ∃ c : ℝ, 0 < c ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ s)) ↔ 0 < μH[s] E :=
  exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos_of_analyticSet hE.analyticSet hs

end FrostmanEquivalence

section MeasureFrostmanDim

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Power-law characterization of `frostmanDim`: for any finite measure $\mu$,
$\dim_{\mathrm{F}} \mu = \sup \{s \ge 0 : \exists c > 0,\; \forall x \in X,\;
\forall r \in (0, 1),\; \mu(\overline{B}(x, r)) \le c r^s\}$. -/
theorem frostmanDim_eq_iSup_exists_const (μ : Measure X) [IsFiniteMeasure μ] :
    frostmanDim μ =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ c : ℝ, 0 < c ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r < 1 →
          μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦ ?_
    rw [frostmanDim_def] at hs_lt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
      eventually_nhdsWithin_iff.mp (Filter.eventually_lt_of_lt_liminf hs_lt)
    let δ₀ : ℝ := min (δ / 2) (1 / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
    let c : ℝ := max 1 ((μ Set.univ).toReal / δ₀ ^ s)
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine le_iSup_of_le s <| le_iSup_of_le hs0.le <|
      le_iSup_of_le ⟨c, hc_pos, fun x r hr0 hr1 ↦ ?_⟩ le_rfl
    by_cases hrδ : r < δ₀
    · have hdist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith [hrδ.trans_le (min_le_left _ _)]
      refine (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1
        ((hδ hdist hr0).trans_le (iInf_le _ x))).le.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [le_max_left (1 : ℝ) ((μ Set.univ).toReal / δ₀ ^ s), Real.rpow_pos_of_pos hr0 s]
    · push Not at hrδ
      have hδ₀s : 0 < δ₀ ^ s := Real.rpow_pos_of_pos hδ₀_pos s
      have hμ_le : (μ Set.univ).toReal ≤ c * r ^ s :=
        (div_mul_cancel₀ _ hδ₀s.ne').symm.trans_le <|
          mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hδ₀_pos.le hrδ hs0.le) hδ₀s.le hc_pos.le
      exact (measure_mono (subset_univ _)).trans <| by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
        exact ENNReal.ofReal_le_ofReal hμ_le
  · refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun ⟨c, hc, hball⟩ ↦
      ofReal_le_of_forall_pos_lt fun t _ hts ↦ ?_
    rw [frostmanDim_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_mul_rpow_le_rpow hc hts] with
      r ⟨hr0, hr1⟩ hpow
    exact le_iInf fun x ↦ ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 <|
      (hball x r hr0 hr1).trans (ENNReal.ofReal_le_ofReal hpow)

/-- For any probability measure $\mu$ on a pseudometric measurable space,
$\dim_{\mathrm{F}} \mu \le \underline{\dim}_{\mathrm{C}} \mu$. -/
theorem frostmanDim_le_lowerCorrelationDim (μ : Measure X) [IsProbabilityMeasure μ] :
    frostmanDim μ ≤ lowerCorrelationDim μ := by
  rw [frostmanDim_def, lowerCorrelationDim_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  refine le_of_forall_pos_ofReal_lt fun s _ hs_lt ↦ ?_
  refine ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 ?_
  rw [ballCorrelation_def]
  calc ∫⁻ x, μ (Metric.closedBall x r) ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (r ^ s) ∂μ := lintegral_mono fun x ↦
        (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 (hs_lt.trans_le (iInf_le _ x))).le
    _ = ENNReal.ofReal (r ^ s) := by simp

/-- For any probability measure $\mu$ on a pseudometric measurable space,
$\dim_{\mathrm{F}} \mu \le \overline{\dim}_{\mathrm{C}} \mu$. -/
theorem frostmanDim_le_upperCorrelationDim (μ : Measure X) [IsProbabilityMeasure μ] :
    frostmanDim μ ≤ upperCorrelationDim μ :=
  (frostmanDim_le_lowerCorrelationDim μ).trans (lowerCorrelationDim_le_upperCorrelationDim μ)

end MeasureFrostmanDim


/-! ### 2. Frostman Characterization of Hausdorff Dimension -/


section FrostmanDimH

private lemma liminf_iInf_mem_le_dimH {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} {μ : Measure X} (hμ : μ ∈ probMeasuresOn E) :
    Filter.liminf (fun r : ℝ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) ≤
      dimH E := by
  refine le_of_forall_pos_ofReal_lt fun s _ hs_lt ↦ ?_
  have hμE : μ E ≠ 0 := by rw [measure_eq_one_of_mem_probMeasuresOn hμ]; exact one_ne_zero
  refine ofReal_le_dimH_of_eventually_measure_closedBall_le hμE fun x hx ↦ ?_
  filter_upwards [Filter.eventually_lt_of_lt_liminf hs_lt, Ioo_mem_nhdsGT zero_lt_one] with
    r hr ⟨hr0, hr1⟩
  exact (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 (hr.trans_le (iInf₂_le x hx))).le

private lemma dimH_le_iSup_frostmanDim_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E ≤ ⨆ μ ∈ probMeasuresOn E, frostmanDim μ := by
  refine le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦ ?_
  obtain ⟨μ, hμ, c, hc, hball⟩ :=
    (exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos_of_analyticSet hE hs0.le).mpr
      (hausdorffMeasure_pos_of_ofReal_lt_dimH hs0.le hs_lt)
  have : IsProbabilityMeasure μ := hμ.1
  refine le_iSup₂_of_le μ hμ ?_
  rw [frostmanDim_eq_iSup_exists_const]
  exact le_iSup_of_le s <| le_iSup_of_le hs0.le <|
    le_iSup_of_le ⟨c, hc, fun x r hr0 _ ↦ hball x r hr0⟩ le_rfl

/-- Frostman characterization of Hausdorff dimension via `frostmanDim` for analytic sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_iSup_frostmanDim_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E = ⨆ μ ∈ probMeasuresOn E, frostmanDim μ :=
  le_antisymm (dimH_le_iSup_frostmanDim_of_analyticSet hE) <| iSup₂_le fun _ hμ ↦
    (Filter.liminf_le_liminf <| Eventually.of_forall fun _ ↦ le_iInf₂ fun x _ ↦ iInf_le _ x).trans
      (liminf_iInf_mem_le_dimH hμ)

/-- Frostman characterization of Hausdorff dimension via `frostmanDim` for Borel sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_iSup_frostmanDim {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) : dimH E = ⨆ μ ∈ probMeasuresOn E, frostmanDim μ :=
  dimH_eq_iSup_frostmanDim_of_analyticSet hE.analyticSet

/-- Frostman characterization of Hausdorff dimension for analytic sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_iSup_liminf_iInf_mem_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E = ⨆ μ ∈ probMeasuresOn E,
      Filter.liminf (fun r : ℝ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) :=
  le_antisymm ((dimH_le_iSup_frostmanDim_of_analyticSet hE).trans <| iSup₂_mono fun _ _ ↦
    Filter.liminf_le_liminf <| Eventually.of_forall fun _ ↦ le_iInf₂ fun x _ ↦ iInf_le _ x)
    (iSup₂_le fun _ hμ ↦ liminf_iInf_mem_le_dimH hμ)

/-- Frostman characterization of Hausdorff dimension for Borel sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_iSup_liminf_iInf_mem {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    dimH E = ⨆ μ ∈ probMeasuresOn E,
      Filter.liminf (fun r : ℝ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) :=
  dimH_eq_iSup_liminf_iInf_mem_of_analyticSet hE.analyticSet

end FrostmanDimH


/-! ### 3. Dyadic-Sum Extraction and Lower Correlation Dimension Equals Hausdorff Dimension -/


section DyadicExtraction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Dyadic-sum Frostman extraction: if $\mu \in \mathcal{P}(E)$ satisfies
$\int \mu(\overline{B}(x, r)) \, \mathrm{d}\mu(x) \le c r^s$ for all $r \in (0, 1]$, then for every
$0 < \varepsilon \le s$ there exist a Borel subset $E' \subseteq E$ with $\mu(E') > 0$ and $c' > 0$
such that $\mu(\overline{B}(x, r)) \le c' r^{s - \varepsilon}$ for all $x \in E'$ and $r > 0$. -/
theorem exists_measurableSet_subset_frostman_of_ballCorrelation_le {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) {c s ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hεs : ε ≤ s)
    (hcorr : ∀ r : ℝ, 0 < r → r ≤ 1 → ballCorrelation μ r ≤ ENNReal.ofReal (c * r ^ s)) :
    ∃ E' : Set X, MeasurableSet E' ∧ E' ⊆ E ∧ 0 < μ E' ∧
      ∃ c' : ℝ, 0 < c' ∧ ∀ x ∈ E', ∀ r : ℝ, 0 < r →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c' * r ^ (s - ε)) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hsum : (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (ε - s)) *
      ballCorrelation μ ((2 : ℝ)⁻¹ ^ (k + 1))) < ⊤ :=
    (tsum_le_tsum (g := fun k : ℕ ↦ ENNReal.ofReal c * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ ε))
      fun k ↦ by
        have hr0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
        refine (mul_le_mul_right (hcorr _ hr0 (pow_le_one₀ (by positivity) (by norm_num)))
          _).trans_eq ?_
        dsimp only; rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr0 _).le,
          ← ENNReal.ofReal_mul hc.le, mul_left_comm, ← Real.rpow_add hr0,
          sub_add_cancel]).trans_lt <| by
            rw [ENNReal.tsum_mul_left]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_ofReal_two_inv_rpow_lt_top hε)
  obtain ⟨E', hE'_meas, hE'E, hE'_pos, M, hM_pos, hball_k⟩ :=
    exists_sublevel_of_weighted_ballCorrelation_tsum hμ (fun k ↦ by positivity) hsum
  let c' : ℝ := max (M * (2 : ℝ) ^ (s - ε)) ((2 : ℝ) ^ (s - ε))
  have hc'_pos : 0 < c' := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_right _ _)
  refine ⟨E', hE'_meas, hE'E, hE'_pos, c', hc'_pos, fun x hx r hr0 ↦ ?_⟩
  have ht_nonneg : 0 ≤ s - ε := sub_nonneg.mpr hεs
  by_cases hr_half : (2 : ℝ)⁻¹ ≤ r
  · have h1 : 1 ≤ c' * r ^ (s - ε) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (s - ε) * ((2 : ℝ)⁻¹) ^ (s - ε) := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num), mul_inv_cancel₀ two_ne_zero,
              Real.one_rpow]
        _ ≤ c' * r ^ (s - ε) := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow (by norm_num) hr_half ht_nonneg) (by positivity) hc'_pos.le
    exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
  · push Not at hr_half
    have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) ≤ r :=
      let ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hr0)).exists
      ⟨m, hm.le⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_le : (2 : ℝ)⁻¹ ^ (m + 1) ≤ r := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hm0; have := Nat.eq_zero_of_not_pos hm0; rw [this, zero_add, pow_one] at hm_le
      linarith
    have hr_lt : r < (2 : ℝ)⁻¹ ^ (m - 1 + 1) := by
      have hmin := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one); push Not at hmin; exact hmin
    have hpow_step : M * ((2 : ℝ)⁻¹ ^ (m - 1 + 1)) ^ (s - ε) ≤ c' * r ^ (s - ε) := by
      rw [show (2 : ℝ)⁻¹ ^ (m - 1 + 1) = 2 * ((2 : ℝ)⁻¹ ^ (m + 1)) by
        rw [Nat.sub_add_cancel hm_pos, pow_succ]; ring, Real.mul_rpow zero_le_two (by positivity),
        ← mul_assoc]
      exact mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (by positivity) hm_le ht_nonneg) (by positivity) hc'_pos.le
    exact (measure_mono (Metric.closedBall_subset_closedBall hr_lt.le)).trans <|
      (hball_k x hx (m - 1)).trans (ENNReal.ofReal_le_ofReal hpow_step)

/-- Normalized Frostman probability measure extracted from a ball-correlation power-law bound. -/
theorem exists_probMeasuresOn_frostman_of_ballCorrelation_le {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) {c s ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hεs : ε ≤ s)
    (hcorr : ∀ r : ℝ, 0 < r → r ≤ 1 → ballCorrelation μ r ≤ ENNReal.ofReal (c * r ^ s)) :
    ∃ ν ∈ probMeasuresOn E, ∃ c' : ℝ, 0 < c' ∧
      ∀ x : X, ∀ r : ℝ, 0 < r →
        ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c' * r ^ (s - ε)) := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨E', hE'_meas, hE'E, hE'_pos, c', hc'_pos, hball⟩ :=
    exists_measurableSet_subset_frostman_of_ballCorrelation_le hμ hc hε hεs hcorr
  have hinv : 0 < (μ E')⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E'))
      (ENNReal.inv_ne_top.mpr hE'_pos.ne')
  exact ⟨(μ E')⁻¹ • μ.restrict E', normalized_restrict_mem_probMeasuresOn hE'_meas hE'E hE'_pos,
    (μ E')⁻¹.toReal * c' * (2 : ℝ) ^ (s - ε), by positivity, fun x r hr ↦
      normalized_restrict_closedBall_le hE'_pos hr fun y hy ↦ hball y hy (2 * r) (by linarith)⟩

end DyadicExtraction



section LowerCorrDimH

/-- On any Borel metric space, $\underline{\dim}_{\mathrm{C}} E \le \dim_{\mathrm{H}} E$ for
every subset $E \subseteq X$. -/
theorem lowerCorrelationDimSet_le_dimH {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (E : Set X) :
    lowerCorrelationDimSet E ≤ dimH E := by
  rw [lowerCorrelationDimSet_def]
  refine iSup₂_le fun μ hμ ↦ le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦
    ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ ?_
  have : IsProbabilityMeasure μ := hμ.1
  rw [lowerCorrelationDim_def] at hs_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
    eventually_nhdsWithin_iff.mp (Filter.eventually_lt_of_lt_liminf hs_lt)
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
  let c : ℝ := max 1 (δ₀ ^ (-s))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcorr : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ballCorrelation μ r ≤ ENNReal.ofReal (c * r ^ s) := fun r hr0 _ ↦ by
    by_cases hrδ : r < δ₀
    · have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith [hrδ.trans_le (min_le_left _ _)]
      refine (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 (hrδ.trans_le ((min_le_right _ _).trans
        (by norm_num))) (hδ hr_dist hr0)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [le_max_left (1 : ℝ) (δ₀ ^ (-s)), Real.rpow_pos_of_pos hr0 s]
    · push Not at hrδ
      have h1 : 1 ≤ c * r ^ s :=
        (by rw [← Real.rpow_add hδ₀_pos, neg_add_cancel, Real.rpow_zero] :
          (1 : ℝ) = δ₀ ^ (-s) * δ₀ ^ s).trans_le <| mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow hδ₀_pos.le hrδ hs0.le) (by positivity) hc_pos.le
      exact (ballCorrelation_le_one μ r).trans <| by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  obtain ⟨E', _, hE'E, hE'_pos, c', hc'_pos, hball⟩ :=
    exists_measurableSet_subset_frostman_of_ballCorrelation_le hμ hc_pos (sub_pos.mpr hts)
      (by linarith) hcorr
  rw [show s - (s - t) = t by ring] at hball
  exact (ofReal_le_dimH_of_eventually_measure_closedBall_le_mul hE'_pos.ne'
    fun x hx ↦ ⟨c', hc'_pos, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦
      hball x hx r hr⟩).trans (dimH_mono hE'E)

/-- Hausdorff dimension equals lower correlation dimension for analytic sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_lowerCorrelationDimSet_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E = lowerCorrelationDimSet E :=
  le_antisymm (by
    rw [dimH_eq_iSup_frostmanDim_of_analyticSet hE, lowerCorrelationDimSet_def]
    exact iSup₂_mono fun μ hμ ↦ @frostmanDim_le_lowerCorrelationDim _ _ _ μ hμ.1)
    (lowerCorrelationDimSet_le_dimH E)

/-- Hausdorff dimension equals lower correlation dimension for Borel sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_lowerCorrelationDimSet {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) : dimH E = lowerCorrelationDimSet E :=
  dimH_eq_lowerCorrelationDimSet_of_analyticSet hE.analyticSet

end LowerCorrDimH


/-! ### 4. Riesz $s$-Energy Characterization -/


section RieszEnergy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Correlation-energy inequality: for any `SFinite` Borel measure $\mu$ on
a second-countable pseudometric space and $s > 0$, $r > 0$,
$\int \mu(\overline{B}(x, r)) \, \mathrm{d}\mu(x) \le r^s \mathcal{E}_s(\mu)$. -/
theorem ballCorrelation_le_rpow_mul_rieszEnergy [SecondCountableTopology X] [OpensMeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ballCorrelation μ r ≤ ENNReal.ofReal (r ^ s) * rieszEnergy μ s := by
  have hmeas : MeasurableSet {p : X × X | dist p.1 p.2 ≤ r} :=
    (isClosed_le continuous_dist continuous_const).measurableSet
  rw [ballCorrelation_eq_prod μ r, rieszEnergy_def]
  have h1 : ENNReal.ofReal (r ^ (-s)) * (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ r} ≤
      ∫⁻ p : X × X, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) :=
    (setLIntegral_const _ _).symm.trans_le <| (setLIntegral_mono' hmeas fun p hp ↦ by
      rw [← ENNReal.ofReal_rpow_of_pos hr, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (edist_dist p.1 p.2 ▸ ENNReal.ofReal_le_ofReal hp) hs.le)).trans
      (setLIntegral_le_lintegral _ _)
  calc (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ r}
      = ENNReal.ofReal (r ^ s) *
          (ENNReal.ofReal (r ^ (-s)) * (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ r}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr s).le,
          ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (r ^ s) * ∫⁻ p : X × X, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) :=
        mul_le_mul_right h1 _

/-- Finite Riesz $s$-energy implies $\mathrm{ofReal}(s) \le \underline{\dim}_{\mathrm{C}} \mu$. -/
theorem ofReal_le_lowerCorrelationDim_of_rieszEnergy_lt_top [SecondCountableTopology X]
    [OpensMeasurableSpace X] {μ : Measure X} [SFinite μ] {s : ℝ} (hs : 0 ≤ s)
    (hE : rieszEnergy μ s < ⊤) : ENNReal.ofReal s ≤ lowerCorrelationDim μ := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  refine ofReal_le_of_forall_pos_lt fun t _ hts ↦ ?_
  rw [lowerCorrelationDim_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  let C : ℝ := (rieszEnergy μ s).toReal + 1
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    eventually_mul_rpow_le_rpow (c := C) (by positivity) hts] with r ⟨hr0, hr1⟩ hpow
  refine ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 <|
    (ballCorrelation_le_rpow_mul_rieszEnergy μ hs_pos hr0).trans <|
      (mul_le_mul_right ((ENNReal.ofReal_toReal hE.ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal (show (rieszEnergy μ s).toReal ≤ C by dsimp [C]; linarith)))
        _).trans <| by
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr0 s).le, mul_comm]
        exact ENNReal.ofReal_le_ofReal hpow

/-- Frostman-to-Riesz-energy bound: if a probability measure $\mu$ satisfies
$\mu(\overline{B}(x, r)) \le c r^t$ for all $x \in X$ and $r > 0$, and $0 < s < t$, then
$\mathcal{E}_s(\mu) < \infty$. -/
theorem rieszEnergy_lt_top_of_frostman [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {c s t : ℝ} (hc : 0 < c) (hs : 0 < s) (hst : s < t)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ t)) :
    rieszEnergy μ s < ⊤ := by
  have hdiag : (μ.prod μ) {p : X × X | dist p.1 p.2 = 0} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_dist continuous_const).measurableSet]
    have h0 : ∀ x : X, μ (Prod.mk x ⁻¹' {p : X × X | dist p.1 p.2 = 0}) = 0 := fun x ↦
      nonpos_iff_eq_zero.mp <| ge_of_tendsto (tendsto_ofReal_mul_rpow_zero (hs.trans hst)) <|
        eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦
          (measure_mono (show Prod.mk x ⁻¹' {p : X × X | dist p.1 p.2 = 0} ⊆ Metric.closedBall x r
            from fun y (hy : dist x y = 0) ↦ by
              rw [Metric.mem_closedBall, dist_comm, hy]; exact hr.le)).trans (hball x r hr)
    simp_rw [h0]; simp
  let A : ℕ → Set (X × X) := fun k ↦
    {p : X × X | (2 : ℝ)⁻¹ ^ (k + 1) < dist p.1 p.2 ∧ dist p.1 p.2 ≤ (2 : ℝ)⁻¹ ^ k}
  let B : Set (X × X) := {p : X × X | 1 < dist p.1 p.2}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦
    (isOpen_lt continuous_const continuous_dist).measurableSet.inter
      (isClosed_le continuous_dist continuous_const).measurableSet
  have hB_m : MeasurableSet B := (isOpen_lt continuous_const continuous_dist).measurableSet
  have hae : ∀ᵐ p ∂(μ.prod μ), edist p.1 p.2 ^ (-s) ≤ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p +
      ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s))) p := by
    refine (by simp only [ae_iff, not_not]; exact hdiag :
      ∀ᵐ p ∂(μ.prod μ), dist p.1 p.2 ≠ 0).mono fun p hp0 ↦ ?_
    have hd_pos : 0 < dist p.1 p.2 := lt_of_le_of_ne dist_nonneg (Ne.symm hp0)
    by_cases h1 : 1 < dist p.1 p.2
    · refine le_trans ?_ le_self_add
      rw [indicator_of_mem h1, edist_dist, ENNReal.rpow_neg]
      exact ENNReal.inv_le_one.mpr <| by
        simpa [ENNReal.ofReal_one] using
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1.le) hs.le
    · push Not at h1
      have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < dist p.1 p.2 :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
          (gt_mem_nhds hd_pos)).exists
      classical
      let m : ℕ := Nat.find hex
      have hm_lt : (2 : ℝ)⁻¹ ^ m < dist p.1 p.2 := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hm0; have := Nat.eq_zero_of_not_pos hm0; rw [this, pow_zero] at hm_lt; linarith
      have hpA : p ∈ A (m - 1) := ⟨by rwa [Nat.sub_add_cancel hm_pos], by
        have hmin := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one); push Not at hmin; exact hmin⟩
      refine le_trans ?_ (le_add_self.trans' (le_tsum (fun j : ℕ ↦
        (A j).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-s))) p) (m - 1)))
      rw [indicator_of_mem hpA, edist_dist, ← ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpA.1.le) hs.le)
  rw [rieszEnergy_def]
  calc ∫⁻ p : X × X, edist p.1 p.2 ^ (-s) ∂(μ.prod μ)
      ≤ ∫⁻ p : X × X, (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p +
          ∑' k : ℕ, (A k).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s))) p) ∂(μ.prod μ) :=
        lintegral_mono_ae hae
    _ = (μ.prod μ) B + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s)) *
          (μ.prod μ) (A k) := by
        rw [lintegral_add_left (measurable_const.indicator hB_m), lintegral_indicator hB_m,
          setLIntegral_one,
          lintegral_tsum fun k ↦ (measurable_const.indicator (hA_m k)).aemeasurable]
        simp_rw [lintegral_indicator (hA_m _), setLIntegral_const]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top _ B, by
        have hterm : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s)) * (μ.prod μ) (A k) ≤
            ENNReal.ofReal (c * (2 : ℝ) ^ t) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - s)) :=
          fun k ↦ by
            have hA_le : (μ.prod μ) (A k) ≤ ENNReal.ofReal (c * ((2 : ℝ)⁻¹ ^ k) ^ t) :=
              (measure_mono (show A k ⊆ {p : X × X | dist p.1 p.2 ≤ (2 : ℝ)⁻¹ ^ k} from
                fun _ hp ↦ hp.2)).trans <|
                (ballCorrelation_eq_prod μ ((2 : ℝ)⁻¹ ^ k)).symm.trans_le <|
                  (lintegral_mono fun x ↦ hball x ((2 : ℝ)⁻¹ ^ k) (by positivity)).trans_eq
                    (by simp)
            refine (mul_le_mul_right hA_le _).trans_eq ?_
            have hr0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr0 _).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show (2 : ℝ)⁻¹ ^ k = 2 * ((2 : ℝ)⁻¹ ^ (k + 1)) by rw [pow_succ]; ring,
              Real.mul_rpow zero_le_two hr0.le, sub_eq_add_neg, Real.rpow_add hr0]
            ring
        exact (tsum_le_tsum hterm).trans_lt <| by
          rw [ENNReal.tsum_mul_left]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (tsum_ofReal_two_inv_rpow_lt_top (sub_pos.mpr hst))⟩

end RieszEnergy



section RieszEnergyDim

/-- Riesz $s$-energy characterization of Hausdorff dimension for analytic sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_iSup_rieszEnergy_lt_top_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E = ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ μ ∈ probMeasuresOn E, rieszEnergy μ s < ⊤),
      ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦ ?_
    obtain ⟨t, hst, ht_lt⟩ := exists_btwn_of_ofReal_lt hs_lt
    have ht0 : 0 < t := hs0.trans hst
    obtain ⟨μ, hμ, c, hc, hball⟩ :=
      (exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos_of_analyticSet hE ht0.le).mpr
        (hausdorffMeasure_pos_of_ofReal_lt_dimH ht0.le ht_lt)
    have : IsProbabilityMeasure μ := hμ.1
    exact le_iSup_of_le s <| le_iSup_of_le hs0.le <|
      le_iSup_of_le ⟨μ, hμ, rieszEnergy_lt_top_of_frostman hc hs0 hst hball⟩ le_rfl
  · refine iSup_le fun s ↦ iSup_le fun hs0 ↦ iSup_le fun ⟨μ, hμ, hE_lt⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    rw [dimH_eq_lowerCorrelationDimSet_of_analyticSet hE, lowerCorrelationDimSet_def]
    exact le_iSup₂_of_le μ hμ (ofReal_le_lowerCorrelationDim_of_rieszEnergy_lt_top hs0 hE_lt)

/-- Riesz $s$-energy characterization of Hausdorff dimension for Borel sets
$E \subseteq \mathbb{R}^d$. -/
theorem dimH_eq_iSup_rieszEnergy_lt_top {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    dimH E = ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ μ ∈ probMeasuresOn E, rieszEnergy μ s < ⊤),
      ENNReal.ofReal s := dimH_eq_iSup_rieszEnergy_lt_top_of_analyticSet hE.analyticSet

/-- Riesz $s$-energy characterization of lower correlation dimension for analytic sets
$E \subseteq \mathbb{R}^d$. -/
theorem lowerCorrelationDimSet_eq_iSup_rieszEnergy_lt_top_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    lowerCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ μ ∈ probMeasuresOn E, rieszEnergy μ s < ⊤), ENNReal.ofReal s :=
  (dimH_eq_lowerCorrelationDimSet_of_analyticSet hE).symm.trans
    (dimH_eq_iSup_rieszEnergy_lt_top_of_analyticSet hE)

/-- Riesz $s$-energy characterization of lower correlation dimension for Borel sets
$E \subseteq \mathbb{R}^d$. -/
theorem lowerCorrelationDimSet_eq_iSup_rieszEnergy_lt_top {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    lowerCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ μ ∈ probMeasuresOn E, rieszEnergy μ s < ⊤), ENNReal.ofReal s :=
  lowerCorrelationDimSet_eq_iSup_rieszEnergy_lt_top_of_analyticSet hE.analyticSet

end RieszEnergyDim


end Papers.arxiv_2505_21217
