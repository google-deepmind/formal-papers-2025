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

public import Papers.arxiv_2505_21217.Correlation

/-!
# Upper Correlation Dimension, Countable Stability, and Isometry Invariance

This module formalizes Section 2.1.2 of Falconer and Zhang's study of Frostman-type
characterizations of fractal dimensions: Proposition 2.1's five equivalent characterizations of
upper correlation dimension, countable union stability, isometry invariance of correlation and
modified box dimensions, and a separation witness $\overline{\dim}_{\mathrm{C}} \mu = 0 < 1
\le \underline{\dim}_{\mathrm{M}} \mu$ on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- **Upper correlation dimension characterizations (Proposition 2.1)**:
  `upperCorrelationDimSet_eq_iInf_eventually_ge`,
  `upperCorrelationDimSet_eq_iSup_exists_ballCorrelation_le`,
  `upperCorrelationDimSet_eq_iSup_exists_closedBall_le`,
  `upperCorrelationDimSet_eq_iSup_exists_dyadicCube_le`,
  `upperCorrelationDimSet_eq_iSup_limsup_iInf_mem`.
- **Union stability, isometry invariance, and separation witness**:
  `lowerCorrelationDimSet_iUnion_of_measurableSet`,
  `lowerCorrelationDimSet_union_of_measurableSet`,
  `upperCorrelationDimSet_iUnion_of_measurableSet`,
  `upperCorrelationDimSet_union_of_measurableSet`, `lowerCorrelationDimSet_image_of_isometry`,
  `upperCorrelationDimSet_image_of_isometry`, `modifiedLowerBoxDim_image_of_isometry`,
  `modifiedUpperBoxDim_image_of_isometry`,
  `exists_upperCorrelationDim_lt_lowerMinkowskiDimMeasure_euclideanOne`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §2.1.2:
- `\label{cordim}`, `\label{cd1}`–`\label{cd4}`, remark (ll. 285–305).
- Separation witness half 1 (l. 315):
  `exists_upperCorrelationDim_lt_lowerMinkowskiDimMeasure_euclideanOne`.

## Formalization notes

- Section 2.1 (line 317): `lowerMinkowskiDimMeasure` restricts the supremum to
  $x \in \mu.\mathrm{support}$; see `Defs.lean`, `ErrataCounterexamples.lean`, and
  `README.md#formalization-notes`.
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

/-! ### 5. Proposition 2.1: Characterizations of Upper Correlation Dimension -/


section UpperCorrelationDimChar

private lemma exists_strictAnti_geom_seq {P : ℝ → Prop}
    (hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, P r) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ k, r k < 1) ∧ (∀ k, r (k + 1) ≤ r k / 2) ∧ ∀ k, P (r k) := by
  have hex : ∀ δ : ℝ, 0 < δ → ∃ y : ℝ, 0 < y ∧ y < δ ∧ P y := fun δ hδ ↦
    let ⟨y, hyP, hy0, hyδ⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists
    ⟨y, hy0, hyδ, hyP⟩
  let step : {y : ℝ // 0 < y ∧ y < 1 ∧ P y} → {y : ℝ // 0 < y ∧ y < 1 ∧ P y} := fun y ↦
    let h := hex (min (y.1 / 2) 1) (lt_min (half_pos y.2.1) zero_lt_one)
    ⟨Classical.choose h, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2.1.trans_le (min_le_right _ _), (Classical.choose_spec h).2.2⟩
  let h0 := hex 1 zero_lt_one
  let seq : ℕ → {y : ℝ // 0 < y ∧ y < 1 ∧ P y} :=
    Nat.rec ⟨_, (Classical.choose_spec h0).1, (Classical.choose_spec h0).2.1,
      (Classical.choose_spec h0).2.2⟩ (fun _ y ↦ step y)
  let r : ℕ → ℝ := fun k ↦ (seq k).1
  have hr_half : ∀ k, r (k + 1) ≤ r k / 2 := fun k ↦
    ((Classical.choose_spec (hex (min ((seq k).1 / 2) 1)
      (lt_min (half_pos (seq k).2.1) zero_lt_one))).2.1.trans_le (min_le_left _ _)).le
  have hr_le : ∀ k, r k ≤ r 0 * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => calc r (k + 1) ≤ r k / 2 := hr_half k
        _ ≤ (r 0 * (2 : ℝ)⁻¹ ^ k) / 2 := by linarith
        _ = r 0 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring
  exact ⟨r, strictAnti_nat_of_succ_lt fun k ↦ (hr_half k).trans_lt (half_lt_self (seq k).2.1),
    fun k ↦ (seq k).2.1, squeeze_zero (fun k ↦ (seq k).2.1.le) hr_le <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (r 0),
    fun k ↦ (seq k).2.2.1, hr_half, fun k ↦ (seq k).2.2.2⟩

private lemma exists_strictMono_nat_of_tendsto_atTop {g : ℕ → ℕ}
    (hg_tend : Tendsto g atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (g ∘ φ) := by
  let next : ℕ → ℕ := fun m ↦
    Classical.choose ((eventually_gt_atTop m).and (hg_tend.eventually_gt_atTop (g m))).exists
  let φ : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ m ↦ next m) k
  have hstep : ∀ k, φ k < φ (k + 1) ∧ g (φ k) < g (φ (k + 1)) := fun k ↦
    Classical.choose_spec
      ((eventually_gt_atTop (φ k)).and (hg_tend.eventually_gt_atTop (g (φ k)))).exists
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hstep k).1,
    strictMono_nat_of_lt_succ fun k ↦ (hstep k).2⟩

private lemma exists_closedBall_seq_of_ballCorrelation_seq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Tendsto r atTop (𝓝 0)) (hr_half : ∀ k, r (k + 1) ≤ r k / 2)
    {s t : ℝ} (hts : t < s)
    (hcorr : ∀ k, ballCorrelation μ (r k) ≤ ENNReal.ofReal ((r k) ^ s)) :
    ∃ ν ∈ probMeasuresOn E, ∃ ρ : ℕ → ℝ,
      StrictAnti ρ ∧ (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ∀ k, ∀ x : X, ν (Metric.closedBall x (ρ k)) ≤ ENNReal.ofReal ((ρ k) ^ t) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  let ε : ℝ := (s - t) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hr_geom : ∀ k, r k ≤ r 0 * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => calc r (k + 1) ≤ r k / 2 := hr_half k
        _ ≤ (r 0 * (2 : ℝ)⁻¹ ^ k) / 2 := by linarith
        _ = r 0 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring
  have hsum : (∑' k : ℕ, ENNReal.ofReal ((r k) ^ (ε - s)) * ballCorrelation μ (r k)) < ⊤ := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal ((r k) ^ (ε - s)) * ballCorrelation μ (r k) ≤
        ENNReal.ofReal ((2 * r 0) ^ ε) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ ε) := fun k ↦ by
      refine (mul_le_mul_right (hcorr k) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hr_pos k) _).le,
        ← Real.rpow_add (hr_pos k), sub_add_cancel,
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by linarith [hr_pos 0]) ε).le,
        ← Real.mul_rpow (by linarith [hr_pos 0]) (by positivity)]
      exact ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow (hr_pos k).le
        ((hr_geom k).trans_eq (by rw [pow_succ]; ring)) hε.le
    exact (tsum_le_tsum hterm).trans_lt <| by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_ofReal_two_inv_rpow_lt_top hε)
  obtain ⟨E', hE'_meas, hE'E, hE'_pos, M, hM_pos, hball_k⟩ :=
    exists_sublevel_of_weighted_ballCorrelation_tsum hμ hr_pos hsum
  have hc_pos : 0 < (μ E')⁻¹.toReal * M * (2 : ℝ) ^ (s - ε) := by
    have := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E'))
      (ENNReal.inv_ne_top.mpr hE'_pos.ne')
    positivity
  have hρ_tend : Tendsto (fun k ↦ r k / 2) atTop (𝓝 0) := by simpa using hr_tend.div_const 2
  have hρ_nhds : Tendsto (fun k ↦ r k / 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend <|
      Eventually.of_forall fun k ↦ half_pos (hr_pos k)
  obtain ⟨K, hK⟩ := eventually_atTop.mp <|
    hρ_nhds.eventually (eventually_mul_rpow_le_rpow (t := t) (s := s - ε) hc_pos
      (by dsimp [ε]; linarith))
  let ρ : ℕ → ℝ := fun k ↦ r (k + K) / 2
  have hρ_anti : StrictAnti ρ := strictAnti_nat_of_succ_lt fun k ↦
    div_lt_div_of_pos_right (by simpa [Nat.add_right_comm] using
      (hr_half (k + K)).trans_lt (half_lt_self (hr_pos (k + K)))) two_pos
  refine ⟨(μ E')⁻¹ • μ.restrict E', normalized_restrict_mem_probMeasuresOn hE'_meas hE'E hE'_pos,
    ρ, hρ_anti, fun k ↦ half_pos (hr_pos _), hρ_tend.comp (tendsto_add_atTop_nat K), fun k x ↦ ?_⟩
  refine (normalized_restrict_closedBall_le hE'_pos (half_pos (hr_pos _)) fun y hy ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal (hK (k + K) (Nat.le_add_left K k)))
  rw [show 2 * ρ k = r (k + K) by change 2 * (r (k + K) / 2) = r (k + K); ring]
  exact hball_k y hy (k + K)

/-- For any subset $E$ of a pseudometric
measurable space, $\overline{\dim}_{\mathrm{C}} E$ equals the infimum of $s \ge 0$ such that every
$\mu \in \mathcal{P}(E)$ eventually satisfies $\int \mu(\overline{B}(x, r))\,\mathrm{d}\mu(x) \ge
r^s$ as $r \to 0^+$. -/
theorem upperCorrelationDimSet_eq_iInf_eventually_ge {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (E : Set X) :
    upperCorrelationDimSet E =
      ⨅ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∀ μ ∈ probMeasuresOn E,
          ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ s) ≤ ballCorrelation μ r),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ le_iInf fun _ ↦ le_iInf fun hall ↦ ?_
    rw [upperCorrelationDimSet_def]; refine iSup₂_le fun μ hμ ↦ ?_
    rw [upperCorrelationDim_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hall μ hμ, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
    exact scaleLogRatio_le_ofReal_of_rpow_le hr0 hr1 hr
  · refine le_of_forall_pos_lt_ofReal fun s hs0 hlt ↦
      iInf_le_of_le s <| iInf_le_of_le hs0.le <| iInf_le_of_le (fun μ hμ ↦ ?_) le_rfl
    rw [upperCorrelationDimSet_def] at hlt
    have hμ_lt : Filter.limsup (fun r ↦ scaleLogRatio (ballCorrelation μ r) r) (𝓝[>] 0) <
        ENNReal.ofReal s := (le_iSup₂ (f := fun μ (_ : μ ∈ probMeasuresOn E) ↦
      upperCorrelationDim μ) μ hμ).trans_lt hlt
    filter_upwards [Filter.eventually_lt_of_limsup_lt hμ_lt, Ioo_mem_nhdsGT zero_lt_one] with
      r hr ⟨hr0, hr1⟩ using (rpow_lt_of_scaleLogRatio_lt_ofReal hr0 hr1 hr).le

private lemma frequently_le_of_seq {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Tendsto r atTop (𝓝 0)) {f : ℝ → ℝ≥0∞} {s : ℝ}
    (hf : ∀ k, r k < 1 → ENNReal.ofReal s ≤ f (r k)) :
    ENNReal.ofReal s ≤ Filter.limsup f (𝓝[>] 0) := by
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_iff.mpr fun hU ↦ ?_)
    (by isBoundedDefault)
  have hr_nhds : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend (Eventually.of_forall hr_pos)
  obtain ⟨k, hkU, hk1⟩ :=
    ((hr_nhds.eventually hU).and (hr_tend.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨r k, hkU, hf k hk1⟩

/-- For any subset $E$ of a pseudometric
measurable space, $\overline{\dim}_{\mathrm{C}} E$ equals the supremum of $s \ge 0$ admitting
$\mu \in \mathcal{P}(E)$ and a strictly decreasing sequence $r_k \downarrow 0$ with
$\int \mu(\overline{B}(x, r_k))\,\mathrm{d}\mu(x) \le r_k^s$. -/
theorem upperCorrelationDimSet_eq_iSup_exists_ballCorrelation_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (E : Set X) :
    upperCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ k, 0 < r k) ∧
          Tendsto r atTop (𝓝 0) ∧ ∀ k, ballCorrelation μ (r k) ≤ ENNReal.ofReal ((r k) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦ ?_
    rw [upperCorrelationDimSet_def] at hs_lt
    obtain ⟨μ, hμ, hμ_lt⟩ := by simpa only [lt_iSup_iff, exists_prop] using hs_lt
    rw [upperCorrelationDim_def] at hμ_lt
    have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, ballCorrelation μ r ≤ ENNReal.ofReal (r ^ s) :=
      ((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hμ_lt).and_eventually
        (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ ⟨hr, hr0, hr1⟩ ↦
          (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 hr).le
    obtain ⟨r, hr_anti, hr_pos, hr_tend, _, _, hr_corr⟩ := exists_strictAnti_geom_seq hfreq
    exact le_iSup_of_le s <| le_iSup_of_le hs0.le <|
      le_iSup_of_le ⟨μ, hμ, r, hr_anti, hr_pos, hr_tend, hr_corr⟩ le_rfl
  · refine iSup_le fun s ↦ iSup_le fun _ ↦
      iSup_le fun ⟨μ, hμ, r, _, hr_pos, hr_tend, hcorr⟩ ↦ by
        rw [upperCorrelationDimSet_def]; refine le_iSup₂_of_le μ hμ ?_
        rw [upperCorrelationDim_def]
        exact frequently_le_of_seq hr_pos hr_tend fun k hk1 ↦
          ofReal_le_scaleLogRatio_of_le_rpow (hr_pos k) hk1 (hcorr k)

/-- For any subset $E$ of a Borel-open
pseudometric space, $\overline{\dim}_{\mathrm{C}} E$ equals the supremum of $s \ge 0$ admitting
$\mu \in \mathcal{P}(E)$ and $r_k \downarrow 0$ with $\mu(\overline{B}(x, r_k)) \le r_k^s$ for
all $x \in X$. -/
theorem upperCorrelationDimSet_eq_iSup_exists_closedBall_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    upperCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ k, 0 < r k) ∧
          Tendsto r atTop (𝓝 0) ∧
            ∀ k, ∀ x : X, μ (Metric.closedBall x (r k)) ≤ ENNReal.ofReal ((r k) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_ofReal_lt fun t ht0 ht_lt ↦ ?_
    obtain ⟨s, hts, hs_lt⟩ := exists_btwn_of_ofReal_lt ht_lt
    rw [upperCorrelationDimSet_def] at hs_lt
    obtain ⟨μ, hμ, hμ_lt⟩ := by simpa only [lt_iSup_iff, exists_prop] using hs_lt
    rw [upperCorrelationDim_def] at hμ_lt
    have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, ballCorrelation μ r ≤ ENNReal.ofReal (r ^ s) :=
      ((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hμ_lt).and_eventually
        (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ ⟨hr, hr0, hr1⟩ ↦
          (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 hr).le
    obtain ⟨r, _, hr_pos, hr_tend, _, hr_half, hr_corr⟩ := exists_strictAnti_geom_seq hfreq
    obtain ⟨ν, hν, ρ, hρ_anti, hρ_pos, hρ_tend, hρ_ball⟩ :=
      exists_closedBall_seq_of_ballCorrelation_seq hμ hr_pos hr_tend hr_half hts hr_corr
    exact le_iSup_of_le t <| le_iSup_of_le ht0.le <|
      le_iSup_of_le ⟨ν, hν, ρ, hρ_anti, hρ_pos, hρ_tend, hρ_ball⟩ le_rfl
  · rw [upperCorrelationDimSet_eq_iSup_exists_ballCorrelation_le]
    refine iSup_le fun s ↦ iSup_le fun hs0 ↦ iSup_le fun ⟨μ, hμ, r, hanti, hpos, htend, hball⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    exact le_iSup_of_le s <| le_iSup_of_le hs0 <| le_iSup_of_le ⟨μ, hμ, r, hanti, hpos, htend,
      fun k ↦ (lintegral_mono (hball k)).trans_eq (by simp)⟩ le_rfl

/-- Dyadic-cube characterization: for any subset
$E \subseteq \mathbb{R}^d$, $\overline{\dim}_{\mathrm{C}} E$ equals the supremum of $s \ge 0$
admitting $\mu \in \mathcal{P}(E)$ and a strictly increasing sequence $n_k \uparrow \infty$ such
that $\mu(C) \le (2^{-n_k})^s$ for every $C \in \mathcal{D}_{n_k}$. -/
theorem upperCorrelationDimSet_eq_iSup_exists_dyadicCube_le {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    upperCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∃ n : ℕ → ℕ, StrictMono n ∧
          ∀ k, ∀ C ∈ euclideanDyadicCubes d (n k),
            μ C ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n k) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · rw [upperCorrelationDimSet_eq_iSup_exists_closedBall_le]
    refine iSup_le fun s ↦ iSup_le fun hs0 ↦
      iSup_le fun ⟨μ, hμ, r, _, hr_pos, hr_tend, hball⟩ ↦
        ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ ?_
    let c₀ : ℝ := max (Real.sqrt d) 1
    have hc₀ : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let f : ℝ → ℕ := fun u ↦ Nat.clog 2 ⌈c₀ / u⌉₊
    have hf_le : ∀ u : ℝ, 0 < u → c₀ * (2 : ℝ)⁻¹ ^ (f u) ≤ u := fun u hu ↦ by
      have h1 : c₀ / u ≤ (2 : ℝ) ^ (f u) := (Nat.le_ceil _).trans <| by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈c₀ / u⌉₊
      rw [inv_pow]
      exact (mul_inv_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using (div_le_iff₀ hu).mp h1)
    have hf_ge : ∀ u : ℝ, 0 < u → u ≤ c₀ / 2 → u < 4 * c₀ * (2 : ℝ)⁻¹ ^ (f u) := fun u hu hu_le ↦ by
      have h2le : 2 ≤ ⌈c₀ / u⌉₊ := by
        exact_mod_cast ((le_div_iff₀ hu).mpr (by linarith) : (2 : ℝ) ≤ c₀ / u).trans (Nat.le_ceil _)
      have hfu_pos : 0 < f u := Nat.clog_pos (by norm_num : 1 < 2) (by omega)
      have hlt_nat : 2 ^ (f u - 1) < ⌈c₀ / u⌉₊ := by
        by_contra! hle
        have hclog : f u ≤ f u - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
        omega
      have hlt : (2 : ℝ) ^ (f u - 1) < (⌈c₀ / u⌉₊ : ℝ) := by
        exact_mod_cast hlt_nat
      have hpow_lt : (2 : ℝ) ^ (f u) < 4 * c₀ / u := by
        rw [show (2 : ℝ) ^ (f u) = 2 * (2 : ℝ) ^ (f u - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hfu_pos]]
        have := Nat.ceil_lt_add_one (a := c₀ / u) (by positivity)
        have : 1 ≤ c₀ / u := (one_le_div hu).mpr (by linarith)
        linarith [mul_div_assoc (4 : ℝ) c₀ u]
      rw [inv_pow]
      exact (lt_mul_inv_iff₀ (by positivity)).mpr (by have := (lt_div_iff₀ hu).mp hpow_lt; linarith)
    have hf_tend : Tendsto (fun k ↦ f (r k)) atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ by
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (hr_tend.eventually (gt_mem_nhds (by positivity : 0 < c₀ / (2 : ℝ) ^ N)))
      refine ⟨K, fun k hk ↦ ?_⟩; by_contra! hlt
      have h1 : c₀ / (2 : ℝ) ^ N ≤ c₀ * (2 : ℝ)⁻¹ ^ (f (r k)) := by
        rw [inv_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt.le)) hc₀.le
      linarith [hK k hk, hf_le (r k) (hr_pos k)]
    obtain ⟨φ, hφ_strict, hφ_mono⟩ := exists_strictMono_nat_of_tendsto_atTop hf_tend
    have hseq_nhds : Tendsto (fun k ↦ (2 : ℝ)⁻¹ ^ f (r (φ k))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          hφ_mono.tendsto_atTop) (Eventually.of_forall fun _ ↦ pow_pos (by norm_num) _)
    obtain ⟨K, hK⟩ := eventually_atTop.mp <|
      ((hr_tend.comp hφ_strict.tendsto_atTop).eventually (ge_mem_nhds (half_pos hc₀))).and <|
        hseq_nhds.eventually
          (eventually_mul_rpow_le_rpow
            (Real.rpow_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc₀) s) hts)
    let n : ℕ → ℕ := fun k ↦ f (r (φ (k + K)))
    refine le_iSup_of_le t <| le_iSup_of_le ht0.le <| le_iSup_of_le
      ⟨μ, hμ, n, hφ_mono.comp (strictMono_id.add_const K), fun k C hC ↦ ?_⟩ le_rfl
    rcases hC with ⟨j, rfl⟩
    obtain ⟨x₀, hx₀⟩ := nonempty_euclideanDyadicCube (n k) j
    have hsub : euclideanDyadicCube (n k) j ⊆ Metric.closedBall x₀ (r (φ (k + K))) := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      calc dist y x₀ ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ (n k) :=
            (Metric.dist_le_diam_of_mem (isBounded_euclideanDyadicCube (n k) j) hy hx₀).trans
              (diam_euclideanDyadicCube_le (n k) j)
        _ ≤ c₀ * (2 : ℝ)⁻¹ ^ (n k) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ r (φ (k + K)) := hf_le _ (hr_pos _)
    have hspec := hK (k + K) (Nat.le_add_left K k)
    calc μ (euclideanDyadicCube (n k) j) ≤ μ (Metric.closedBall x₀ (r (φ (k + K)))) :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal ((r (φ (k + K))) ^ s) := hball (φ (k + K)) x₀
      _ ≤ ENNReal.ofReal ((4 * c₀) ^ s * ((2 : ℝ)⁻¹ ^ (n k)) ^ s) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (hr_pos _).le (hf_ge _ (hr_pos _) hspec.1).le hs0)
      _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n k)) ^ t) := ENNReal.ofReal_le_ofReal hspec.2
  · rw [upperCorrelationDimSet_eq_iSup_exists_closedBall_le]
    refine iSup_le fun s ↦ iSup_le fun hs0 ↦
      iSup_le fun ⟨μ, hμ, n, hn_mono, hcube⟩ ↦ ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ ?_
    let C : ℝ := (2 : ℝ) ^ d * (4 : ℝ) ^ s
    have hseq_nhds : Tendsto (fun k ↦ (2 : ℝ)⁻¹ ^ (n k + 2)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          ((strictMono_id.add_const 2).comp hn_mono).tendsto_atTop)
        (Eventually.of_forall fun _ ↦ pow_pos (by norm_num) _)
    obtain ⟨K, hK⟩ := eventually_atTop.mp <|
      hseq_nhds.eventually (eventually_mul_rpow_le_rpow (c := C) (by positivity) hts)
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (n (k + K) + 2)
    refine le_iSup_of_le t <| le_iSup_of_le ht0.le <| le_iSup_of_le ⟨μ, hμ, r,
      fun _ _ hab ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.add_lt_add_right (hn_mono (Nat.add_lt_add_right hab K)) 2),
      fun _ ↦ by positivity,
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((strictMono_id.add_const 2).comp (hn_mono.comp (strictMono_id.add_const K))).tendsto_atTop,
      fun k x ↦ ?_⟩ le_rfl
    obtain ⟨S, hScard, hSsub⟩ := exists_finset_card_eq_two_pow_closedBall_subset_interior_biUnion x
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (n (k + K) + 1)))
    have hball_le : μ (Metric.closedBall x (r k)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n (k + K))) ^ s) :=
      (measure_mono (hSsub.trans interior_subset)).trans <| (measure_biUnion_finset_le S _).trans <|
        (Finset.sum_le_sum fun j _ ↦
          hcube (k + K) _ (euclideanDyadicCube_mem_euclideanDyadicCubes _ j)).trans_eq <| by
            simp [hScard, ENNReal.ofReal_pow]
    calc μ (Metric.closedBall x (r k))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ)⁻¹ ^ (n (k + K))) ^ s) :=
          hball_le.trans_eq (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (C * (r k) ^ s) := by
          congr 1
          rw [show (2 : ℝ)⁻¹ ^ (n (k + K)) = 4 * r k by
            change (2 : ℝ)⁻¹ ^ (n (k + K)) = 4 * (2 : ℝ)⁻¹ ^ (n (k + K) + 2)
            rw [pow_succ, pow_succ]; ring, Real.mul_rpow (by norm_num) (by positivity)]
          dsimp [C]; ring
      _ ≤ ENNReal.ofReal ((r k) ^ t) :=
          ENNReal.ofReal_le_ofReal (hK (k + K) (Nat.le_add_left K k))

/-- For any subset $E$ of a Borel-open
pseudometric space,
$\overline{\dim}_{\mathrm{C}} E = \sup_{\mu \in \mathcal{P}(E)} \limsup_{r \to 0^+}
\inf_{x \in E} \log \mu(\overline{B}(x, r)) / \log r$. -/
theorem upperCorrelationDimSet_eq_iSup_limsup_iInf_mem {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    upperCorrelationDimSet E =
      ⨆ μ ∈ probMeasuresOn E,
        Filter.limsup (fun r : ℝ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
          (𝓝[>] 0) := by
  refine le_antisymm ?_ ?_
  · rw [upperCorrelationDimSet_eq_iSup_exists_closedBall_le]
    refine iSup_le fun s ↦ iSup_le fun _ ↦
      iSup_le fun ⟨μ, hμ, r, _, hr_pos, hr_tend, hball⟩ ↦ le_iSup₂_of_le μ hμ <|
        frequently_le_of_seq hr_pos hr_tend fun k hk1 ↦
          le_iInf₂ fun x _ ↦ ofReal_le_scaleLogRatio_of_le_rpow (hr_pos k) hk1 (hball k x)
  · refine iSup₂_le fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    rw [upperCorrelationDimSet_def]; refine le_iSup₂_of_le μ hμ ?_
    rw [upperCorrelationDim_def]; refine Filter.limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    refine le_of_forall_pos_ofReal_lt fun s _ hs_lt ↦
      ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 ?_
    obtain ⟨B, _, hBE, hBc⟩ := exists_measurableSet_subset_of_mem_probMeasuresOn hμ
    rw [ballCorrelation_def]
    refine (lintegral_mono_ae ((by rwa [ae_iff] : ∀ᵐ x ∂μ, x ∈ B).mono fun x hxB ↦
      (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 (hs_lt.trans_le (iInf₂_le x (hBE hxB)))).le)
      ).trans_eq (by simp)

end UpperCorrelationDimChar


/-! ### 6. Countable Union Stability, Isometry Invariance, and Separation Witness -/


section UnionStability

private lemma correlationDim_le_restrict_of_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    (hpos : 0 < μ A) (htop : μ A ≠ ⊤) :
    (lowerCorrelationDim μ ≤ lowerCorrelationDim ((μ A)⁻¹ • μ.restrict A)) ∧
      (upperCorrelationDim μ ≤ upperCorrelationDim ((μ A)⁻¹ • μ.restrict A)) := by
  let ν : Measure X := (μ A)⁻¹ • μ.restrict A
  let c : ℝ := (μ A)⁻¹.toReal ^ 2
  have hc : 0 < c := sq_pos_of_pos <|
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hpos.ne')
  have hcorr : ∀ r : ℝ, ballCorrelation ν r ≤ ENNReal.ofReal c * ballCorrelation μ r := fun r ↦ by
    rw [ballCorrelation_def, ballCorrelation_def]
    calc ∫⁻ x, ν (Metric.closedBall x r) ∂ν
        = (μ A)⁻¹ * ∫⁻ x in A, (μ A)⁻¹ * μ (Metric.closedBall x r ∩ A) ∂μ := by
          simp [ν, lintegral_smul_measure, Measure.restrict_apply' hA]
      _ ≤ ((μ A)⁻¹ * (μ A)⁻¹) * ∫⁻ x, μ (Metric.closedBall x r) ∂μ := by
          rw [mul_assoc]; refine mul_le_mul_right ((lintegral_mono fun _ ↦
            mul_le_mul_right (measure_mono inter_subset_left) _).trans ?_) _
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos.ne')]
          exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = ENNReal.ofReal c * ∫⁻ x, μ (Metric.closedBall x r) ∂μ := by
          congr 1; rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hpos.ne'),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← sq]
  have hstep : ∀ {r s t : ℝ}, 0 < r → r < 1 →
      ENNReal.ofReal s < scaleLogRatio (ballCorrelation μ r) r → c * r ^ s ≤ r ^ t →
        ENNReal.ofReal t ≤ scaleLogRatio (ballCorrelation ν r) r :=
    fun {r _ _} hr0 hr1 hr hpow ↦ ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 <| (hcorr r).trans <|
      (mul_le_mul_right (lt_rpow_of_ofReal_lt_scaleLogRatio hr0 hr1 hr).le _).trans <| by
        rw [← ENNReal.ofReal_mul hc.le]; exact ENNReal.ofReal_le_ofReal hpow
  refine ⟨le_of_forall_pos_ofReal_lt fun s _ hs_lt ↦ ofReal_le_of_forall_pos_lt fun t _ hts ↦ ?_,
    le_of_forall_pos_ofReal_lt fun s _ hs_lt ↦ ofReal_le_of_forall_pos_lt fun t _ hts ↦ ?_⟩
  · rw [lowerCorrelationDim_def] at hs_lt ⊢
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_lt_liminf hs_lt, Ioo_mem_nhdsGT zero_lt_one,
      eventually_mul_rpow_le_rpow hc hts] with r hr ⟨hr0, hr1⟩ hpow using hstep hr0 hr1 hr hpow
  · rw [upperCorrelationDim_def] at hs_lt ⊢
    exact Filter.le_limsup_of_frequently_le (((Filter.frequently_lt_of_lt_limsup
      (by isBoundedDefault) hs_lt).and_eventually (Filter.Eventually.and
      (Ioo_mem_nhdsGT zero_lt_one) (eventually_mul_rpow_le_rpow hc hts))).mono
      fun _ ⟨hr, ⟨hr0, hr1⟩, hpow⟩ ↦ hstep hr0 hr1 hr hpow) (by isBoundedDefault)

private lemma exists_pos_measure_of_mem_probMeasuresOn_iUnion {X : Type*} [MeasurableSpace X]
    {ι : Sort*} [Countable ι] {E : ι → Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn (⋃ i, E i)) : ∃ i : ι, 0 < μ (E i) := by
  by_contra! hzero
  exact one_ne_zero <| (measure_eq_one_of_mem_probMeasuresOn hμ).symm.trans <|
    measure_iUnion_null fun i ↦ nonpos_iff_eq_zero.mp (hzero i)

private lemma setDim_iUnion_of_measurableSet {X : Type*} [MeasurableSpace X]
    {dim : Measure X → ℝ≥0∞}
    (hres : ∀ {μ : Measure X} {A : Set X}, IsProbabilityMeasure μ → MeasurableSet A → 0 < μ A →
      dim μ ≤ dim ((μ A)⁻¹ • μ.restrict A))
    {ι : Sort*} [Countable ι] {E : ι → Set X} (hE : ∀ i, MeasurableSet (E i)) :
    (⨆ μ ∈ probMeasuresOn (⋃ i, E i), dim μ) = ⨆ i, ⨆ μ ∈ probMeasuresOn (E i), dim μ := by
  refine le_antisymm ?_
    (iSup_le fun i ↦ iSup_le_iSup_of_subset (probMeasuresOn_mono (subset_iUnion E i)))
  refine iSup₂_le fun μ hμ ↦ ?_
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨i, hi⟩ := exists_pos_measure_of_mem_probMeasuresOn_iUnion hμ
  exact (hres hμ.1 (hE i) hi).trans <| le_iSup_of_le i <|
    le_iSup₂_of_le ((μ (E i))⁻¹ • μ.restrict (E i))
      (normalized_restrict_mem_probMeasuresOn (hE i) Subset.rfl hi) le_rfl

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Countable union stability of `lowerCorrelationDimSet` for measurable sets. -/
theorem lowerCorrelationDimSet_iUnion_of_measurableSet {ι : Sort*} [Countable ι] {E : ι → Set X}
    (hE : ∀ i, MeasurableSet (E i)) :
    lowerCorrelationDimSet (⋃ i, E i) = ⨆ i, lowerCorrelationDimSet (E i) := by
  simp_rw [lowerCorrelationDimSet_def]
  exact setDim_iUnion_of_measurableSet
    (fun _ hA hpos ↦ (correlationDim_le_restrict_of_pos hA hpos (measure_ne_top _ _)).1) hE

/-- Binary union stability of `lowerCorrelationDimSet` for measurable sets. -/
theorem lowerCorrelationDimSet_union_of_measurableSet {E F : Set X} (hE : MeasurableSet E)
    (hF : MeasurableSet F) :
    lowerCorrelationDimSet (E ∪ F) = max (lowerCorrelationDimSet E) (lowerCorrelationDimSet F) := by
  rw [Set.union_eq_iUnion,
    lowerCorrelationDimSet_iUnion_of_measurableSet (fun b ↦ by cases b <;> assumption),
    iSup_bool_eq]; rfl

/-- Countable union stability of `upperCorrelationDimSet` for measurable sets. -/
theorem upperCorrelationDimSet_iUnion_of_measurableSet {ι : Sort*} [Countable ι] {E : ι → Set X}
    (hE : ∀ i, MeasurableSet (E i)) :
    upperCorrelationDimSet (⋃ i, E i) = ⨆ i, upperCorrelationDimSet (E i) := by
  simp_rw [upperCorrelationDimSet_def]
  exact setDim_iUnion_of_measurableSet
    (fun _ hA hpos ↦ (correlationDim_le_restrict_of_pos hA hpos (measure_ne_top _ _)).2) hE

/-- Binary union stability of `upperCorrelationDimSet` for measurable sets. -/
theorem upperCorrelationDimSet_union_of_measurableSet {E F : Set X} (hE : MeasurableSet E)
    (hF : MeasurableSet F) :
    upperCorrelationDimSet (E ∪ F) = max (upperCorrelationDimSet E) (upperCorrelationDimSet F) := by
  rw [Set.union_eq_iUnion,
    upperCorrelationDimSet_iUnion_of_measurableSet (fun b ↦ by cases b <;> assumption),
    iSup_bool_eq]; rfl

end UnionStability

section IsometryInvariance

private lemma ballCorrelation_map_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    ballCorrelation (μ.map f) r = ballCorrelation μ r := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  rw [ballCorrelation_def, ballCorrelation_def,
    lintegral_map (measurable_measure_closedBall (μ.map f) r) hf.continuous.measurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.map_apply hf.continuous.measurable Metric.isClosed_closedBall.measurableSet]
  congr 1; ext z; simp [Metric.mem_closedBall, hf.dist_eq]

private lemma probMeasuresOn_image_iff_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (hEmb : MeasurableEmbedding f) (E : Set X) :
    (∀ μ ∈ probMeasuresOn E, μ.map f ∈ probMeasuresOn (f '' E)) ∧
      (∀ ν ∈ probMeasuresOn (f '' E), ∃ μ ∈ probMeasuresOn E, μ.map f = ν) := by
  refine ⟨fun μ ⟨hprob, hcompl⟩ ↦ ⟨⟨by
    rw [Measure.map_apply hf.continuous.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩, ?_⟩, fun ν ⟨hprob, hcompl⟩ ↦ ?_⟩
  · refine measure_mono_null
      (compl_subset_compl.mpr (image_mono (compl_subset_comm.mp (subset_toMeasurable μ Eᶜ)))) ?_
    rw [Measure.map_apply hf.continuous.measurable
      (hEmb.measurableSet_image.mpr (measurableSet_toMeasurable μ Eᶜ).compl).compl,
      preimage_compl, hf.injective.preimage_image, compl_compl, measure_toMeasurable, hcompl]
  · let μ : Measure X := ν.comap f
    have hmap : μ.map f = ν := by
      classical
      have hrange : ν (range f)ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (image_subset_range f E)) hcompl
      ext s hs
      rw [Measure.map_apply hEmb.measurable hs,
        Measure.comap_apply f hf.injective (fun _ h ↦ hEmb.measurableSet_image.mpr h) _
          (hEmb.measurable hs), image_preimage_eq_inter_range]
      refine le_antisymm (measure_mono inter_subset_left) ?_
      calc ν s ≤ ν ((s ∩ range f) ∪ (range f)ᶜ) := measure_mono fun y hy ↦
            if h : y ∈ range f then Or.inl ⟨hy, h⟩ else Or.inr h
        _ ≤ ν (s ∩ range f) + ν (range f)ᶜ := measure_union_le _ _
        _ = ν (s ∩ range f) := by rw [hrange, add_zero]
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      have := measure_univ (μ := ν)
      rwa [← hmap, Measure.map_apply hEmb.measurable MeasurableSet.univ, preimage_univ] at this⟩
    refine ⟨μ, ⟨hμ_prob, ?_⟩, hmap⟩
    let B := toMeasurable ν (f '' E)ᶜ
    have hsub : Eᶜ ⊆ f ⁻¹' B := fun x hx ↦ subset_toMeasurable ν (f '' E)ᶜ fun ⟨x', hx', hEq⟩ ↦
      hx (by rwa [← hf.injective hEq])
    refine measure_mono_null hsub ?_
    rw [Measure.comap_apply f hf.injective (fun _ h ↦ hEmb.measurableSet_image.mpr h) _
      (hEmb.measurable (measurableSet_toMeasurable ν _))]
    exact measure_mono_null (image_preimage_subset f B) (by rw [measure_toMeasurable, hcompl])

private lemma setDim_image_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {dimX : Measure X → ℝ≥0∞} {dimY : Measure Y → ℝ≥0∞} {f : X → Y} (hf : Isometry f)
    (hEmb : MeasurableEmbedding f)
    (hdim : ∀ μ : Measure X, IsProbabilityMeasure μ → dimY (μ.map f) = dimX μ) (E : Set X) :
    (⨆ ν ∈ probMeasuresOn (f '' E), dimY ν) = ⨆ μ ∈ probMeasuresOn E, dimX μ := by
  obtain ⟨hpush, hpull⟩ := probMeasuresOn_image_iff_isometry hf hEmb E
  refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · obtain ⟨μ, hμ, rfl⟩ := hpull ν hν
    exact (hdim μ hμ.1).le.trans (le_iSup₂_of_le μ hμ le_rfl)
  · exact (hdim μ hμ.1).symm.le.trans (le_iSup₂_of_le (μ.map f) (hpush μ hμ) le_rfl)

/-- Isometry invariance of `lowerCorrelationDimSet` under measurable isometric embeddings. -/
theorem lowerCorrelationDimSet_image_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (hEmb : MeasurableEmbedding f) (E : Set X) :
    lowerCorrelationDimSet (f '' E) = lowerCorrelationDimSet E := by
  rw [lowerCorrelationDimSet_def, lowerCorrelationDimSet_def]
  exact setDim_image_isometry hf hEmb (fun μ _ ↦ by
    simp_rw [lowerCorrelationDim_def, ballCorrelation_map_isometry hf μ]) E

/-- Isometry invariance of `upperCorrelationDimSet` under measurable isometric embeddings. -/
theorem upperCorrelationDimSet_image_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (hEmb : MeasurableEmbedding f) (E : Set X) :
    upperCorrelationDimSet (f '' E) = upperCorrelationDimSet E := by
  rw [upperCorrelationDimSet_def, upperCorrelationDimSet_def]
  exact setDim_image_isometry hf hEmb (fun μ _ ↦ by
    simp_rw [upperCorrelationDim_def, ballCorrelation_map_isometry hf μ]) E

private lemma modifiedDim_image_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] {dimX : Set X → ℝ≥0∞} {dimY : Set Y → ℝ≥0∞} {f : X → Y} (hf : Isometry f)
    (hmono : Monotone dimY) (himg : ∀ S : Set X, dimY (f '' S) = dimX S) (E : Set X) :
    (⨅ (K : ℕ → Set Y) (_ : ∀ i, IsCompact (K i)) (_ : f '' E ⊆ ⋃ i, K i), ⨆ i, dimY (K i)) =
      ⨅ (K : ℕ → Set X) (_ : ∀ i, IsCompact (K i)) (_ : E ⊆ ⋃ i, K i), ⨆ i, dimX (K i) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun hEK ↦ ?_
    refine (iInf₂_le_of_le (fun i ↦ f '' K i) (fun i ↦ (hK i).image hf.continuous)
      (iInf_le _ (by rw [← image_iUnion]; exact image_mono hEK))).trans_eq ?_
    simp_rw [himg]
  · refine le_iInf fun L ↦ le_iInf fun hL ↦ le_iInf fun hEL ↦ ?_
    refine (iInf₂_le_of_le (fun i ↦ f ⁻¹' L i)
      (fun i ↦ hf.isClosedEmbedding.isCompact_preimage (hL i))
      (iInf_le _ (by rw [← preimage_iUnion]; exact image_subset_iff.mp hEL))).trans ?_
    exact iSup_mono fun i ↦ (himg (f ⁻¹' L i)).symm.trans_le (hmono (image_preimage_subset f (L i)))

/-- Isometry invariance of `modifiedLowerBoxDim` for isometries from a complete metric
space. -/
theorem modifiedLowerBoxDim_image_of_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Isometry f) (E : Set X) :
    modifiedLowerBoxDim (f '' E) = modifiedLowerBoxDim E := by
  rw [modifiedLowerBoxDim_def, modifiedLowerBoxDim_def]
  exact modifiedDim_image_isometry hf (fun _ _ h ↦ lowerBoxDim_mono h)
    (fun S ↦ (hf.biLipschitzOnWith (s := S)).lowerBoxDim_image) E

/-- Isometry invariance of `modifiedUpperBoxDim` for isometries from a complete metric
space. -/
theorem modifiedUpperBoxDim_image_of_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Isometry f) (E : Set X) :
    modifiedUpperBoxDim (f '' E) = modifiedUpperBoxDim E := by
  rw [modifiedUpperBoxDim_def, modifiedUpperBoxDim_def]
  exact modifiedDim_image_isometry hf (fun _ _ h ↦ upperBoxDim_mono h)
    (fun S ↦ (hf.biLipschitzOnWith (s := S)).upperBoxDim_image) E

end IsometryInvariance
section SeparationWitness

/-- Witness on `EuclideanSpace ℝ (Fin 1)` for the lack of general comparison between
$\overline{\dim}_{\mathrm{C}} \mu$ and $\underline{\dim}_{\mathrm{M}} \mu$: the
probability measure $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\lambda|_{[1, 2]}$ satisfies
$\overline{\dim}_{\mathrm{C}} \mu = 0 < 1 \le \underline{\dim}_{\mathrm{M}} \mu$. -/
theorem exists_upperCorrelationDim_lt_lowerMinkowskiDimMeasure_euclideanOne :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure μ ∧
      upperCorrelationDim μ = 0 ∧ (1 : ℝ≥0∞) ≤ lowerMinkowskiDimMeasure μ := by
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have he_iso : Isometry e := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]; simp [e, Real.dist_eq, Real.sqrt_sq_eq_abs]
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := (volume.restrict (Icc (1 : ℝ) 2)).map e
  have hν_univ : ν Set.univ = 1 := by
    rw [Measure.map_apply he_iso.continuous.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • ν
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, hν_univ, ENNReal.inv_two_add_inv_two]⟩
  have hcorr_ge : ∀ r : ℝ, 0 < r → (4⁻¹ : ℝ≥0∞) ≤ ballCorrelation μ r := fun r hr ↦ by
    have hdir : (2⁻¹ : ℝ≥0∞) ≤ μ (Metric.closedBall 0 r) :=
      (show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0∞) • Measure.dirac 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) by
        simp [Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hr.le)]).trans_le
        (Measure.le_add_right le_rfl _)
    rw [ballCorrelation_def]
    calc (4⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) := by
          rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
      _ ≤ (2⁻¹ : ℝ≥0∞) * μ (Metric.closedBall 0 r) := mul_le_mul_right hdir _
      _ = ∫⁻ x, μ (Metric.closedBall x r) ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 0) := by
          rw [lintegral_smul_measure, lintegral_dirac' 0 (measurable_measure_closedBall μ r),
            smul_eq_mul]
      _ ≤ ∫⁻ x, μ (Metric.closedBall x r) ∂μ := lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
  have hucd : upperCorrelationDim μ = 0 := le_antisymm (le_of_forall_pos_lt_ofReal fun s hs0 _ ↦ by
    rw [upperCorrelationDim_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    have htend : Tendsto (fun r : ℝ ↦ r ^ s) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hs0.ne'] using
        ((Real.continuous_rpow_const hs0.le).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 4⁻¹))] with r ⟨hr0, hr1⟩ hr4
    exact scaleLogRatio_le_ofReal_of_rpow_le hr0 hr1 <| (ENNReal.ofReal_le_ofReal hr4.le).trans
      ((by rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat] :
        ENNReal.ofReal (4⁻¹ : ℝ) = (4⁻¹ : ℝ≥0∞)).trans_le (hcorr_ge r hr0))) zero_le
  have hmem_supp : e (3 / 2 : ℝ) ∈ μ.support := by
    rw [Measure.mem_support_iff]; refine Filter.frequently_iff.mpr fun hU ↦ ?_
    obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.eventually_smallSets.mp hU
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let δ : ℝ := min ε (1 / 4)
    have hδ_pos : 0 < δ := lt_min hε_pos (by norm_num)
    refine ⟨Metric.ball (e (3 / 2)) δ, hU_sub _ ((Metric.ball_subset_ball (min_le_left _ _)).trans
      hε_sub), ?_⟩
    have hpos_ν : 0 < ν (Metric.ball (e (3 / 2)) δ) := by
      rw [Measure.map_apply he_iso.continuous.measurable Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply
          (Metric.isOpen_ball.measurableSet.preimage he_iso.continuous.measurable)]
      have hsub : Ioo (3 / 2 - δ) (3 / 2 + δ) ⊆ e ⁻¹' Metric.ball (e (3 / 2)) δ ∩ Icc 1 2 :=
        fun t ht ↦ ⟨by
            rw [mem_preimage, Metric.mem_ball, he_iso.dist_eq, Real.dist_eq, abs_lt]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          ⟨by linarith [ht.1, min_le_right ε (1 / 4)],
            by linarith [ht.2, min_le_right ε (1 / 4)]⟩⟩
      exact (show (0 : ℝ≥0∞) < volume (Ioo (3 / 2 - δ) (3 / 2 + δ)) by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)).trans_le
        (measure_mono hsub)
    calc (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) * ν (Metric.ball (e (3 / 2)) δ) :=
          ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hpos_ν.ne'
      _ = ((2⁻¹ : ℝ≥0∞) • ν) (Metric.ball (e (3 / 2)) δ) := by simp
      _ ≤ μ (Metric.ball (e (3 / 2)) δ) := Measure.le_add_left le_rfl _
  have hlmd : (1 : ℝ≥0∞) ≤ lowerMinkowskiDimMeasure μ := by
    rw [← ENNReal.ofReal_one]; refine ofReal_le_of_forall_pos_lt fun t _ ht1 ↦ ?_
    rw [lowerMinkowskiDimMeasure_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_mul_rpow_le_rpow (c := 1) zero_lt_one ht1] with r ⟨hr0, hr_half⟩ hpow
    refine le_iSup₂_of_le (e (3 / 2)) hmem_supp <|
      ofReal_le_scaleLogRatio_of_le_rpow hr0 (by linarith) ?_
    have hdir0 : Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) (Metric.closedBall (e (3 / 2)) r) =
        0 := by
      rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet, indicator_of_notMem]
      rw [Metric.mem_closedBall,
        show (0 : EuclideanSpace ℝ (Fin 1)) = e 0 by ext i; fin_cases i; rfl,
        he_iso.dist_eq, Real.dist_eq]; norm_num; linarith
    have hν_le : ν (Metric.closedBall (e (3 / 2)) r) ≤ ENNReal.ofReal (2 * r) := by
      rw [Measure.map_apply he_iso.continuous.measurable Metric.isClosed_closedBall.measurableSet]
      exact (Measure.restrict_apply_le _ _).trans <| by
        rw [show e ⁻¹' Metric.closedBall (e (3 / 2)) r = Metric.closedBall (3 / 2 : ℝ) r by
          ext u; simp [Metric.mem_closedBall, he_iso.dist_eq], Real.volume_closedBall]
    calc μ (Metric.closedBall (e (3 / 2)) r)
        = (2⁻¹ : ℝ≥0∞) * ν (Metric.closedBall (e (3 / 2)) r) := by simp [μ, hdir0]
      _ ≤ (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (2 * r) := mul_le_mul_right hν_le _
      _ = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (r ^ t) := ENNReal.ofReal_le_ofReal (by simpa using hpow)
  exact ⟨μ, hprob, hucd, hlmd⟩

end SeparationWitness

end Papers.arxiv_2505_21217
