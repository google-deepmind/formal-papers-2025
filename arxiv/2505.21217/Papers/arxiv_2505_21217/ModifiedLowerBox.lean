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

public import Papers.arxiv_2505_21217.BoxCounting

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Modified Lower Box Dimension: Frostman, Dyadic, and Integral Characterizations

This module formalizes Section 2.4 of Falconer and Zhang's study of Frostman-type
characterizations of fractal dimensions: Theorem 2.7 (`\label{MB}`), the dyadic characterization
`\label{mlbdim1}`, and the ball-correlation integral characterization `\label{MBL}`.

## Main declarations

- **Theorem 2.7 (`\label{MB}`)**:
  `modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_closedBall_le`,
  `modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_closedBall_le`,
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio`,
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio_prob`.
- **Dyadic form (`\label{mlbdim1}`)**:
  `modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_dyadicCube_le`,
  `modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_dyadicCube_le`,
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_dyadicLogRatio`,
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_dyadicLogRatio_prob`.
- **Integral form (`\label{MBL}`)**:
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation`,
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation_prob`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §2.4 (lines
459–626), proved under standard Lean axioms. The tacit nonempty-support guard `F.Nonempty`
(excluding the zero measure with empty support) is made explicit throughout; see
`ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2505_21217

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

section Helpers

private lemma le_of_forall_pos_ofReal_lt {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < a → ENNReal.ofReal s ≤ b) : a ≤ b := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hbr, hra⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hnot
  have hr_pos : 0 < (r : ℝ) := by
    have : (0 : ℝ≥0∞) < r := bot_le.trans_lt hbr
    exact_mod_cast ENNReal.coe_pos.mp this
  have hle := h (r : ℝ) hr_pos (by simpa using hra)
  rw [ENNReal.ofReal_coe_nnreal] at hle
  exact (hbr.trans_le hle).false

private lemma exists_tendsto_subseq_of_compact_support {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} (hμs : ∀ m, μs m ∈ probMeasuresOn K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      StrictMono φ ∧ μ ∈ probMeasuresOn K ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U →
        μ U ≤ Filter.liminf (fun k ↦ μs (φ k) U) atTop) ∧
      (∀ C : Set (EuclideanSpace ℝ (Fin d)), IsClosed C →
        Filter.limsup (fun k ↦ μs (φ k) C) atTop ≤ μ C) := by
  let P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun m ↦ ⟨μs m, (hμs m).1⟩
  have hS_compact :
      IsCompact {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        ∀ _ : ℕ, (Q : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ ((0 : ℝ≥0) : ℝ≥0∞)} := by
    simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        (E := EuclideanSpace ℝ (Fin d)) (u := fun _ : ℕ ↦ (0 : ℝ≥0)) (K := fun _ : ℕ ↦ K)
        tendsto_const_nhds (fun _ ↦ hK) (Or.inr monotone_const))
  have hP_mem : ∀ m, P m ∈ {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
      ∀ _ : ℕ, (Q : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ ((0 : ℝ≥0) : ℝ≥0∞)} :=
    fun m _ ↦ by simpa [P] using (hμs m).2.le
  obtain ⟨Q, hQ_mem, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq hP_mem
  have hQ_compl : (Q : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0 :=
    le_antisymm (by simpa using hQ_mem 0) zero_le
  refine ⟨φ, (Q : Measure (EuclideanSpace ℝ (Fin d))), hφ_mono, ⟨Q.prop, hQ_compl⟩, ?_, ?_⟩
  · intro U hU
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_tend hU
  · intro C hC
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hφ_tend hC

private lemma support_smul_eq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) : (c • μ).support = μ.support := by
  ext x
  simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul, ENNReal.mul_pos_iff,
    pos_iff_ne_zero.mpr hc0, true_and]

private lemma measure_pos_of_support_eq_nonempty {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : F.Nonempty) (hsupp : μ.support = F) : 0 < μ Set.univ := by
  obtain ⟨x, hx⟩ := hF
  exact (Measure.mem_support_iff_forall x).mp (hsupp.symm ▸ hx) Set.univ Filter.univ_mem

private lemma normalize_mem_probMeasuresOn {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E F : Set (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hFE : F ⊆ E) (hF : F.Nonempty) (hsupp : μ.support = F) :
    ((μ Set.univ)⁻¹ • μ) ∈ probMeasuresOn E ∧ ((μ Set.univ)⁻¹ • μ).support = F := by
  have hne0 : μ Set.univ ≠ 0 := (measure_pos_of_support_eq_nonempty hF hsupp).ne'
  have hnetop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hinv0 : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hnetop
  have hprob : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by simp [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hnetop]⟩
  have hcompl : ((μ Set.univ)⁻¹ • μ) Eᶜ = 0 := by
    have hsub : Eᶜ ⊆ (μ.support)ᶜ := by rw [hsupp]; exact Set.compl_subset_compl.mpr hFE
    have h0 : μ Eᶜ = 0 := measure_mono_null hsub Measure.measure_compl_support
    simp [smul_apply, h0]
  exact ⟨⟨hprob, hcompl⟩, (support_smul_eq hinv0).trans hsupp⟩

private lemma limsup_scaleLogRatio_mul_const {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Tendsto r atTop (𝓝 0))
    (f : ℕ → ℝ≥0∞) :
    Filter.limsup (fun k ↦ scaleLogRatio (c * f k) (r k)) atTop =
      Filter.limsup (fun k ↦ scaleLogRatio (f k) (r k)) atTop := by
  have hle : ∀ (a : ℝ≥0∞) (_ : a ≠ 0) (_ : a ≠ ⊤) (g : ℕ → ℝ≥0∞),
      Filter.limsup (fun k ↦ scaleLogRatio (g k) (r k)) atTop ≤
        Filter.limsup (fun k ↦ scaleLogRatio (a * g k) (r k)) atTop := by
    intro a ha0 hatop g
    refine le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦
      le_of_forall_pos_ofReal_lt fun t ht0 hts ↦ ?_
    have hts' : t < s := (ENNReal.ofReal_lt_ofReal_iff hs0).mp hts
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hs_lt
    have hr1 : ∀ᶠ k in atTop, r k < 1 := hr_tend.eventually (gt_mem_nhds zero_lt_one)
    have hpow_tend : Tendsto (fun k ↦ (r k) ^ (s - t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (s - t)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (s - t))) :=
        (Real.continuous_rpow_const (sub_pos.mpr hts').le).continuousAt
      rw [Real.zero_rpow (sub_pos.mpr hts').ne'] at h0
      exact h0.comp hr_tend
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
    have hmul_le : ∀ᶠ k in atTop, a.toReal * (r k) ^ (s - t) ≤ 1 := by
      have h1 : Tendsto (fun k ↦ a.toReal * (r k) ^ (s - t)) atTop (𝓝 0) := by
        simpa using hpow_tend.const_mul a.toReal
      exact (h1.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine Filter.le_limsup_of_frequently_le
      ((hfreq.and_eventually (hr1.and hmul_le)).mono fun k ⟨hgt, hrk1, hcm⟩ ↦ ?_)
      (by isBoundedDefault)
    have hgk := lt_rpow_of_ofReal_lt_scaleLogRatio (hr_pos k) hrk1 hgt
    have hprod : a * g k ≤ ENNReal.ofReal ((r k) ^ t) := by
      calc a * g k ≤ a * ENNReal.ofReal ((r k) ^ s) := by gcongr
        _ = ENNReal.ofReal a.toReal * ENNReal.ofReal ((r k) ^ s) := by
            rw [ENNReal.ofReal_toReal hatop]
        _ = ENNReal.ofReal (a.toReal * (r k) ^ s) := (ENNReal.ofReal_mul ha_pos.le).symm
        _ = ENNReal.ofReal ((a.toReal * (r k) ^ (s - t)) * (r k) ^ t) := by
            congr 1; rw [mul_assoc, ← Real.rpow_add (hr_pos k), sub_add_cancel]
        _ ≤ ENNReal.ofReal (1 * (r k) ^ t) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcm
              (Real.rpow_pos_of_pos (hr_pos k) t).le)
        _ = ENNReal.ofReal ((r k) ^ t) := by rw [one_mul]
    exact ofReal_le_scaleLogRatio_of_le_rpow (hr_pos k) hrk1 hprod
  refine le_antisymm ?_ (hle c hc0 hctop f)
  simpa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop] using
    hle c⁻¹ (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0) (fun k ↦ c * f k)

private lemma exists_mem_cover_measure_pos {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hFE : F ⊆ E) (hF_ne : F.Nonempty) (hF_closed : IsClosed F)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    (hcov : E ⊆ ⋃ i, K i) :
    ∃ i₀, ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.support = F → 0 < μ (K i₀) := by
  have : CompleteSpace F := hF_closed.completeSpace_coe
  have : Nonempty F := hF_ne.to_subtype
  have hclosed_sub : ∀ i : ℕ, IsClosed (((↑) : F → EuclideanSpace ℝ (Fin d)) ⁻¹' K i) :=
    fun i ↦ (hK i).isClosed.preimage continuous_subtype_val
  have huniv : (⋃ i : ℕ, (((↑) : F → EuclideanSpace ℝ (Fin d)) ⁻¹' K i)) = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov (hFE hx))
  obtain ⟨i₀, ⟨⟨x, hxF⟩, hxint⟩⟩ := nonempty_interior_of_iUnion_of_closed hclosed_sub huniv
  have hnhds : (((↑) : F → EuclideanSpace ℝ (Fin d)) ⁻¹' K i₀) ∈ 𝓝 (⟨x, hxF⟩ : F) :=
    mem_interior_iff_mem_nhds.mp hxint
  rw [nhds_induced, Filter.mem_comap] at hnhds
  obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hV_nhds
  refine ⟨i₀, fun μ hsupp ↦ ?_⟩
  have hU_pos : 0 < μ U :=
    (Measure.mem_support_iff_forall x).mp (hsupp.symm ▸ hxF) U (hU_open.mem_nhds hxU)
  have hUF_sub : U ∩ F ⊆ K i₀ := fun y ⟨hyU, hyF⟩ ↦
    hV_sub (show (⟨y, hyF⟩ : F) ∈ ((↑) : F → EuclideanSpace ℝ (Fin d)) ⁻¹' V from hU_sub hyU)
  have hdiff_null : μ (U \ F) = 0 :=
    measure_mono_null (fun y hy ↦ by rw [hsupp]; exact hy.2) Measure.measure_compl_support
  have hU_eq : μ U ≤ μ (U ∩ F) + μ (U \ F) :=
    (measure_mono fun y hy ↦ by
      by_cases hyF : y ∈ F; exacts [Or.inl ⟨hy, hyF⟩, Or.inr ⟨hy, hyF⟩]).trans
      (measure_union_le _ _)
  rw [hdiff_null, add_zero] at hU_eq
  exact hU_pos.trans_le (hU_eq.trans (measure_mono hUF_sub))

private lemma eventually_lt_coveringNumber_of_lt_lowerBoxDim {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S)
    {s : ℝ} (hs : 0 < s) (hdim : ENNReal.ofReal s < lowerBoxDim S) (C : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ →
      ((C * ε⁻¹ ^ s : ℝ≥0) : ℝ≥0∞) < (Metric.coveringNumber ε S : ℝ≥0∞) := by
  by_contra h
  push Not at h
  have hscal : HasLowerBoxScaling C (Real.toNNReal s) S := by
    rw [hasLowerBoxScaling_iff]
    refine ⟨hS, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hle⟩ := h δ hδ
    exact ⟨ε, hε0, hεδ, by simpa [Real.coe_toNNReal s hs.le] using hle⟩
  exact not_lt_of_ge (lowerBoxDim_le_of_hasLowerBoxScaling hscal) hdim

private lemma exists_dyadic_level_of_pos_lt_quarter {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) ≤ r ∧ r < (2 : ℝ)⁻¹ ^ (n + 1) := by
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) ≤ r := by
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    exact (htend.eventually (gt_mem_nhds hr0)).exists.imp fun _ h ↦ h.le
  classical
  have hn_le : (2 : ℝ)⁻¹ ^ (Nat.find hex + 2) ≤ r := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero =>
    rw [hn] at hn_le
    exact ⟨0, hn_le, by simpa [pow_one] using lt_trans hr4 (by norm_num : (1 / 4 : ℝ) < 2⁻¹)⟩
  | succ m =>
    rw [hn] at hn_le
    have hlt : ¬ (2 : ℝ)⁻¹ ^ (m + 2) ≤ r := Nat.find_min hex (hn ▸ Nat.lt_succ_self m)
    exact ⟨m + 1, hn_le, lt_of_not_ge hlt⟩

private lemma exists_dyadic_level_ge {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Tendsto r atTop (𝓝 0)) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ n : ℕ, N ≤ n ∧
      (2 : ℝ)⁻¹ ^ (n + 2) ≤ r k ∧ r k < (2 : ℝ)⁻¹ ^ (n + 1) := by
  have hlt := hr_tend.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 2))))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hlt
  let k := max N K
  have hk := hK k (le_max_right N K)
  obtain ⟨n, hn_lo, hn_hi⟩ := exists_dyadic_level_of_pos_lt_quarter (hr_pos k)
    (lt_of_lt_of_le hk (min_le_left _ _))
  have hNn : N ≤ n := by
    by_contra hlt'
    push Not at hlt'
    have h1 : r k < (2 : ℝ)⁻¹ ^ (N + 2) := lt_of_lt_of_le hk (min_le_right _ _)
    have h2 : (2 : ℝ)⁻¹ ^ (N + 2) ≤ (2 : ℝ)⁻¹ ^ (n + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith
  exact ⟨k, le_max_left N K, n, hNn, hn_lo, hn_hi⟩

end Helpers

section DyadicTree

private lemma finite_inter_euclideanDyadicCube {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E) (n : ℕ) :
    {j : Fin d → ℤ | (E ∩ euclideanDyadicCube n j).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hsub : {j : Fin d → ℤ | (E ∩ euclideanDyadicCube n j).Nonempty} ⊆
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (⌊-(|R| + 1) * (2 : ℝ) ^ n⌋ - 1)
        (⌈(|R| + 1) * (2 : ℝ) ^ n⌉ + 1) := by
    intro j ⟨x, hxE, hxj⟩ i _
    have hx_le : |x i| ≤ |R| := by
      have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxE
      have h2 : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x := x) i
      exact h2.trans (h1.trans (le_abs_self R))
    have hmem := (euclideanDyadicCube_def n j ▸ hxj) i
    rw [Set.mem_Ioc] at hmem
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hinv : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
      rw [inv_pow, inv_mul_cancel₀ hpow.ne']
    have hj_lo : (j i : ℝ) ≥ -(|R| + 1) * (2 : ℝ) ^ n - 1 := by
      have h2 := mul_le_mul_of_nonneg_right ((neg_le_of_abs_le hx_le).trans hmem.2) hpow.le
      rw [mul_assoc, hinv, mul_one] at h2; nlinarith
    have hj_hi : (j i : ℝ) ≤ (|R| + 1) * (2 : ℝ) ^ n := by
      have h2 := mul_le_mul_of_nonneg_right (hmem.1.le.trans (le_of_abs_le hx_le)) hpow.le
      rw [mul_assoc, hinv, mul_one] at h2; nlinarith
    exact ⟨by exact_mod_cast (show ((⌊-(|R| + 1) * (2 : ℝ) ^ n⌋ - 1 : ℤ) : ℝ) ≤ (j i : ℝ) by
        push_cast; linarith [Int.floor_le (-(|R| + 1) * (2 : ℝ) ^ n)]),
      by exact_mod_cast (show (j i : ℝ) ≤ ((⌈(|R| + 1) * (2 : ℝ) ^ n⌉ + 1 : ℤ) : ℝ) by
        push_cast; linarith [Int.le_ceil ((|R| + 1) * (2 : ℝ) ^ n)])⟩
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset hsub

private lemma iUnion_dyadic_eq_univ {d : ℕ} (n : ℕ) :
    (⋃ j : Fin d → ℤ, euclideanDyadicCube n j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨euclideanDyadicIndexOf n x,
    (mem_euclideanDyadicCube_iff_eq_indexOf (n := n) (j := euclideanDyadicIndexOf n x)).mpr rfl⟩

private lemma exists_subseq_probMeasure_closedBall_le_of_lt_modifiedLowerBoxDim {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {s : ℝ} (hs : 0 < s) (hdim : ENNReal.ofReal s < modifiedLowerBoxDim E) :
    ∃ F ⊆ E, F.Nonempty ∧
      ∀ (r : ℕ → ℝ), StrictAnti r → (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧
          ∃ μ ∈ probMeasuresOn E, μ.support = F ∧
            ∀ (x : EuclideanSpace ℝ (Fin d)) (i : ℕ),
              μ (Metric.closedBall x (r (φ i))) ≤ ENNReal.ofReal ((r (φ i)) ^ s) := by
  classical
  let Ds : ℕ → Set (Fin d → ℤ) := fun n ↦
    {j | ENNReal.ofReal s < modifiedLowerBoxDim (E ∩ euclideanDyadicCube n j)}
  have hDs_fin : ∀ n, (Ds n).Finite := fun n ↦
    (finite_inter_euclideanDyadicCube hE.isBounded n).subset fun j hj ↦ by
      by_contra hempty
      simp only [Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hempty
      simp only [Ds, Set.mem_ofPred_eq, hempty, modifiedLowerBoxDim_empty] at hj
      exact not_lt_of_ge zero_le hj
  let Dfin : ℕ → Finset (Fin d → ℤ) := fun n ↦ (hDs_fin n).toFinset
  have hmem_Dfin : ∀ n j, j ∈ Dfin n ↔
      ENNReal.ofReal s < modifiedLowerBoxDim (E ∩ euclideanDyadicCube n j) :=
    fun n j ↦ by simp [Dfin, Ds]
  have hDfin_ne : ∀ n, (Dfin n).Nonempty := fun n ↦ by
    have hcov : E = ⋃ j : Fin d → ℤ, (E ∩ euclideanDyadicCube n j) := by
      rw [← Set.inter_iUnion, iUnion_dyadic_eq_univ, Set.inter_univ]
    have hdim' := hdim
    rw [hcov, modifiedLowerBoxDim_iUnion, lt_iSup_iff] at hdim'
    obtain ⟨j, hj⟩ := hdim'
    exact ⟨j, (hmem_Dfin n j).mpr hj⟩
  have hDfin_anc : ∀ {m n : ℕ} {j k : Fin d → ℤ}, n ≤ m → k ∈ Dfin m →
      euclideanDyadicCube m k ⊆ euclideanDyadicCube n j → j ∈ Dfin n := by
    intro m n j k _ hk hsub
    rw [hmem_Dfin] at hk ⊢
    exact hk.trans_le (modifiedLowerBoxDim_mono (Set.inter_subset_inter_right E hsub))
  let Fn : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ⋃ j ∈ Dfin n, euclideanDyadicCube n j
  let F₀ : Set (EuclideanSpace ℝ (Fin d)) := ⋂ n, Fn n
  let F : Set (EuclideanSpace ℝ (Fin d)) := closure F₀
  have hF₀_sub_E : F₀ ⊆ E := by
    intro x hx
    by_contra hxE
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hE.isClosed.isOpen_compl x hxE
    have htend : Tendsto (fun n : ℕ ↦ Real.sqrt d * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (Real.sqrt d)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨j, hjD, hxj⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx n)
    have hdisj : E ∩ euclideanDyadicCube n j = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyE hyj
      have hdist : dist y x ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ n :=
        (Metric.dist_le_diam_of_mem (isBounded_euclideanDyadicCube n j) hyj hxj).trans
          (diam_euclideanDyadicCube_le n j)
      exact hball (Metric.mem_ball.mpr (hdist.trans_lt hn)) hyE
    have hj_lt := (hmem_Dfin n j).mp hjD
    rw [hdisj, modifiedLowerBoxDim_empty] at hj_lt
    exact not_lt_of_ge zero_le hj_lt
  have hFE : F ⊆ E := closure_minimal hF₀_sub_E hE.isClosed
  have hF₀_dim : ∀ n, ∀ j ∈ Dfin n,
      ENNReal.ofReal s < modifiedLowerBoxDim (F₀ ∩ euclideanDyadicCube n j) := by
    intro n j hj
    have hcov : E ∩ euclideanDyadicCube n j ⊆ (F₀ ∩ euclideanDyadicCube n j) ∪
        ⋃ m : ℕ, ⋃ k : {k : Fin d → ℤ // k ∉ Dfin m}, (E ∩ euclideanDyadicCube m k.1) := by
      intro x ⟨hxE, hxj⟩
      by_cases hxF : x ∈ F₀
      · exact Or.inl ⟨hxF, hxj⟩
      · right
        simp only [F₀, Set.mem_iInter, not_forall] at hxF
        obtain ⟨m, hxm⟩ := hxF
        let k := euclideanDyadicIndexOf m x
        have hxk : x ∈ euclideanDyadicCube m k :=
          (mem_euclideanDyadicCube_iff_eq_indexOf (n := m) (j := k)).mpr rfl
        have hk_not : k ∉ Dfin m := fun hk ↦ hxm (Set.mem_iUnion₂.mpr ⟨k, hk, hxk⟩)
        exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨⟨k, hk_not⟩, ⟨hxE, hxk⟩⟩⟩
    have hbad : modifiedLowerBoxDim
        (⋃ m : ℕ, ⋃ k : {k : Fin d → ℤ // k ∉ Dfin m}, (E ∩ euclideanDyadicCube m k.1)) ≤
        ENNReal.ofReal s := by
      rw [modifiedLowerBoxDim_iUnion]
      refine iSup_le fun m ↦ ?_
      rw [modifiedLowerBoxDim_iUnion]
      refine iSup_le fun ⟨k, hk⟩ ↦ le_of_not_gt ((hmem_Dfin m k).not.mp hk)
    have hle := (modifiedLowerBoxDim_mono hcov).trans_eq (modifiedLowerBoxDim_union _ _)
    have hlt_max : ENNReal.ofReal s <
        max (modifiedLowerBoxDim (F₀ ∩ euclideanDyadicCube n j)) (ENNReal.ofReal s) :=
      ((hmem_Dfin n j).mp hj).trans_le (hle.trans (max_le_max_left _ hbad))
    exact lt_of_not_ge fun hle' ↦ not_lt_of_ge (max_le hle' le_rfl) hlt_max
  have hF₀_cube_ne : ∀ n, ∀ j ∈ Dfin n, (F₀ ∩ euclideanDyadicCube n j).Nonempty := by
    intro n j hj
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hlt := hF₀_dim n j hj
    rw [hempty, modifiedLowerBoxDim_empty] at hlt
    exact not_lt_of_ge zero_le hlt
  have hF_ne : F.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hDfin_ne 0
    obtain ⟨x, hxF₀, _⟩ := hF₀_cube_ne 0 j₀ hj₀
    exact ⟨x, subset_closure hxF₀⟩
  let children : ℕ → ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ) := fun n m j ↦
    (Dfin m).filter fun k ↦ euclideanDyadicCube m k ⊆ euclideanDyadicCube n j
  have hchildren_large : ∀ (n : ℕ) (j : Fin d → ℤ), j ∈ Dfin n → ∀ M : ℝ, 0 < M →
      ∃ N : ℕ, n < N ∧ ∀ m ≥ N,
        M * ((2 : ℝ) ^ m) ^ s ≤ ((children n m j).card : ℝ) := by
    intro n j hj M hM
    have hS_bdd : Bornology.IsBounded (F₀ ∩ euclideanDyadicCube n j) :=
      hE.isBounded.subset (Set.inter_subset_left.trans hF₀_sub_E)
    have hS_dim : ENNReal.ofReal s < lowerBoxDim (F₀ ∩ euclideanDyadicCube n j) :=
      (hF₀_dim n j hj).trans_le (modifiedLowerBoxDim_le_lowerBoxDim _)
    let A : ℝ≥0 := Real.toNNReal (Real.sqrt d + 1)
    have hA_pos : (0 : ℝ) < (A : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]; positivity
    let C : ℝ≥0 := Real.toNNReal M * A ^ s
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_lt_coveringNumber_of_lt_lowerBoxDim hS_bdd hs hS_dim C
    have htend : Tendsto (fun m : ℕ ↦ (A : ℝ) * (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (A : ℝ)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ_pos)))
    refine ⟨max (n + 1) N₁, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), fun m hm ↦ ?_⟩
    have hnm : n ≤ m := Nat.le_of_succ_le ((le_max_left _ _).trans hm)
    let ε : ℝ≥0 := A * ((2 : ℝ≥0)⁻¹ ^ m)
    have hε_coe : (ε : ℝ) = (A : ℝ) * (2 : ℝ)⁻¹ ^ m := by push_cast [ε]; rfl
    have hε_le : ε ≤ δ := by
      have := hN₁ m ((le_max_right _ _).trans hm)
      exact_mod_cast hε_coe.symm ▸ this.le
    have hlt_cov := hδ ε (by positivity) hε_le
    have hcov_le : Metric.coveringNumber ε (F₀ ∩ euclideanDyadicCube n j) ≤
        ((children n m j).card : ℕ∞) := by
      let pt : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun k ↦
        if hk : k ∈ Dfin m then (hF₀_cube_ne m k hk).choose else 0
      let P : Finset (EuclideanSpace ℝ (Fin d)) := (children n m j).image pt
      have hP_sub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ F₀ ∩ euclideanDyadicCube n j := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hkD := (Finset.mem_filter.mp hk).1
        have hspec := (hF₀_cube_ne m k hkD).choose_spec
        simpa [pt, hkD] using And.intro hspec.1 ((Finset.mem_filter.mp hk).2 hspec.2)
      have hP_cov : Metric.IsCover ε (F₀ ∩ euclideanDyadicCube n j)
          (P : Set (EuclideanSpace ℝ (Fin d))) := by
        intro y ⟨hyF₀, hyj⟩
        obtain ⟨k, hkD, hyk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hyF₀ m)
        have hksub : euclideanDyadicCube m k ⊆ euclideanDyadicCube n j :=
          (subset_or_disjoint_euclideanDyadicCube hnm k j).resolve_right fun hdisj ↦
            Set.disjoint_left.mp hdisj hyk hyj
        refine ⟨pt k, Finset.mem_coe.mpr (Finset.mem_image_of_mem pt
          (Finset.mem_filter.mpr ⟨hkD, hksub⟩)), ?_⟩
        have hpt_k : pt k ∈ euclideanDyadicCube m k := by
          simpa [pt, hkD] using (hF₀_cube_ne m k hkD).choose_spec.2
        have hdist : dist y (pt k) ≤ (ε : ℝ) := by
          calc dist y (pt k)
              ≤ Metric.diam (euclideanDyadicCube m k) :=
                Metric.dist_le_diam_of_mem (isBounded_euclideanDyadicCube m k) hyk hpt_k
            _ ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ m := diam_euclideanDyadicCube_le m k
            _ ≤ (Real.sqrt d + 1) * (2 : ℝ)⁻¹ ^ m := by gcongr; linarith
            _ = (ε : ℝ) := by rw [hε_coe, Real.coe_toNNReal _ (by positivity)]
        change edist y (pt k) ≤ ε
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hdist
      calc Metric.coveringNumber ε (F₀ ∩ euclideanDyadicCube n j)
          ≤ (P : Set (EuclideanSpace ℝ (Fin d))).encard := hP_cov.coveringNumber_le_encard hP_sub
        _ = (P.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard P
        _ ≤ ((children n m j).card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    have hcov_enn : ((C * ε⁻¹ ^ s : ℝ≥0) : ℝ≥0∞) < ((children n m j).card : ℝ≥0∞) :=
      hlt_cov.trans_le (by exact_mod_cast hcov_le)
    have hreal : ((C * ε⁻¹ ^ s : ℝ≥0) : ℝ) < ((children n m j).card : ℝ) := by
      have hnn : (C * ε⁻¹ ^ s : ℝ≥0) < ((children n m j).card : ℝ≥0) := by exact_mod_cast hcov_enn
      exact_mod_cast hnn
    have hcalc : ((C * ε⁻¹ ^ s : ℝ≥0) : ℝ) = M * ((2 : ℝ) ^ m) ^ s := by
      have hε_inv : (ε⁻¹ : ℝ) = (A : ℝ)⁻¹ * (2 : ℝ) ^ m := by
        rw [hε_coe, mul_inv, inv_pow, inv_inv]
      calc ((C * ε⁻¹ ^ s : ℝ≥0) : ℝ)
          = M * (A : ℝ) ^ s * ((A : ℝ)⁻¹ * (2 : ℝ) ^ m) ^ s := by
            push_cast [C]; rw [Real.coe_toNNReal M hM.le, hε_inv]
        _ = M * ((A : ℝ) ^ s * ((A : ℝ)⁻¹) ^ s) * ((2 : ℝ) ^ m) ^ s := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ = M * ((2 : ℝ) ^ m) ^ s := by
            rw [← Real.mul_rpow hA_pos.le (by positivity), mul_inv_cancel₀ hA_pos.ne',
              Real.one_rpow, mul_one]
    exact hcalc ▸ hreal.le
  have hroot_large : ∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ m ≥ N,
      M * ((2 : ℝ) ^ m) ^ s ≤ ((Dfin m).card : ℝ) := by
    intro M hM
    obtain ⟨j₀, hj₀⟩ := hDfin_ne 0
    obtain ⟨N, _, hN⟩ := hchildren_large 0 j₀ hj₀ M hM
    exact ⟨N, fun m hm ↦ (hN m hm).trans
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))⟩
  refine ⟨F, hFE, hF_ne, fun r _ hr_pos hr_tend ↦ ?_⟩
  let C_const : ℝ := (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (2 * s)
  have hC_pos : 0 < C_const := by positivity
  let Step (m : ℕ) :=
    {t : ℕ × ℕ × ((Fin d → ℤ) → ℝ) //
      (2 : ℝ)⁻¹ ^ (t.2.1 + 2) ≤ r t.1 ∧ r t.1 < (2 : ℝ)⁻¹ ^ (t.2.1 + 1) ∧
      (∀ j ∈ Dfin t.2.1, 0 < t.2.2 j) ∧ (∀ j ∉ Dfin t.2.1, t.2.2 j = 0) ∧
      (∑ j ∈ Dfin t.2.1, t.2.2 j = 1) ∧
      (∀ j ∈ Dfin t.2.1, t.2.2 j ≤ C_const⁻¹ * ((2 : ℝ)⁻¹ ^ t.2.1) ^ s)}
  have hbase : Nonempty (Step 0) := by
    obtain ⟨N₀, hN₀⟩ := hroot_large C_const hC_pos
    obtain ⟨k₀, _, n₀, hn₀_ge, hn₀_lo, hn₀_hi⟩ := exists_dyadic_level_ge hr_pos hr_tend N₀
    have hcard_ge := hN₀ n₀ hn₀_ge
    have hcard_pos : (0 : ℝ) < ((Dfin n₀).card : ℝ) := by exact_mod_cast (hDfin_ne n₀).card_pos
    let w₀ : (Fin d → ℤ) → ℝ := fun j ↦ if j ∈ Dfin n₀ then ((Dfin n₀).card : ℝ)⁻¹ else 0
    refine ⟨⟨⟨k₀, n₀, w₀⟩, hn₀_lo, hn₀_hi, fun j hj ↦ by simp [w₀, hj, hcard_pos],
      fun j hj ↦ by simp [w₀, hj], by simp [w₀, mul_inv_cancel₀ hcard_pos.ne'], fun j hj ↦ ?_⟩⟩
    simp only [w₀, hj, ↓reduceIte]
    have hpow_eq : ((2 : ℝ)⁻¹ ^ n₀) ^ s = (((2 : ℝ) ^ n₀) ^ s)⁻¹ := by
      rw [inv_pow, Real.inv_rpow (by positivity)]
    rw [hpow_eq, ← mul_inv]
    exact inv_anti₀ (by positivity) hcard_ge
  have hnext : ∀ (m : ℕ) (cur : Step m),
      ∃ nxt : Step (m + 1), cur.1.1 < nxt.1.1 ∧ cur.1.2.1 < nxt.1.2.1 ∧
        ∀ j ∈ Dfin cur.1.2.1,
          ∑ k ∈ children cur.1.2.1 nxt.1.2.1 j, nxt.1.2.2 k = cur.1.2.2 j := by
    intro m ⟨⟨k, n, w⟩, _, _, hw_pos, _, hw_sum, _⟩
    choose Nj _ hNj using fun j hj ↦
      hchildren_large n j hj (C_const * w j) (mul_pos hC_pos (hw_pos j hj))
    let Nmax := max (max (k + 1) (n + 1)) ((Dfin n).attach.sup fun j ↦ Nj j.1 j.2)
    obtain ⟨k', hk'_ge, n', hn'_ge, hn'_lo, hn'_hi⟩ := exists_dyadic_level_ge hr_pos hr_tend Nmax
    have hk_lt : k < k' := lt_of_lt_of_le (Nat.lt_succ_self k)
      ((le_max_left _ _).trans ((le_max_left _ _).trans hk'_ge))
    have hn_lt : n < n' := lt_of_lt_of_le (Nat.lt_succ_self n)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn'_ge))
    have hchild_ge : ∀ j ∈ Dfin n,
        (C_const * w j) * ((2 : ℝ) ^ n') ^ s ≤ ((children n n' j).card : ℝ) := fun j hj ↦
      hNj j hj n' ((Finset.le_sup (f := fun x : {x // x ∈ Dfin n} ↦ Nj x.1 x.2)
        (Finset.mem_attach _ ⟨j, hj⟩)).trans ((le_max_right _ _).trans hn'_ge))
    have hchild_pos : ∀ j ∈ Dfin n, (0 : ℝ) < ((children n n' j).card : ℝ) := fun j hj ↦
      lt_of_lt_of_le (mul_pos (mul_pos hC_pos (hw_pos j hj)) (by positivity)) (hchild_ge j hj)
    have hparent : ∀ c ∈ Dfin n', ∃! j ∈ Dfin n, c ∈ children n n' j := by
      intro c hc
      obtain ⟨x, hx⟩ := nonempty_euclideanDyadicCube n' c
      let j := euclideanDyadicIndexOf n x
      have hxj : x ∈ euclideanDyadicCube n j :=
        (mem_euclideanDyadicCube_iff_eq_indexOf (n := n) (j := j)).mpr rfl
      have hsub : euclideanDyadicCube n' c ⊆ euclideanDyadicCube n j :=
        (subset_or_disjoint_euclideanDyadicCube hn_lt.le c j).resolve_right fun hdisj ↦
          Set.disjoint_left.mp hdisj hx hxj
      refine ⟨j, ⟨hDfin_anc hn_lt.le hc hsub, Finset.mem_filter.mpr ⟨hc, hsub⟩⟩, ?_⟩
      rintro j' ⟨_, hj'c⟩
      exact eq_of_mem_euclideanDyadicCube ((Finset.mem_filter.mp hj'c).2 hx) hxj
    let par : (Fin d → ℤ) → (Fin d → ℤ) := fun c ↦
      if hc : c ∈ Dfin n' then (hparent c hc).choose else 0
    have hpar_mem : ∀ c (hc : c ∈ Dfin n'), par c ∈ Dfin n ∧ c ∈ children n n' (par c) :=
      fun c hc ↦ by simpa [par, hc] using (hparent c hc).choose_spec.1
    have hpar_eq : ∀ {j c}, j ∈ Dfin n → c ∈ children n n' j → par c = j := by
      intro j c hj hc
      have hcD := (Finset.mem_filter.mp hc).1
      simpa [par, hcD] using ((hparent c hcD).choose_spec.2 j ⟨hj, hc⟩).symm
    let w' : (Fin d → ℤ) → ℝ := fun c ↦
      if hc : c ∈ Dfin n' then w (par c) / ((children n n' (par c)).card : ℝ) else 0
    have hchild_sum : ∀ j ∈ Dfin n, ∑ c ∈ children n n' j, w' c = w j := by
      intro j hj
      have hconst : ∀ c ∈ children n n' j, w' c = w j / ((children n n' j).card : ℝ) :=
        fun c hc ↦ by simp only [w', (Finset.mem_filter.mp hc).1, ↓reduceDIte, hpar_eq hj hc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (hchild_pos j hj).ne']
    have hDfin_biUnion : Dfin n' = (Dfin n).biUnion (children n n') := by
      ext c; simp only [Finset.mem_biUnion]
      exact ⟨fun hc ↦ ⟨par c, (hpar_mem c hc).1, (hpar_mem c hc).2⟩,
        fun ⟨_, _, hc⟩ ↦ (Finset.mem_filter.mp hc).1⟩
    have hdisj : Set.PairwiseDisjoint (Dfin n : Set (Fin d → ℤ)) (children n n') :=
      fun _ hj₁ _ hj₂ hne ↦ Finset.disjoint_left.mpr fun _ hc₁ hc₂ ↦
        hne ((hpar_eq hj₁ hc₁).symm.trans (hpar_eq hj₂ hc₂))
    refine ⟨⟨⟨k', n', w'⟩, hn'_lo, hn'_hi,
      fun c hc ↦ by
        simp only [w', hc, ↓reduceDIte]
        exact div_pos (hw_pos _ (hpar_mem c hc).1) (hchild_pos _ (hpar_mem c hc).1),
      fun c hc ↦ by simp [w', hc],
      by rw [hDfin_biUnion, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hchild_sum, hw_sum],
      fun c hc ↦ ?_⟩, hk_lt, hn_lt, hchild_sum⟩
    simp only [w', hc, ↓reduceDIte]
    have hjD := (hpar_mem c hc).1
    have hpow_eq : ((2 : ℝ)⁻¹ ^ n') ^ s = (((2 : ℝ) ^ n') ^ s)⁻¹ := by
      rw [inv_pow, Real.inv_rpow (by positivity)]
    rw [hpow_eq, div_le_iff₀ (hchild_pos _ hjD)]
    have hge := hchild_ge _ hjD
    have hmul : C_const⁻¹ * (((2 : ℝ) ^ n') ^ s)⁻¹ * (C_const * w (par c) * ((2 : ℝ) ^ n') ^ s) =
        w (par c) := by
      have h1 : C_const ≠ 0 := hC_pos.ne'
      have h2 : ((2 : ℝ) ^ n') ^ s ≠ 0 := by positivity
      field_simp
    calc w (par c) = C_const⁻¹ * (((2 : ℝ) ^ n') ^ s)⁻¹ *
            (C_const * w (par c) * ((2 : ℝ) ^ n') ^ s) := hmul.symm
      _ ≤ C_const⁻¹ * (((2 : ℝ) ^ n') ^ s)⁻¹ * ((children n n' (par c)).card : ℝ) := by gcongr
  let seq : (m : ℕ) → Step m := Nat.rec hbase.some (fun m cur ↦ (hnext m cur).choose)
  have hseq_step : ∀ m, (seq m).1.1 < (seq (m + 1)).1.1 ∧ (seq m).1.2.1 < (seq (m + 1)).1.2.1 ∧
      ∀ j ∈ Dfin (seq m).1.2.1,
        ∑ c ∈ children (seq m).1.2.1 (seq (m + 1)).1.2.1 j, (seq (m + 1)).1.2.2 c =
          (seq m).1.2.2 j := fun m ↦ (hnext m (seq m)).choose_spec
  let km : ℕ → ℕ := fun m ↦ (seq m).1.1
  let nm : ℕ → ℕ := fun m ↦ (seq m).1.2.1
  let wm : ℕ → (Fin d → ℤ) → ℝ := fun m ↦ (seq m).1.2.2
  have hkm_mono : StrictMono km := strictMono_nat_of_lt_succ fun m ↦ (hseq_step m).1
  have hnm_mono : StrictMono nm := strictMono_nat_of_lt_succ fun m ↦ (hseq_step m).2.1
  have hwm_sum_desc : ∀ i m, i ≤ m → ∀ j ∈ Dfin (nm i),
      ∑ c ∈ children (nm i) (nm m) j, wm m c = wm i j := by
    intro i m him
    induction m, him using Nat.le_induction with
    | base =>
      intro j hj
      have hch : children (nm i) (nm i) j = {j} := by
        ext c; simp only [children, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hsub⟩ ↦ let ⟨x, hx⟩ := nonempty_euclideanDyadicCube (nm i) c
          eq_of_mem_euclideanDyadicCube hx (hsub hx), fun h ↦ by subst h; exact ⟨hj, subset_rfl⟩⟩
      rw [hch, Finset.sum_singleton]
    | succ m him ih =>
      intro j hj
      have hbi : children (nm i) (nm (m + 1)) j =
          (children (nm i) (nm m) j).biUnion (children (nm m) (nm (m + 1))) := by
        ext c; simp only [children, Finset.mem_filter, Finset.mem_biUnion]
        refine ⟨fun ⟨hcD, hsub_ij⟩ ↦ ?_, fun ⟨_, ⟨_, h1⟩, hcD, h2⟩ ↦ ⟨hcD, h2.trans h1⟩⟩
        obtain ⟨x, hx⟩ := nonempty_euclideanDyadicCube (nm (m + 1)) c
        let b := euclideanDyadicIndexOf (nm m) x
        have hxb : x ∈ euclideanDyadicCube (nm m) b :=
          (mem_euclideanDyadicCube_iff_eq_indexOf (n := nm m) (j := b)).mpr rfl
        have hsub_cb : euclideanDyadicCube (nm (m + 1)) c ⊆ euclideanDyadicCube (nm m) b :=
          (subset_or_disjoint_euclideanDyadicCube
            (hnm_mono.monotone (Nat.le_succ m)) c b).resolve_right
            fun hdisj ↦ Set.disjoint_left.mp hdisj hx hxb
        have hsub_bj : euclideanDyadicCube (nm m) b ⊆ euclideanDyadicCube (nm i) j :=
          (subset_or_disjoint_euclideanDyadicCube (hnm_mono.monotone him) b j).resolve_right
            fun hdisj ↦ Set.disjoint_left.mp hdisj hxb (hsub_ij hx)
        exact ⟨b, ⟨hDfin_anc (hnm_mono.monotone (Nat.le_succ m)) hcD hsub_cb, hsub_bj⟩,
          hcD, hsub_cb⟩
      have hdisj : Set.PairwiseDisjoint (children (nm i) (nm m) j : Set (Fin d → ℤ))
          (children (nm m) (nm (m + 1))) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
        fun c hc₁ hc₂ ↦ let ⟨x, hx⟩ := nonempty_euclideanDyadicCube (nm (m + 1)) c
          hne (eq_of_mem_euclideanDyadicCube
            ((Finset.mem_filter.mp hc₁).2 hx) ((Finset.mem_filter.mp hc₂).2 hx))
      rw [hbi, Finset.sum_biUnion hdisj,
        Finset.sum_congr rfl fun b hb ↦ (hseq_step m).2.2 b (Finset.mem_filter.mp hb).1]
      exact ih j hj
  let pt : ∀ m, (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun m j ↦
    if hj : j ∈ Dfin (nm m) then (hF₀_cube_ne (nm m) j hj).choose else 0
  let μm : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun m ↦
    ∑ j ∈ Dfin (nm m), ENNReal.ofReal (wm m j) • Measure.dirac (pt m j)
  have hμm_prob : ∀ m, μm m ∈ probMeasuresOn F := fun m ↦ by
    have hspec := (seq m).2
    have huniv : μm m Set.univ = 1 := by
      have h1 : μm m Set.univ = ∑ j ∈ Dfin (nm m), ENNReal.ofReal (wm m j) := by
        simp [μm]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ (hspec.2.2.1 j hj).le),
        hspec.2.2.2.2.1, ENNReal.ofReal_one]
    have hcompl : μm m Fᶜ = 0 := by
      have h1 : μm m Fᶜ =
          ∑ j ∈ Dfin (nm m), ENNReal.ofReal (wm m j) * Measure.dirac (pt m j) Fᶜ := by
        simp [μm]
      rw [h1]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hpt_F : pt m j ∈ F := by
        simpa [pt, hj] using subset_closure (hF₀_cube_ne (nm m) j hj).choose_spec.1
      rw [Measure.dirac_apply' _ isClosed_closure.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpt_F), mul_zero]
    exact ⟨⟨huniv⟩, hcompl⟩
  have hμm_cube : ∀ i m, i ≤ m → ∀ j : Fin d → ℤ,
      μm m (euclideanDyadicCube (nm i) j) = ENNReal.ofReal (wm i j) := by
    intro i m him j
    have happly : μm m (euclideanDyadicCube (nm i) j) =
        ∑ c ∈ Dfin (nm m), ENNReal.ofReal (wm m c) *
          (euclideanDyadicCube (nm i) j).indicator 1 (pt m c) := by
      simp [μm, Measure.dirac_apply' _ (measurableSet_euclideanDyadicCube (nm i) j)]
    have hmem_iff : ∀ c ∈ Dfin (nm m),
        pt m c ∈ euclideanDyadicCube (nm i) j ↔ c ∈ children (nm i) (nm m) j := fun c hc ↦ by
      have hpt_c : pt m c ∈ euclideanDyadicCube (nm m) c := by
        simpa [pt, hc] using (hF₀_cube_ne (nm m) c hc).choose_spec.2
      exact ⟨fun hpt_j ↦ Finset.mem_filter.mpr ⟨hc,
          (subset_or_disjoint_euclideanDyadicCube (hnm_mono.monotone him) c j).resolve_right
            fun hdisj ↦ Set.disjoint_left.mp hdisj hpt_c hpt_j⟩,
        fun hc_ch ↦ (Finset.mem_filter.mp hc_ch).2 hpt_c⟩
    have hsum_eq : ∑ c ∈ Dfin (nm m),
        ENNReal.ofReal (wm m c) * (euclideanDyadicCube (nm i) j).indicator 1 (pt m c) =
        ∑ c ∈ children (nm i) (nm m) j, ENNReal.ofReal (wm m c) := by
      have hfilt : (Dfin (nm m)).filter (fun c ↦ pt m c ∈ euclideanDyadicCube (nm i) j) =
          children (nm i) (nm m) j := by
        ext c; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hc, hpt⟩ ↦ (hmem_iff c hc).mp hpt,
          fun hch ↦ ⟨(Finset.mem_filter.mp hch).1,
            (hmem_iff c (Finset.mem_filter.mp hch).1).mpr hch⟩⟩
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with h
      · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem h, mul_zero]
    rw [happly, hsum_eq]
    by_cases hj : j ∈ Dfin (nm i)
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun c hc ↦
        ((seq m).2.2.2.1 c (Finset.mem_filter.mp hc).1).le), hwm_sum_desc i m him j hj]
    · have hempty : children (nm i) (nm m) j = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
          hj (hDfin_anc (hnm_mono.monotone him) (Finset.mem_filter.mp hc).1
            (Finset.mem_filter.mp hc).2)
      rw [hempty, Finset.sum_empty]
      change (0 : ℝ≥0∞) = ENNReal.ofReal ((seq i).1.2.2 j)
      rw [(seq i).2.2.2.2.1 j hj, ENNReal.ofReal_zero]
  obtain ⟨ψ, μ, hψ_mono, hμ_F, hμ_open, hμ_closed⟩ :=
    exists_tendsto_subseq_of_compact_support (hE.of_isClosed_subset isClosed_closure hFE) hμm_prob
  have hμ_E : μ ∈ probMeasuresOn E :=
    ⟨hμ_F.1, measure_mono_null (Set.compl_subset_compl.mpr hFE) hμ_F.2⟩
  have hμ_supp : μ.support = F := by
    apply Set.Subset.antisymm ((mem_probMeasuresOn_iff_support_subset isClosed_closure).mp hμ_F).2
    intro x hxF
    rw [Measure.mem_support_iff_forall]
    intro V hV_nhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    have htend_diam : Tendsto (fun m : ℕ ↦ Real.sqrt d * (2 : ℝ)⁻¹ ^ (nm m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using (h1.comp hnm_mono.tendsto_atTop).const_mul (Real.sqrt d)
    obtain ⟨m, hm_diam⟩ := (htend_diam.eventually (gt_mem_nhds hε)).exists
    have hF_sub_clos : F ⊆ ⋃ j ∈ Dfin (nm m), closure (euclideanDyadicCube (nm m) j) :=
      closure_minimal ((Set.iInter_subset Fn (nm m)).trans (Set.iUnion₂_mono fun _ _ ↦
        subset_closure)) ((Dfin (nm m)).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
    obtain ⟨j, hjD, hxj⟩ := Set.mem_iUnion₂.mp (hF_sub_clos hxF)
    have hclos_sub_V : closure (euclideanDyadicCube (nm m) j) ⊆ V := fun y hy ↦ by
      have h1 := Metric.dist_le_diam_of_mem (isBounded_euclideanDyadicCube (nm m) j).closure hy hxj
      rw [Metric.diam_closure] at h1
      exact hball (Metric.mem_ball.mpr ((h1.trans (diam_euclideanDyadicCube_le (nm m) j)).trans_lt
        hm_diam))
    have hlim_ge : ENNReal.ofReal (wm m j) ≤
        Filter.limsup (fun k ↦ μm (ψ k) (closure (euclideanDyadicCube (nm m) j))) atTop := by
      refine Filter.le_limsup_of_frequently_le
        ((Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩).frequently) (by isBoundedDefault)
      calc ENNReal.ofReal (wm m j)
          = μm (ψ k) (euclideanDyadicCube (nm m) j) :=
            (hμm_cube m (ψ k) (hk.trans (hψ_mono.id_le k)) j).symm
        _ ≤ μm (ψ k) (closure (euclideanDyadicCube (nm m) j)) := measure_mono subset_closure
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (wm m j) :=
          ENNReal.ofReal_pos.mpr ((seq m).2.2.2.1 j hjD)
      _ ≤ Filter.limsup (fun k ↦ μm (ψ k) (closure (euclideanDyadicCube (nm m) j))) atTop :=
          hlim_ge
      _ ≤ μ (closure (euclideanDyadicCube (nm m) j)) := hμ_closed _ isClosed_closure
      _ ≤ μ V := measure_mono hclos_sub_V
  refine ⟨km, hkm_mono, μ, hμ_E, hμ_supp, fun x i ↦ ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    interior (⋃ j ∈ adjacentDyadicIndices (nm i) x, euclideanDyadicCube (nm i) j)
  have hU_bound : ∀ᶠ k in atTop, μm (ψ k) U ≤ ENNReal.ofReal ((r (km i)) ^ s) := by
    refine Filter.eventually_atTop.mpr ⟨i, fun k hk ↦ ?_⟩
    have hik : i ≤ ψ k := hk.trans (hψ_mono.id_le k)
    calc μm (ψ k) U
        ≤ μm (ψ k) (⋃ j ∈ adjacentDyadicIndices (nm i) x, euclideanDyadicCube (nm i) j) :=
          measure_mono interior_subset
      _ ≤ ∑ j ∈ adjacentDyadicIndices (nm i) x, μm (ψ k) (euclideanDyadicCube (nm i) j) :=
          measure_biUnion_finset_le _ _
      _ = ∑ j ∈ adjacentDyadicIndices (nm i) x, ENNReal.ofReal (wm i j) :=
          Finset.sum_congr rfl fun j _ ↦ hμm_cube i (ψ k) hik j
      _ ≤ ∑ _j ∈ adjacentDyadicIndices (nm i) x,
            ENNReal.ofReal (C_const⁻¹ * ((2 : ℝ)⁻¹ ^ nm i) ^ s) := by
          refine Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal ?_
          by_cases hj : j ∈ Dfin (nm i)
          · exact (seq i).2.2.2.2.2.2 j hj
          · change (seq i).1.2.2 j ≤ _; rw [(seq i).2.2.2.2.1 j hj]; positivity
      _ = ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_const⁻¹ * ((2 : ℝ)⁻¹ ^ nm i) ^ s) := by
          rw [Finset.sum_const, card_adjacentDyadicIndices, nsmul_eq_mul]
      _ = ENNReal.ofReal (((2 : ℝ) ^ (d : ℝ)) * (C_const⁻¹ * ((2 : ℝ)⁻¹ ^ nm i) ^ s)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp [Real.rpow_natCast]
      _ ≤ ENNReal.ofReal ((r (km i)) ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ (d : ℝ) * (C_const⁻¹ * ((2 : ℝ)⁻¹ ^ nm i) ^ s) =
              ((2 : ℝ)⁻¹ ^ (nm i + 2)) ^ s := by
            have h2d : (2 : ℝ) ^ (d : ℝ) ≠ 0 := by positivity
            have h2s : ((2 : ℝ) ^ (2 * s))⁻¹ = ((2 : ℝ)⁻¹ ^ 2) ^ s := by
              rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) 2,
                ← Real.rpow_mul (by positivity)]; norm_num
            calc (2 : ℝ) ^ (d : ℝ) * (C_const⁻¹ * ((2 : ℝ)⁻¹ ^ nm i) ^ s)
                = ((2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (d : ℝ))⁻¹) *
                    (((2 : ℝ) ^ (2 * s))⁻¹ * ((2 : ℝ)⁻¹ ^ nm i) ^ s) := by
                  simp only [C_const, mul_inv]; ring
              _ = ((2 : ℝ)⁻¹ ^ 2) ^ s * ((2 : ℝ)⁻¹ ^ nm i) ^ s := by
                  rw [mul_inv_cancel₀ h2d, one_mul, h2s]
              _ = ((2 : ℝ)⁻¹ ^ (nm i + 2)) ^ s := by
                  rw [← Real.mul_rpow (by positivity) (by positivity), ← pow_add, add_comm]
          rw [h1]
          exact Real.rpow_le_rpow (by positivity) (seq i).2.1 hs.le
  calc μ (Metric.closedBall x (r (km i)))
      ≤ μ U := measure_mono (closedBall_subset_interior_biUnion_adjacentDyadicIndices (seq i).2.2.1)
    _ ≤ Filter.liminf (fun k ↦ μm (ψ k) U) atTop := hμ_open U isOpen_interior
    _ ≤ ENNReal.ofReal ((r (km i)) ^ s) :=
        Filter.liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ by
          obtain ⟨_, hk1, hk2⟩ := (hb.and hU_bound).exists; exact hk1.trans hk2

end DyadicTree

section ModifiedLowerBoxCharacterizations

private lemma limsup_ballCorrelation_iInf_le_modifiedLowerBoxDim {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
      ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
        ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
          Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop) ≤
      modifiedLowerBoxDim E := by
  refine iSup_le fun F ↦ iSup_le fun hFE ↦ iSup_le fun hF_ne ↦ ?_
  by_cases hF_closed : IsClosed F
  · rw [modifiedLowerBoxDim_def]
    refine le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun hcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := exists_mem_cover_measure_pos hFE hF_ne hF_closed hK hcov
    refine le_trans ?_ (le_iSup (fun i ↦ lowerBoxDim (K i)) i₀)
    by_cases htop : lowerBoxDim (K i₀) = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let t : ℝ := (lowerBoxDim (K i₀)).toReal + (ε : ℝ)
    have ht_eq : ENNReal.ofReal t = lowerBoxDim (K i₀) + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
        ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]
    have hlt : lowerBoxDim (K i₀) < ENNReal.ofReal t := by
      rw [ht_eq]; exact ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hε).ne'
    rw [lowerBoxDim_eq_liminf_iInf_ballCorrelation] at hlt
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hex_seq : ∀ n : ℕ, ∀ b : ℝ, 0 < b → ∃ r : ℝ, 0 < r ∧ r < min b (1 / (n + 2 : ℝ)) ∧
        scaleLogRatio (⨅ ν ∈ probMeasuresOn (K i₀), ballCorrelation ν r) r < ENNReal.ofReal t := by
      intro n b hb
      have hmem := Ioo_mem_nhdsGT (lt_min hb (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ)))
      obtain ⟨r, hr_lt, hr0, hr1⟩ := (hfreq.and_eventually
        (Filter.eventually_iff.mpr (Filter.mem_of_superset hmem fun _ h ↦ h))).exists
      exact ⟨r, hr0, hr1, hr_lt⟩
    let RStep (n : ℕ) := {r : ℝ // 0 < r ∧ r < 1 / (n + 2 : ℝ) ∧
      scaleLogRatio (⨅ ν ∈ probMeasuresOn (K i₀), ballCorrelation ν r) r < ENNReal.ofReal t}
    let rstep : (n : ℕ) → RStep n := Nat.rec
      (let h := (hex_seq 0 1 zero_lt_one).choose_spec
       ⟨_, h.1, lt_of_lt_of_le h.2.1 (min_le_right _ _), h.2.2⟩)
      (fun n cur ↦
       let h := (hex_seq (n + 1) cur.1 cur.2.1).choose_spec
       ⟨_, h.1, lt_of_lt_of_le h.2.1 (min_le_right _ _), h.2.2⟩)
    let r : ℕ → ℝ := fun n ↦ (rstep n).1
    have hr_pos : ∀ n, 0 < r n := fun n ↦ (rstep n).2.1
    have hr_lt_inv : ∀ n, r n < 1 / (n + 2 : ℝ) := fun n ↦ (rstep n).2.2.1
    have hr_anti : StrictAnti r := strictAnti_nat_of_succ_lt fun n ↦
      lt_of_lt_of_le (hex_seq (n + 1) (rstep n).1 (rstep n).2.1).choose_spec.2.1 (min_le_left _ _)
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
            (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
          ext n; simp only [Function.comp_apply]; push_cast; ring
        rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      exact squeeze_zero (fun n ↦ (hr_pos n).le) (fun n ↦ (hr_lt_inv n).le) hdiv
    have hr_lt1 : ∀ n, r n < 1 := fun n ↦
      (hr_lt_inv n).trans (div_lt_one (by positivity) |>.mpr (by linarith))
    rw [← ht_eq]
    refine iInf₂_le_of_le r ⟨hr_anti, hr_pos, hr_tend⟩ ?_
    refine iSup₂_le fun μ ⟨hμ_prob, hμ_supp⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ_prob.1
    let c : ℝ≥0∞ := μ (K i₀)
    have hc_ne0 : c ≠ 0 := (hi₀ μ hμ_supp).ne'
    have hc_netop : c ≠ ⊤ := measure_ne_top μ (K i₀)
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := c⁻¹ • μ.restrict (K i₀)
    have hν_prob : ν ∈ probMeasuresOn (K i₀) :=
      ⟨⟨by simp [ν, c, smul_eq_mul, ENNReal.inv_mul_cancel hc_ne0 hc_netop]⟩,
       by simp [ν, Measure.restrict_apply (hK i₀).isClosed.isOpen_compl.measurableSet]⟩
    have hcorr_le : ∀ n, (c * c) * ballCorrelation ν (r n) ≤ ballCorrelation μ (r n) := fun n ↦ by
      rw [ballCorrelation_def, ballCorrelation_def]
      calc (c * c) * ∫⁻ x, ν (Metric.closedBall x (r n)) ∂ν
          = (c * c) * (c⁻¹ * ∫⁻ x, (c⁻¹ * (μ.restrict (K i₀)) (Metric.closedBall x (r n)))
              ∂(μ.restrict (K i₀))) := by
            simp [ν, lintegral_smul_measure, smul_eq_mul]
        _ = (c * c) * (c⁻¹ * (c⁻¹ * ∫⁻ x, (μ.restrict (K i₀)) (Metric.closedBall x (r n))
              ∂(μ.restrict (K i₀)))) := by
            rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc_ne0)]
        _ = ((c * c⁻¹) * (c * c⁻¹)) * ∫⁻ x, (μ.restrict (K i₀)) (Metric.closedBall x (r n))
              ∂(μ.restrict (K i₀)) := by ring
        _ = ∫⁻ x, (μ.restrict (K i₀)) (Metric.closedBall x (r n)) ∂(μ.restrict (K i₀)) := by
            rw [ENNReal.mul_inv_cancel hc_ne0 hc_netop, mul_one, one_mul]
        _ ≤ ∫⁻ x, μ (Metric.closedBall x (r n)) ∂(μ.restrict (K i₀)) :=
            lintegral_mono fun _ ↦ Measure.restrict_apply_le _ _
        _ ≤ ∫⁻ x, μ (Metric.closedBall x (r n)) ∂μ :=
            lintegral_mono' Measure.restrict_le_self le_rfl
    calc Filter.limsup (fun k ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop
        ≤ Filter.limsup (fun k ↦ scaleLogRatio ((c * c) * ballCorrelation ν (r k)) (r k)) atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
            scaleLogRatio_anti_left (hcorr_le n) (hr_pos n) (hr_lt1 n))
      _ = Filter.limsup (fun k ↦ scaleLogRatio (ballCorrelation ν (r k)) (r k)) atTop :=
          limsup_scaleLogRatio_mul_const (mul_ne_zero hc_ne0 hc_ne0)
            (ENNReal.mul_ne_top hc_netop hc_netop) hr_pos hr_tend _
      _ ≤ ENNReal.ofReal t :=
          Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n ↦
            (scaleLogRatio_anti_left (iInf₂_le ν hν_prob) (hr_pos n) (hr_lt1 n)).trans
              (rstep n).2.2.2.le)
  · let r : ℕ → ℝ := fun k ↦ 1 / (k + 2 : ℝ)
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have heq : r = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
        ext n; simp only [r, Function.comp_apply]; push_cast; ring
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine iInf₂_le_of_le r ⟨strictAnti_nat_of_succ_lt fun k ↦
        one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith),
      fun k ↦ by positivity, hr_tend⟩ ?_
    exact iSup₂_le fun μ ⟨_, hsupp⟩ ↦ (hF_closed (hsupp ▸ Measure.isClosed_support)).elim

private lemma iSup_exists_subseq_le_limsup_scaleLogRatio {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
      ∀ (r : ℕ → ℝ), StrictAnti r → (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧
          ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
            IsFiniteMeasure μ ∧ μ.support = F ∧
            ∀ (x : EuclideanSpace ℝ (Fin d)) (i : ℕ),
              μ (Metric.closedBall x (r (φ i))) ≤ ENNReal.ofReal ((r (φ i)) ^ s)),
      ENNReal.ofReal s) ≤
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop := by
  refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun ⟨F, hFE, hF_ne, hF⟩ ↦
    le_iSup₂_of_le F hFE <| le_iSup_of_le hF_ne <| le_iInf₂ fun r ⟨hr_anti, hr_pos, hr_tend⟩ ↦ ?_
  obtain ⟨φ, hφ_mono, μ, hμ_fin, hμ_supp, hμ_ball⟩ := hF r hr_anti hr_pos hr_tend
  refine le_iSup₂_of_le μ ⟨hμ_fin, hμ_supp⟩ <|
    Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp
    ((hr_tend.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one))
  rw [Filter.frequently_atTop]
  intro N
  let i := max N I
  exact ⟨φ i, (le_max_left N I).trans (hφ_mono.id_le i), le_iInf₂ fun x _ ↦
    ofReal_le_scaleLogRatio_of_le_rpow (hr_pos (φ i)) (hI i (le_max_right N I)) (hμ_ball x i)⟩

private lemma iSup_measure_fin_eq_prob {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hFE : F ⊆ E) (hF_ne : F.Nonempty)
    (G : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hscale : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
      μ.support = F → G μ ≤ G ((μ Set.univ)⁻¹ • μ)) :
    (⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F), G μ) =
      ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
        G μ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ ⟨_, hμ_supp⟩ ↦ ?_
    obtain ⟨hν_prob, hν_supp⟩ := normalize_mem_probMeasuresOn hFE hF_ne hμ_supp
    exact (hscale μ hμ_supp).trans (le_iSup₂_of_le ((μ Set.univ)⁻¹ • μ) ⟨hν_prob, hν_supp⟩ le_rfl)
  · exact iSup₂_le fun μ ⟨hμ_prob, hμ_supp⟩ ↦
      le_iSup₂_of_le μ ⟨have := hμ_prob.1; inferInstance, hμ_supp⟩ le_rfl

private lemma limsup_iInf_scaleLogRatio_smul {ι : Type*} (S : ℕ → Set ι)
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Tendsto r atTop (𝓝 0))
    (A : ℕ → ι → Set (EuclideanSpace ℝ (Fin d))) :
    Filter.limsup (fun k ↦ ⨅ x ∈ S k, scaleLogRatio ((c • μ) (A k x)) (r k)) atTop =
      Filter.limsup (fun k ↦ ⨅ x ∈ S k, scaleLogRatio (μ (A k x)) (r k)) atTop := by
  have hcongr : ∀ᶠ k in atTop,
      (⨅ x ∈ S k, scaleLogRatio (μ (A k x)) (r k)) =
        scaleLogRatio (⨆ x ∈ S k, μ (A k x)) (r k) := by
    filter_upwards [hr_tend.eventually (gt_mem_nhds zero_lt_one)] with k hk1
    rw [scaleLogRatio_iSup _ (hr_pos k) hk1]
    exact iInf_congr fun _ ↦ (scaleLogRatio_iSup _ (hr_pos k) hk1).symm
  have hcongr_c : ∀ᶠ k in atTop,
      (⨅ x ∈ S k, scaleLogRatio ((c • μ) (A k x)) (r k)) =
        scaleLogRatio (c * (⨆ x ∈ S k, μ (A k x))) (r k) := by
    filter_upwards [hr_tend.eventually (gt_mem_nhds zero_lt_one)] with k hk1
    rw [ENNReal.mul_iSup]
    simp_rw [ENNReal.mul_iSup]
    rw [scaleLogRatio_iSup _ (hr_pos k) hk1]
    refine iInf_congr fun _ ↦ ?_
    rw [scaleLogRatio_iSup _ (hr_pos k) hk1]
    simp [smul_apply, smul_eq_mul]
  rw [Filter.limsup_congr hcongr, Filter.limsup_congr hcongr_c,
    limsup_scaleLogRatio_mul_const hc0 hctop hr_pos hr_tend]

private lemma iSup_limsup_scaleLogRatio_fin_eq_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
      ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
        ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
          Filter.limsup
            (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop) =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop :=
  iSup_congr fun _ ↦ iSup_congr fun hFE ↦ iSup_congr fun hF_ne ↦
    iInf_congr fun r ↦ iInf_congr fun ⟨_, hr_pos, hr_tend⟩ ↦
      iSup_measure_fin_eq_prob hFE hF_ne _ fun μ _ hμ_supp ↦
        (limsup_iInf_scaleLogRatio_smul (fun _ ↦ E)
          (ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ))
          (ENNReal.inv_ne_top.mpr (measure_pos_of_support_eq_nonempty hF_ne hμ_supp).ne')
          hr_pos hr_tend (fun k x ↦ Metric.closedBall x (r k))).symm.le

private lemma iSup_limsup_ballCorrelation_fin_eq_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
      ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
        ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
          Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop) =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop :=
  iSup_congr fun _ ↦ iSup_congr fun hFE ↦ iSup_congr fun hF_ne ↦
    iInf_congr fun r ↦ iInf_congr fun ⟨_, hr_pos, hr_tend⟩ ↦
      iSup_measure_fin_eq_prob hFE hF_ne _ fun μ _ hμ_supp ↦ by
        have hc0 : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ)
        have hctop : (μ Set.univ)⁻¹ ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (measure_pos_of_support_eq_nonempty hF_ne hμ_supp).ne'
        have hcorr : ∀ k, ballCorrelation ((μ Set.univ)⁻¹ • μ) (r k) =
            ((μ Set.univ)⁻¹ * (μ Set.univ)⁻¹) * ballCorrelation μ (r k) := fun k ↦ by
          rw [ballCorrelation_def, ballCorrelation_def]
          simp only [smul_apply, lintegral_smul_measure, smul_eq_mul]
          rw [lintegral_const_mul' _ _ hctop, mul_assoc]
        simp_rw [hcorr]
        rw [limsup_scaleLogRatio_mul_const (mul_ne_zero hc0 hc0) (ENNReal.mul_ne_top hctop hctop)
          hr_pos hr_tend]

private lemma iSup_limsup_scaleLogRatio_le_ballCorrelation {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
      ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
        ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
          Filter.limsup
            (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop) ≤
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop := by
  refine iSup_mono fun F ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    iInf_mono fun r ↦ iInf_mono fun ⟨_, hr_pos, hr_tend⟩ ↦
      iSup_mono fun μ ↦ iSup_mono fun ⟨hμ_prob, _⟩ ↦ Filter.limsup_le_limsup ?_
  filter_upwards [hr_tend.eventually (gt_mem_nhds zero_lt_one)] with k hk1
  have h1 : (⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) =
      scaleLogRatio (⨆ x ∈ E, μ (Metric.closedBall x (r k))) (r k) := by
    rw [scaleLogRatio_iSup _ (hr_pos k) hk1]
    exact iInf_congr fun _ ↦ (scaleLogRatio_iSup _ (hr_pos k) hk1).symm
  rw [h1]
  exact scaleLogRatio_anti_left (ballCorrelation_le_iSup_measure_closedBall hμ_prob (r k))
    (hr_pos k) hk1

/-- Subsequence ball-Frostman characterization (probability-measure form): for compact
$E \subseteq \mathbb{R}^d$, $\underline{\dim}_{\mathrm{MB}} E$ is the supremum of $s \ge 0$
admitting a nonempty subset $F \subseteq E$ such that every sequence $r_k \downarrow 0$ has a
subsequence $r_{k_i}$ and a probability measure $\mu \in \mathcal{P}(E)$ with $\mathrm{spt}\,\mu =
F$ satisfying $\mu(\overline{B}(x, r_{k_i})) \le r_{k_i}^s$ for all $x \in \mathbb{R}^d$ and $i$. -/
theorem modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_closedBall_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
        ∀ (r : ℕ → ℝ), StrictAnti r → (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧
            ∃ μ ∈ probMeasuresOn E, μ.support = F ∧
              ∀ (x : EuclideanSpace ℝ (Fin d)) (i : ℕ),
                μ (Metric.closedBall x (r (φ i))) ≤ ENNReal.ofReal ((r (φ i)) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_ofReal_lt fun s hs0 hlt ↦
      le_iSup_of_le s <| le_iSup_of_le hs0.le <| le_iSup_of_le
        (exists_subseq_probMeasure_closedBall_le_of_lt_modifiedLowerBoxDim hE hs0 hlt) le_rfl
  · calc _ ≤ ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
          ∀ (r : ℕ → ℝ), StrictAnti r → (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
            ∃ (φ : ℕ → ℕ), StrictMono φ ∧
              ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
                IsFiniteMeasure μ ∧ μ.support = F ∧
                ∀ (x : EuclideanSpace ℝ (Fin d)) (i : ℕ),
                  μ (Metric.closedBall x (r (φ i))) ≤ ENNReal.ofReal ((r (φ i)) ^ s)),
          ENNReal.ofReal s :=
          iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun ⟨F, hFE, hF_ne, hF⟩ ↦
            le_iSup_of_le ⟨F, hFE, hF_ne, fun r h1 h2 h3 ↦
              let ⟨φ, hφ, μ, hμ, hsupp, hball⟩ := hF r h1 h2 h3
              ⟨φ, hφ, μ, have := hμ.1; inferInstance, hsupp, hball⟩⟩ le_rfl
      _ ≤ _ := iSup_exists_subseq_le_limsup_scaleLogRatio
      _ = _ := iSup_limsup_scaleLogRatio_fin_eq_prob
      _ ≤ _ := iSup_limsup_scaleLogRatio_le_ballCorrelation
      _ ≤ modifiedLowerBoxDim E := limsup_ballCorrelation_iInf_le_modifiedLowerBoxDim

/-- Subsequence ball-Frostman characterization (finite-measure form): for compact
$E \subseteq \mathbb{R}^d$,
$\underline{\dim}_{\mathrm{MB}} E$ is the supremum of $s \ge 0$ admitting a nonempty subset
$F \subseteq E$ such that every sequence $r_k \downarrow 0$ has a subsequence $r_{k_i}$ and a
finite Borel measure $\mu$ with $\mathrm{spt}\,\mu = F$ satisfying $\mu(\overline{B}(x, r_{k_i}))
\le r_{k_i}^s$ for all $x \in \mathbb{R}^d$ and $i$. -/
theorem modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_closedBall_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
        ∀ (r : ℕ → ℝ), StrictAnti r → (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧
            ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
              IsFiniteMeasure μ ∧ μ.support = F ∧
              ∀ (x : EuclideanSpace ℝ (Fin d)) (i : ℕ),
                μ (Metric.closedBall x (r (φ i))) ≤ ENNReal.ofReal ((r (φ i)) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · rw [modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_closedBall_le hE]
    exact iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun ⟨F, hFE, hF_ne, hF⟩ ↦
      le_iSup_of_le ⟨F, hFE, hF_ne, fun r h1 h2 h3 ↦
        let ⟨φ, hφ, μ, hμ, hsupp, hball⟩ := hF r h1 h2 h3
        ⟨φ, hφ, μ, have := hμ.1; inferInstance, hsupp, hball⟩⟩ le_rfl
  · calc _ ≤ _ := iSup_exists_subseq_le_limsup_scaleLogRatio
      _ = _ := iSup_limsup_scaleLogRatio_fin_eq_prob
      _ ≤ _ := iSup_limsup_scaleLogRatio_le_ballCorrelation
      _ ≤ modifiedLowerBoxDim E := limsup_ballCorrelation_iInf_le_modifiedLowerBoxDim

/-- Limsup ball-measure characterization (finite-measure form): for compact
$E \subseteq \mathbb{R}^d$,
$\underline{\dim}_{\mathrm{MB}} E = \sup_{\emptyset \ne F \subseteq E} \inf_{r_k \downarrow 0}
\sup_{\mu : \mathrm{spt}\,\mu = F} \limsup_{k \to \infty} \inf_{x \in E}
\log \mu(\overline{B}(x, r_k)) / \log r_k$. -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop := by
  refine le_antisymm ?_ ?_
  · rw [modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_closedBall_le hE]
    exact iSup_exists_subseq_le_limsup_scaleLogRatio
  · calc _ = _ := iSup_limsup_scaleLogRatio_fin_eq_prob
      _ ≤ _ := iSup_limsup_scaleLogRatio_le_ballCorrelation
      _ ≤ modifiedLowerBoxDim E := limsup_ballCorrelation_iInf_le_modifiedLowerBoxDim

/-- Limsup ball-measure characterization of $\underline{\dim}_{\mathrm{MB}} E$
(probability-measure form) for compact $E \subseteq \mathbb{R}^d$. -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop := by
  rw [← iSup_limsup_scaleLogRatio_fin_eq_prob]
  exact modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio hE

/-- Ball-correlation characterization (probability-measure form): for compact
$E \subseteq \mathbb{R}^d$, $\underline{\dim}_{\mathrm{MB}} E = \sup_{\emptyset \ne F \subseteq E}
\inf_{r_k \downarrow 0} \sup_{\mu \in \mathcal{P}(E),\, \mathrm{spt}\,\mu = F}
\limsup_{k \to \infty} \log(\int \mu(\overline{B}(x, r_k))\,\mathrm{d}\mu(x)) / \log r_k$. -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop := by
  refine le_antisymm ?_ limsup_ballCorrelation_iInf_le_modifiedLowerBoxDim
  rw [modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio_prob hE]
  exact iSup_limsup_scaleLogRatio_le_ballCorrelation

/-- Finite-measure form of the ball-correlation
characterization of $\underline{\dim}_{\mathrm{MB}} E$ for compact $E \subseteq \mathbb{R}^d$. -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
            Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (r k)) (r k)) atTop := by
  rw [iSup_limsup_ballCorrelation_fin_eq_prob]
  exact modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation_prob hE

private lemma iSup_exists_subseq_dyadic_le_limsup {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (P : Measure (EuclideanSpace ℝ (Fin d)) → Prop) :
    (⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
      ∀ (n : ℕ → ℕ), StrictMono n →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧
          ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
            P μ ∧ μ.support = F ∧
            ∀ (i : ℕ), ∀ C ∈ euclideanDyadicCubes d (n (φ i)),
              μ C ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n (φ i)) ^ s)),
      ENNReal.ofReal s) ≤
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : P μ ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ C ∈ euclideanDyadicCubes d (n k), dyadicLogRatio (μ C) (n k))
              atTop := by
  refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun ⟨F, hFE, hF_ne, hF⟩ ↦
    le_iSup₂_of_le F hFE <| le_iSup_of_le hF_ne <| le_iInf₂ fun n hn ↦ ?_
  obtain ⟨φ, hφ_mono, μ, hP, hsupp, hμ_cube⟩ := hF n hn
  refine le_iSup₂_of_le μ ⟨hP, hsupp⟩ <| Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  let i := max N 1
  have h1 : 1 ≤ n (φ i) := (le_max_right N 1).trans ((hφ_mono.id_le i).trans (hn.id_le _))
  exact ⟨φ i, (le_max_left N 1).trans (hφ_mono.id_le i), le_iInf₂ fun C hC ↦
    ofReal_le_dyadicLogRatio_of_le_rpow h1 (hμ_cube i C hC)⟩

private lemma iSup_limsup_dyadicLogRatio_fin_eq_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
      ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
        ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
          Filter.limsup
            (fun k : ℕ ↦ ⨅ C ∈ euclideanDyadicCubes d (n k), dyadicLogRatio (μ C) (n k)) atTop) =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ C ∈ euclideanDyadicCubes d (n k), dyadicLogRatio (μ C) (n k))
              atTop :=
  iSup_congr fun _ ↦ iSup_congr fun hFE ↦ iSup_congr fun hF_ne ↦
    iInf_congr fun n ↦ iInf_congr fun hn ↦
      iSup_measure_fin_eq_prob hFE hF_ne _ fun μ _ hμ_supp ↦ by
        simp_rw [dyadicLogRatio_def]
        exact (limsup_iInf_scaleLogRatio_smul (fun k ↦ euclideanDyadicCubes d (n k))
          (r := fun k ↦ (2 : ℝ)⁻¹ ^ (n k))
          (ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ))
          (ENNReal.inv_ne_top.mpr (measure_pos_of_support_eq_nonempty hF_ne hμ_supp).ne')
          (fun _ ↦ by positivity)
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            hn.tendsto_atTop)
          (fun _ C ↦ C)).symm.le

private lemma iSup_limsup_dyadicLogRatio_le_scaleLogRatio {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    (⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
      ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
        ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
          Filter.limsup
            (fun k : ℕ ↦ ⨅ C ∈ euclideanDyadicCubes d (n k), dyadicLogRatio (μ C) (n k)) atTop) ≤
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k)) atTop := by
  refine iSup_mono fun F ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    le_iInf₂ fun r ⟨_, hr_pos, hr_tend⟩ ↦ ?_
  let Pair :=
    {p : ℕ × ℕ // 1 ≤ p.2 ∧ (2 : ℝ)⁻¹ ^ (p.2 + 2) ≤ r p.1 ∧ r p.1 < (2 : ℝ)⁻¹ ^ (p.2 + 1)}
  let pstep : ℕ → Pair := Nat.rec
    (let h := (exists_dyadic_level_ge hr_pos hr_tend 1).choose_spec
     let hm := h.2.choose_spec
     ⟨⟨_, h.2.choose⟩, hm.1, hm.2.1, hm.2.2⟩)
    (fun _ cur ↦
     let N := max cur.1.1 cur.1.2 + 1
     let h := (exists_dyadic_level_ge hr_pos hr_tend N).choose_spec
     let hm := h.2.choose_spec
     ⟨⟨_, h.2.choose⟩, le_trans (by omega) hm.1, hm.2.1, hm.2.2⟩)
  let ψ : ℕ → ℕ := fun k ↦ (pstep k).1.1
  let n : ℕ → ℕ := fun k ↦ (pstep k).1.2
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _))
      (exists_dyadic_level_ge hr_pos hr_tend (max (pstep k).1.1 (pstep k).1.2 + 1)).choose_spec.1
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _))
      (exists_dyadic_level_ge hr_pos hr_tend
        (max (pstep k).1.1 (pstep k).1.2 + 1)).choose_spec.2.choose_spec.1
  refine iInf₂_le_of_le n hn_mono <| iSup_mono fun μ ↦ iSup_mono fun _ ↦
    le_of_forall_pos_ofReal_lt fun s hs0 hs_lt ↦ le_of_forall_pos_ofReal_lt fun t _ hts ↦ ?_
  have hts' : t < s := (ENNReal.ofReal_lt_ofReal_iff hs0).mp hts
  have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hs_lt
  have hconst_tend : Tendsto (fun k ↦ ((2 : ℝ) ^ d * (4 : ℝ) ^ s) * (r (ψ k)) ^ (s - t))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (s - t)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (s - t))) :=
      (Real.continuous_rpow_const (sub_pos.mpr hts').le).continuousAt
    rw [Real.zero_rpow (sub_pos.mpr hts').ne'] at h0
    simpa using (h0.comp (hr_tend.comp hψ_mono.tendsto_atTop)).const_mul ((2 : ℝ) ^ d * (4 : ℝ) ^ s)
  have hev_const : ∀ᶠ k in atTop, ((2 : ℝ) ^ d * (4 : ℝ) ^ s) * (r (ψ k)) ^ (s - t) ≤ 1 :=
    (hconst_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_lt1 : ∀ᶠ k in atTop, r (ψ k) < 1 :=
    (hr_tend.comp hψ_mono.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one)
  have hfreq_sub : ∃ᶠ k in atTop,
      ENNReal.ofReal t ≤ ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r (ψ k)))) (r (ψ k)) :=
    (hfreq.and_eventually (hev_const.and hev_lt1)).mono fun k ⟨hgt, hcm, hrk1⟩ ↦ by
      refine le_iInf₂ fun x _ ↦ ofReal_le_scaleLogRatio_of_le_rpow (hr_pos (ψ k)) hrk1 ?_
      have hsub : Metric.closedBall x (r (ψ k)) ⊆
          ⋃ j ∈ adjacentDyadicIndices (n k) x, euclideanDyadicCube (n k) j :=
        (closedBall_subset_interior_biUnion_adjacentDyadicIndices
          (pstep k).2.2.2).trans interior_subset
      have hcube_le : ∀ j : Fin d → ℤ,
          μ (euclideanDyadicCube (n k) j) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n k)) ^ s) := fun j ↦
        (lt_rpow_of_ofReal_lt_dyadicLogRatio (pstep k).2.1 (hgt.trans_le
          (iInf₂_le (euclideanDyadicCube (n k) j)
            (euclideanDyadicCube_mem_euclideanDyadicCubes (n k) j)))).le
      have hpow_le : (2 : ℝ)⁻¹ ^ (n k) ≤ 4 * r (ψ k) := by
        have hlo := (pstep k).2.2.1; rw [pow_add] at hlo
        linarith [show (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) by norm_num]
      calc μ (Metric.closedBall x (r (ψ k)))
          ≤ μ (⋃ j ∈ adjacentDyadicIndices (n k) x, euclideanDyadicCube (n k) j) :=
            measure_mono hsub
        _ ≤ ∑ j ∈ adjacentDyadicIndices (n k) x, μ (euclideanDyadicCube (n k) j) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ adjacentDyadicIndices (n k) x, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n k)) ^ s) :=
            Finset.sum_le_sum fun j _ ↦ hcube_le j
        _ = ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n k)) ^ s) := by
            rw [Finset.sum_const, card_adjacentDyadicIndices, nsmul_eq_mul]
        _ = ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ)⁻¹ ^ (n k)) ^ s) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            push_cast; rfl
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d * (4 * r (ψ k)) ^ s) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hpow_le hs0.le) (by positivity))
        _ = ENNReal.ofReal
              ((((2 : ℝ) ^ d * (4 : ℝ) ^ s) * (r (ψ k)) ^ (s - t)) * (r (ψ k)) ^ t) := by
            congr 1
            rw [Real.mul_rpow (by positivity) (hr_pos (ψ k)).le, mul_assoc, mul_assoc,
              ← Real.rpow_add (hr_pos (ψ k)), sub_add_cancel]
        _ ≤ ENNReal.ofReal (1 * (r (ψ k)) ^ t) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcm
              (Real.rpow_pos_of_pos (hr_pos (ψ k)) t).le)
        _ = ENNReal.ofReal ((r (ψ k)) ^ t) := by rw [one_mul]
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop] at hfreq_sub ⊢
  intro N
  obtain ⟨k, hk, hle⟩ := hfreq_sub N
  exact ⟨ψ k, hk.trans (hψ_mono.id_le k), hle⟩

/-- Subsequence dyadic-cube characterization (probability-measure form): for
compact $E \subseteq \mathbb{R}^d$, $\underline{\dim}_{\mathrm{MB}} E$ is the supremum of $s \ge 0$
admitting nonempty $F \subseteq E$ such that every strictly increasing sequence $n_k \uparrow
\infty$ has a subsequence $n_{k_i}$ and $\mu \in \mathcal{P}(E)$ with $\mathrm{spt}\,\mu = F$
satisfying $\mu(C) \le (2^{-n_{k_i}})^s$ for all $C \in \mathcal{D}_{n_{k_i}}$. -/
theorem modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_dyadicCube_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
        ∀ (n : ℕ → ℕ), StrictMono n →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧
            ∃ μ ∈ probMeasuresOn E, μ.support = F ∧
              ∀ (i : ℕ), ∀ C ∈ euclideanDyadicCubes d (n (φ i)),
                μ C ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n (φ i)) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_ofReal_lt fun t ht0 ht_lt ↦ ?_
    obtain ⟨r_mid, htr, hrm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht_lt
    let s : ℝ := (r_mid : ℝ)
    have hts : t < s := by
      have hs_pos' : 0 < s := by
        have : (0 : ℝ≥0∞) < r_mid := (ENNReal.ofReal_pos.mpr ht0).trans htr
        exact_mod_cast ENNReal.coe_pos.mp this
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos').mp (by simpa [s] using htr)
    obtain ⟨F, hFE, hF_ne, hF⟩ :=
      exists_subseq_probMeasure_closedBall_le_of_lt_modifiedLowerBoxDim hE (ht0.trans hts)
        (by simpa [s] using hrm)
    refine le_iSup_of_le t <| le_iSup_of_le ht0.le <| le_iSup_of_le ⟨F, hFE, hF_ne, ?_⟩ le_rfl
    intro n hn
    let A : ℝ := Real.sqrt d + 1
    have hA_pos : 0 < A := by positivity
    let r : ℕ → ℝ := fun k ↦ A * (2 : ℝ)⁻¹ ^ (n k)
    obtain ⟨φ, hφ_mono, μ, hμ_prob, hμ_supp, hμ_ball⟩ := hF r
      (fun _ _ hab ↦ mul_lt_mul_of_pos_left
        (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (hn hab)) hA_pos)
      (fun _ ↦ by positivity)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        hn.tendsto_atTop).const_mul A)
    have htend_c : Tendsto (fun i ↦ A ^ s * ((2 : ℝ)⁻¹ ^ n (φ i)) ^ (s - t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (s - t)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (s - t))) :=
        (Real.continuous_rpow_const (sub_pos.mpr hts).le).continuousAt
      rw [Real.zero_rpow (sub_pos.mpr hts).ne'] at h0
      have hp : Tendsto (fun i ↦ (2 : ℝ)⁻¹ ^ n (φ i)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (hn.comp hφ_mono).tendsto_atTop
      simpa using (h0.comp hp).const_mul (A ^ s)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_c.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨fun i ↦ φ (i + N), hφ_mono.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab N),
      μ, hμ_prob, hμ_supp, fun i C hC ↦ ?_⟩
    rw [euclideanDyadicCubes_def] at hC
    obtain ⟨j, rfl⟩ := hC
    obtain ⟨x, hx⟩ := nonempty_euclideanDyadicCube (n (φ (i + N))) j
    have hC_sub : euclideanDyadicCube (n (φ (i + N))) j ⊆
        Metric.closedBall x (r (φ (i + N))) := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      calc dist y x ≤ Metric.diam (euclideanDyadicCube (n (φ (i + N))) j) :=
            Metric.dist_le_diam_of_mem (isBounded_euclideanDyadicCube _ j) hy hx
        _ ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ n (φ (i + N)) := diam_euclideanDyadicCube_le _ j
        _ ≤ A * (2 : ℝ)⁻¹ ^ n (φ (i + N)) := by gcongr; linarith
    calc μ (euclideanDyadicCube (n (φ (i + N))) j)
        ≤ μ (Metric.closedBall x (r (φ (i + N)))) := measure_mono hC_sub
      _ ≤ ENNReal.ofReal ((r (φ (i + N))) ^ s) := hμ_ball x (i + N)
      _ = ENNReal.ofReal ((A ^ s * ((2 : ℝ)⁻¹ ^ n (φ (i + N))) ^ (s - t)) *
            ((2 : ℝ)⁻¹ ^ n (φ (i + N))) ^ t) := by
          congr 1
          rw [Real.mul_rpow hA_pos.le (by positivity), mul_assoc,
            ← Real.rpow_add (by positivity), sub_add_cancel]
      _ ≤ ENNReal.ofReal (1 * ((2 : ℝ)⁻¹ ^ n (φ (i + N))) ^ t) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (hN (i + N) (Nat.le_add_left N i)).le (by positivity))
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n (φ (i + N))) ^ t) := by rw [one_mul]
  · calc _ ≤ _ := iSup_exists_subseq_dyadic_le_limsup (fun μ ↦ μ ∈ probMeasuresOn E)
      _ ≤ _ := iSup_limsup_dyadicLogRatio_le_scaleLogRatio
      _ = modifiedLowerBoxDim E :=
          (modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio_prob hE).symm

/-- Subsequence dyadic-cube characterization (finite-measure form) of
$\underline{\dim}_{\mathrm{MB}} E$ for compact $E \subseteq \mathbb{R}^d$. -/
theorem modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_dyadicCube_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ∃ F ⊆ E, F.Nonempty ∧
        ∀ (n : ℕ → ℕ), StrictMono n →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧
            ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
              IsFiniteMeasure μ ∧ μ.support = F ∧
              ∀ (i : ℕ), ∀ C ∈ euclideanDyadicCubes d (n (φ i)),
                μ C ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n (φ i)) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · rw [modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_dyadicCube_le hE]
    exact iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun ⟨F, hFE, hF_ne, hF⟩ ↦
      le_iSup_of_le ⟨F, hFE, hF_ne, fun n hn ↦
        let ⟨φ, hφ, μ, hμ, hsupp, hcube⟩ := hF n hn
        ⟨φ, hφ, μ, have := hμ.1; inferInstance, hsupp, hcube⟩⟩ le_rfl
  · calc _ ≤ _ := iSup_exists_subseq_dyadic_le_limsup (fun μ ↦ IsFiniteMeasure μ)
      _ = _ := iSup_limsup_dyadicLogRatio_fin_eq_prob
      _ ≤ _ := iSup_limsup_dyadicLogRatio_le_scaleLogRatio
      _ = modifiedLowerBoxDim E :=
          (modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio_prob hE).symm

/-- Limsup dyadic-cube characterization (probability-measure form) of
$\underline{\dim}_{\mathrm{MB}} E$ for compact $E \subseteq \mathbb{R}^d$. -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_dyadicLogRatio_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ C ∈ euclideanDyadicCubes d (n k), dyadicLogRatio (μ C) (n k))
              atTop := by
  refine le_antisymm ?_
    (iSup_limsup_dyadicLogRatio_le_scaleLogRatio.trans_eq
      (modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio_prob hE).symm)
  rw [modifiedLowerBoxDim_eq_iSup_exists_subseq_probMeasure_dyadicCube_le hE]
  exact iSup_exists_subseq_dyadic_le_limsup (fun μ ↦ μ ∈ probMeasuresOn E)

/-- Limsup dyadic-cube characterization (finite-measure form) of
$\underline{\dim}_{\mathrm{MB}} E$ for compact $E \subseteq \mathbb{R}^d$. -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_dyadicLogRatio {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦ ⨅ C ∈ euclideanDyadicCubes d (n k), dyadicLogRatio (μ C) (n k))
              atTop := by
  rw [iSup_limsup_dyadicLogRatio_fin_eq_prob]
  exact modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_dyadicLogRatio_prob hE

end ModifiedLowerBoxCharacterizations

end Papers.arxiv_2505_21217
