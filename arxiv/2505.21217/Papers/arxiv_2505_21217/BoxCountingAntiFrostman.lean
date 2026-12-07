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

/-!
# Anti-Frostman Minimum Attainment for Box-Counting Dimensions

Establishes Proposition 2.4 of Falconer and Zhang: anti-Frostman upper bounds and minimum
attainment for lower and upper box-counting dimensions over probability measures supported on any
nonempty metric subset $E$, together with concrete non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- **Anti-Frostman bounds & minimum attainment (Proposition 2.4)**:
  `lowerBoxDim_le_antiFrostman`, `upperBoxDim_le_antiFrostman`,
  `exists_probMeasuresOn_attaining_upperBoxDim`, `exists_probMeasuresOn_attaining_lowerBoxDim`,
  `lowerBoxDim_eq_iInf_antiFrostman`, `upperBoxDim_eq_iInf_antiFrostman`.
- **Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 1)`**:
  `lowerBoxDim_closure_unitCube_euclideanOne`, `upperBoxDim_closure_unitCube_euclideanOne`,
  `exists_probMeasuresOn_attaining_unitCube_euclideanOne`,
  `latticeCubeCount_closure_unitCube_euclideanOne_bounds`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, Section 2.2:
- Proposition `\label{boxprop2}`, Eqs. `\label{lboxaf}`, `\label{uboxaf}` (lines 373–396).

## Formalization notes

The tacit non-emptiness hypothesis `E.Nonempty` is stated explicitly because
$\mathcal{P}(\emptyset) = \emptyset$; see `empty_borel_counterexample_prop_boxprop2` in
`ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21217

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

section PrivateHelpers

private lemma scaleLogRatio_inv_natCast {N : ℕ} (hN : 0 < N) (r : ℝ) :
    scaleLogRatio ((N : ℝ≥0∞)⁻¹) r = ENNReal.ofReal (Real.log (N : ℝ) / (-Real.log r)) := by
  rw [scaleLogRatio_of_ne (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv, neg_div, div_neg]

private lemma eq_zero_of_forall_pos_le_inv_nat {a : ℝ≥0∞}
    (h : ∀ n : ℕ, 0 < n → a ≤ (n : ℝ≥0∞)⁻¹) : a = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  obtain ⟨n, hn⟩ := exists_nat_gt (δ : ℝ)⁻¹
  have hn_pos : 0 < n := by exact_mod_cast (inv_pos.mpr (NNReal.coe_pos.mpr hδ)).trans hn
  refine (h n hn_pos).trans ?_
  rw [zero_add]
  have hinv_le : (n : ℝ≥0)⁻¹ ≤ δ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast]
    exact (inv_le_comm₀ (Nat.cast_pos.mpr hn_pos) (NNReal.coe_pos.mpr hδ)).mpr hn.le
  simpa only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hn_pos.ne'), ENNReal.coe_natCast] using
    ENNReal.coe_le_coe.mpr hinv_le


section UniformDiscreteMeasure

variable {X : Type*} [MeasurableSpace X]

private noncomputable def uniformFinsetMeasure (F : Finset X) : Measure X :=
  (F.card : ℝ≥0∞)⁻¹ • ∑ y ∈ F, Measure.dirac y

private lemma uniformFinsetMeasure_apply (F : Finset X) (s : Set X) :
    uniformFinsetMeasure F s = (F.card : ℝ≥0∞)⁻¹ * ∑ y ∈ F, Measure.dirac y s := by
  simp [uniformFinsetMeasure]

private lemma uniformFinsetMeasure_mem_probMeasuresOn [MeasurableSingletonClass X]
    {E : Set X} {F : Finset X} (hFne : F.Nonempty) (hFE : (F : Set X) ⊆ E) :
    uniformFinsetMeasure F ∈ probMeasuresOn E := by
  rw [mem_probMeasuresOn_iff]
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hFne.card_pos.ne'
  refine ⟨⟨?_⟩, ?_⟩
  · rw [uniformFinsetMeasure_apply]
    simp [ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top F.card)]
  · rw [uniformFinsetMeasure_apply, Finset.sum_eq_zero fun y hy ↦ by
      rw [Measure.dirac_apply]; simp [hFE hy], mul_zero]

private lemma inv_card_le_uniformFinsetMeasure_apply [MeasurableSingletonClass X]
    {F : Finset X} {s : Set X} {y : X} (hyF : y ∈ F) (hys : y ∈ s) :
    (F.card : ℝ≥0∞)⁻¹ ≤ uniformFinsetMeasure F s := by
  rw [uniformFinsetMeasure_apply]
  have hle : (1 : ℝ≥0∞) ≤ ∑ z ∈ F, Measure.dirac z s :=
    (by rw [Measure.dirac_apply]; simp [hys] : (1 : ℝ≥0∞) = Measure.dirac y s).trans_le
      (Finset.single_le_sum (f := fun z ↦ Measure.dirac z s) (fun _ _ ↦ zero_le) hyF)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle zero_le

end UniformDiscreteMeasure

private lemma exists_finset_isSeparated_of_packingNumber_eq_top {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {ε : ℝ≥0} (htop : Metric.packingNumber ε E = ⊤) (n : ℕ) :
    ∃ F : Finset X, (F : Set X) ⊆ E ∧ Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) ∧ F.card = n := by
  have hlt : (n : ℕ∞) < Metric.packingNumber ε E := htop ▸ ENat.natCast_lt_top n
  simp only [Metric.packingNumber, lt_iSup_iff] at hlt
  rcases hlt with ⟨C, hCE, hCsep, hCcard⟩
  obtain ⟨t, htC, hcard⟩ := Set.exists_subset_encard_eq hCcard.le
  have htfin : t.Finite := Set.finite_of_encard_eq_coe hcard
  exact ⟨htfin.toFinset, (Set.Finite.coe_toFinset htfin).symm ▸ htC.trans hCE,
    (Set.Finite.coe_toFinset htfin).symm ▸ hCsep.mono htC, Nat.cast_injective (R := ℕ∞) <| by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hcard]⟩

private lemma exists_finset_maximalSeparated {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (hEne : E.Nonempty) {ε : ℝ≥0} (hne : Metric.packingNumber ε E ≠ ⊤) :
    ∃ F : Finset X, F.Nonempty ∧ (F : Set X) ⊆ E ∧ Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) ∧
      (F.card : ℝ≥0∞) = (Metric.packingNumber ε E : ℝ≥0∞) := by
  have hfin : (Metric.maximalSeparatedSet ε E).Finite :=
    Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hne).trans_ne hne)
  refine ⟨hfin.toFinset, ?_,
    (Set.Finite.coe_toFinset hfin).symm ▸ Metric.maximalSeparatedSet_subset,
    (Set.Finite.coe_toFinset hfin).symm ▸ Metric.isSeparated_maximalSeparatedSet, ?_⟩
  · rw [← Finset.coe_nonempty, Set.Finite.coe_toFinset, ← Set.encard_pos,
      Metric.encard_maximalSeparatedSet hne, Metric.packingNumber_pos_iff]; exact hEne
  · have henc : (hfin.toFinset.card : ℕ∞) = (Metric.maximalSeparatedSet ε E).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← Metric.encard_maximalSeparatedSet hne, ← henc]; simp


/-- Shared packing-number upper bound dispatcher from finite `ε`-separated subsets. -/
private lemma le_inv_packingNumber_of_finset_bound {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {ε : ℝ≥0} {a : ℝ≥0∞}
    (hfin : ∀ F : Finset X, F.Nonempty → (F : Set X) ⊆ E →
      Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) → a ≤ (F.card : ℝ≥0∞)⁻¹) :
    a ≤ (Metric.packingNumber ε E : ℝ≥0∞)⁻¹ := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp [Metric.packingNumber_empty]
  by_cases htop : Metric.packingNumber ε E = ⊤
  · rw [htop, ENat.toENNReal_top, ENNReal.inv_top]
    refine (eq_zero_of_forall_pos_le_inv_nat fun n hn ↦ ?_).le
    obtain ⟨F, hFE, hFsep, hFcard⟩ := exists_finset_isSeparated_of_packingNumber_eq_top htop n
    exact hFcard ▸ hfin F (Finset.card_pos.mp (hFcard.symm ▸ hn)) hFE hFsep
  · obtain ⟨F, hFne, hFE, hFsep, hcard⟩ := exists_finset_maximalSeparated hEne htop
    exact hcard ▸ hfin F hFne hFE hFsep


private lemma coveringNumber_ne_top_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : TotallyBounded E) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε E ≠ ⊤ := by
  obtain ⟨t, htE, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded hE (ε : ℝ) hε
  have hcov : Metric.IsCover ε E t := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    exact htcov.trans (Set.iUnion₂_mono fun y _ ↦ Metric.ball_subset_closedBall)
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr htfin) (hcov.coveringNumber_le_encard htE)

private lemma packingNumber_ne_top_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : TotallyBounded E) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε E ≠ ⊤ := by
  have hle : Metric.packingNumber ε E ≤ Metric.coveringNumber (ε / 2) E := calc
    Metric.packingNumber ε E = Metric.packingNumber (2 * (ε / 2)) E := by ring_nf
    _ ≤ Metric.externalCoveringNumber (ε / 2) E :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) E
    _ ≤ Metric.coveringNumber (ε / 2) E := Metric.externalCoveringNumber_le_coveringNumber _ E
  exact ne_top_of_le_ne_top (coveringNumber_ne_top_of_totallyBounded hE (half_pos hε)) hle

private lemma packingNumber_eq_top_of_not_isBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : ¬ Bornology.IsBounded E) {ε : ℝ≥0} :
    Metric.packingNumber ε E = ⊤ := by
  by_contra hne
  have hfin : (Metric.maximalSeparatedSet ε E).Finite :=
    Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hne).trans_ne hne)
  have hbdd : Bornology.IsBounded (⋃ x ∈ Metric.maximalSeparatedSet ε E,
      Metric.closedBall x (ε : ℝ)) :=
    (Bornology.isBounded_biUnion hfin).mpr fun _ _ ↦ Metric.isBounded_closedBall
  exact hE (hbdd.subset (Metric.isCover_iff_subset_iUnion_closedBall.mp
    (Metric.isCover_maximalSeparatedSet hne)))


end PrivateHelpers

/-! ### 5. Anti-Frostman Bounds and Minimum Attainment -/

section AntiFrostman

private lemma iInf_measure_closedBall_le_inv_packingNumber {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) {r : ℝ} (hr : 0 ≤ r) :
    (⨅ x ∈ E, μ (Metric.closedBall x r)) ≤
      (Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞)⁻¹ := by
  rcases mem_probMeasuresOn_iff.mp hμ with ⟨hprob, _⟩
  refine le_inv_packingNumber_of_finset_bound fun F hFne hFE hFsep ↦ ?_
  have hdisj : (F : Set X).PairwiseDisjoint (fun x ↦ Metric.closedBall x r) := by
    intro x hxF y hyF hxy
    refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
    have hgt : (Real.toNNReal (2 * r) : ℝ≥0∞) < edist x y := hFsep hxF hyF hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (2 * r) (by linarith),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)] at hgt
    rw [Metric.mem_closedBall] at hzx hzy; linarith [dist_triangle_left x y z]
  have hmul : (F.card : ℝ≥0∞) * (⨅ x ∈ E, μ (Metric.closedBall x r)) ≤ 1 := calc
    (F.card : ℝ≥0∞) * (⨅ x ∈ E, μ (Metric.closedBall x r))
        = ∑ _x ∈ F, (⨅ y ∈ E, μ (Metric.closedBall y r)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, μ (Metric.closedBall x r) := Finset.sum_le_sum fun x hx ↦
          iInf₂_le (f := fun y (_ : y ∈ E) ↦ μ (Metric.closedBall y r)) x (hFE hx)
      _ = μ (⋃ x ∈ F, Metric.closedBall x r) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isClosed_closedBall.measurableSet).symm
      _ ≤ 1 := prob_le_one
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hFne.card_pos.ne'
  calc (⨅ x ∈ E, μ (Metric.closedBall x r))
      = (F.card : ℝ≥0∞)⁻¹ * ((F.card : ℝ≥0∞) * (⨅ x ∈ E, μ (Metric.closedBall x r))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top F.card), one_mul]
    _ ≤ (F.card : ℝ≥0∞)⁻¹ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul zero_le

private lemma boxDim_le_antiFrostman {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) :
    lowerBoxDim E ≤ Filter.liminf
        (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) ∧
    upperBoxDim E ≤ Filter.limsup
        (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) := by
  have hEne : E.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty.mp hE, probMeasuresOn_empty] at hμ; exact hμ
  have hpoint : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      scaleLogRatio ((Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞)⁻¹) r ≤
        ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r := fun r hr ↦ by
    have hinf_eq :
        scaleLogRatio (⨅ x ∈ E, μ (Metric.closedBall x r)) r =
          ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r := by
      rw [scaleLogRatio_iInf _ hr.1 hr.2]
      exact iSup_congr fun x ↦ scaleLogRatio_iInf _ hr.1 hr.2
    rw [← hinf_eq]
    exact scaleLogRatio_anti_left
      (iInf_measure_closedBall_le_inv_packingNumber hμ hr.1.le) hr.1 hr.2
  by_cases hfin_all : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Metric.packingNumber (Real.toNNReal (2 * r)) E ≠ ⊤
  · have hbdd : Bornology.IsBounded E := by
      by_contra hunbdd
      exact hfin_all (1 / 2) ⟨by norm_num, by norm_num⟩
        (packingNumber_eq_top_of_not_isBounded hunbdd)
    let N : ℝ → ℕ := fun r ↦ (Metric.packingNumber (Real.toNNReal (2 * r)) E).toNat
    have hN_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (N r : ℕ∞) = Metric.packingNumber (Real.toNNReal (2 * r)) E := fun r hr ↦
      ENat.natCast_toNat (hfin_all r hr)
    have hle_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (Real.log (N r : ℝ) / (-Real.log r)) ≤
          ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hpos : 0 < N r := by
        exact_mod_cast (show (0 : ℕ∞) < (N r : ℕ∞) by
          rw [hN_eq r hr, Metric.packingNumber_pos_iff]; exact hEne)
      rw [← scaleLogRatio_inv_natCast hpos r]
      have hcast : ((N r : ℝ≥0∞)⁻¹) =
          (Metric.packingNumber (Real.toNNReal (2 * r)) E : ℝ≥0∞)⁻¹ := by
        rw [← hN_eq r hr, ENat.toENNReal_coe]
      exact hcast ▸ hpoint r hr
    exact ⟨(lowerBoxDim_le_liminf_log_div_neg_log hbdd two_pos zero_lt_one fun r hr ↦
        (hN_eq r hr).symm ▸ Metric.coveringNumber_le_packingNumber _ E).trans
        (Filter.liminf_le_liminf hle_ev),
      (upperBoxDim_le_limsup_log_div_neg_log hbdd two_pos zero_lt_one fun r hr ↦
        (hN_eq r hr).symm ▸ Metric.coveringNumber_le_packingNumber _ E).trans
        (Filter.limsup_le_limsup hle_ev)⟩
  · push Not at hfin_all; rcases hfin_all with ⟨r₀, hr₀, htop₀⟩
    have hev_top : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r = ⊤ := by
      filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
      have htop_r : Metric.packingNumber (Real.toNNReal (2 * r)) E = ⊤ := by
        refine top_unique (htop₀ ▸ ?_)
        have hmono : (Real.toNNReal (2 * r) : ℝ≥0∞) ≤ (Real.toNNReal (2 * r₀) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (by linarith [hr.2]))
        simp only [Metric.packingNumber, iSup_le_iff]
        intro C hCE hCsep
        exact le_iSup₂_of_le C hCE (le_iSup_of_le
          (fun x hx y hy hxy ↦ lt_of_le_of_lt hmono (hCsep hx hy hxy)) le_rfl)
      have h1 := hpoint r ⟨hr.1, hr.2.trans hr₀.2⟩
      rw [htop_r, ENat.toENNReal_top, ENNReal.inv_top, scaleLogRatio_zero] at h1
      exact top_unique h1
    rw [Filter.liminf_congr hev_top, Filter.limsup_congr hev_top, Filter.liminf_const,
      Filter.limsup_const]; exact ⟨le_top, le_top⟩

/-- Anti-Frostman lower bound on lower box-counting dimension for every $\mu \in \mathcal{P}(E)$. -/
theorem lowerBoxDim_le_antiFrostman {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) :
    lowerBoxDim E ≤ Filter.liminf
      (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) :=
  (boxDim_le_antiFrostman hμ).1

/-- Anti-Frostman lower bound on upper box-counting dimension for every $\mu \in \mathcal{P}(E)$. -/
theorem upperBoxDim_le_antiFrostman {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) :
    upperBoxDim E ≤ Filter.limsup
      (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) :=
  (boxDim_le_antiFrostman hμ).2

private noncomputable def telescopingWeight (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))

private lemma tsum_telescopingWeight : ∑' k : ℕ, telescopingWeight k = 1 := by
  have htend_real : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) atTop (𝓝 1) := by
    have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hterm : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      simp_rw [hterm]
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_enn : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, telescopingWeight k) atTop (𝓝 1) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp htend_real
    rw [ENNReal.ofReal_one] at h1
    exact h1.congr fun n ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity
  exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum telescopingWeight) htend_enn

private noncomputable def weightedUniformMixture {X : Type*} [MeasurableSpace X]
    (F : ℕ → Finset X) : Measure X :=
  Measure.sum fun k : ℕ ↦ telescopingWeight k • uniformFinsetMeasure (F k)

private lemma exists_mixture_of_minimalCovers {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {E : Set X} (hE : E.Nonempty) (ε : ℕ → ℝ≥0)
    (hcov_ne : ∀ k, Metric.coveringNumber (ε k) E ≠ ⊤) :
    ∃ μ ∈ probMeasuresOn E, ∀ k : ℕ, ∀ x ∈ E, ∀ {r : ℝ}, (ε k : ℝ) ≤ r →
      telescopingWeight k * (Metric.coveringNumber (ε k) E : ℝ≥0∞)⁻¹ ≤
        μ (Metric.closedBall x r) := by
  let F : ℕ → Finset X := fun k ↦ (Metric.finite_minimalCover (ε := ε k) (A := E)).toFinset
  have hFE : ∀ k, (F k : Set X) ⊆ E := fun k ↦ by
    rw [Set.Finite.coe_toFinset]; exact Metric.minimalCover_subset
  have hFcov : ∀ k, Metric.IsCover (ε k) E (F k : Set X) := fun k ↦ by
    rw [Set.Finite.coe_toFinset]; exact Metric.isCover_minimalCover (hcov_ne k)
  have hFcard : ∀ k, ((F k).card : ℝ≥0∞) = (Metric.coveringNumber (ε k) E : ℝ≥0∞) := fun k ↦ by
    have henc : ((F k).card : ℕ∞) = (Metric.minimalCover (ε k) E).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← Metric.encard_minimalCover (hcov_ne k), ← henc]; simp
  have hFne : ∀ k, (F k).Nonempty := fun k ↦ by
    rcases hE with ⟨x₀, hx₀⟩
    rcases Set.mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp (hFcov k) hx₀)
      with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  have hmem : ∀ k, uniformFinsetMeasure (F k) ∈ probMeasuresOn E :=
    fun k ↦ uniformFinsetMeasure_mem_probMeasuresOn (hFne k) (hFE k)
  refine ⟨weightedUniformMixture F, mem_probMeasuresOn_iff.mpr ⟨⟨?_⟩, ?_⟩,
    fun k x hxE r hεr ↦ ?_⟩
  · rw [weightedUniformMixture, Measure.sum_apply _ MeasurableSet.univ]
    have huniv : ∀ k, (telescopingWeight k • uniformFinsetMeasure (F k)) Set.univ =
        telescopingWeight k := fun k ↦ by
      have hprob := (mem_probMeasuresOn_iff.mp (hmem k)).1; simp
    simp_rw [huniv, tsum_telescopingWeight]
  · rw [weightedUniformMixture, Measure.sum_apply_eq_zero]
    intro k; simp [(mem_probMeasuresOn_iff.mp (hmem k)).2]
  · rcases Set.mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp (hFcov k) hxE)
      with ⟨y, hyF, hxy⟩
    have hy_ball : y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall] at hxy ⊢; rw [dist_comm]; exact hxy.trans hεr
    rw [← hFcard k]
    calc telescopingWeight k * ((F k).card : ℝ≥0∞)⁻¹
        ≤ telescopingWeight k * uniformFinsetMeasure (F k) (Metric.closedBall x r) :=
          mul_le_mul_of_nonneg_left
            (inv_card_le_uniformFinsetMeasure_apply hyF hy_ball) zero_le
      _ ≤ weightedUniformMixture F (Metric.closedBall x r) :=
          Measure.le_sum (fun j ↦ telescopingWeight j • uniformFinsetMeasure (F j))
            k (Metric.closedBall x r)

/-- Anti-Frostman minimum attainment for upper box-counting dimension on any nonempty subset of a
Borel metric space (bounded or unbounded, without requiring measurability of $E$). -/
theorem exists_probMeasuresOn_attaining_upperBoxDim {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X} (hE : E.Nonempty) :
    ∃ μ ∈ probMeasuresOn E,
      Filter.limsup (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) = upperBoxDim E := by
  by_cases htop : upperBoxDim E = ⊤
  · rcases hE with ⟨x₀, hx₀⟩
    refine ⟨Measure.dirac x₀, dirac_mem_probMeasuresOn hx₀, le_antisymm ?_
      (upperBoxDim_le_antiFrostman (dirac_mem_probMeasuresOn hx₀))⟩
    rw [htop]; exact le_top
  · obtain ⟨s₀, _, C₀, hC₀⟩ := exists_hasBoxScaling_of_upperBoxDim_lt (lt_top_iff_ne_top.mpr htop)
    let ε : ℕ → ℝ≥0 := fun k ↦ (2 : ℝ≥0)⁻¹ ^ (k + 1)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
    have hε_le : ∀ k, ε k ≤ 1 := fun k ↦ pow_le_one₀ zero_le (by norm_num)
    have hcov_ne : ∀ k, Metric.coveringNumber (ε k) E ≠ ⊤ := fun k h ↦
      (lt_of_le_of_lt (h ▸ hC₀.2 (hε_pos k) (hε_le k)) ENNReal.coe_lt_top).false
    obtain ⟨μ, hμ, hμ_ge⟩ := exists_mixture_of_minimalCovers hE ε hcov_ne
    refine ⟨μ, hμ, le_antisymm ?_ (upperBoxDim_le_antiFrostman hμ)⟩
    refine le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨s, hsb, C, hCs⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hb
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hsb with ⟨t, hst, htb⟩
    let a : ℝ := (2 : ℝ) ^ ((t : ℝ) - (s : ℝ))
    have ha_gt : 1 < a := Real.one_lt_rpow (by norm_num) (sub_pos.mpr (by exact_mod_cast hst))
    let K : ℝ := max (C : ℝ) 1 * (2 : ℝ) ^ (s : ℝ)
    have hK_pos : 0 < K := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by positivity)
    have htend_comb : Tendsto (fun k : ℕ ↦ (6 * K) * (((k : ℝ) ^ 2) / a ^ k + 1 / a ^ k))
        atTop (𝓝 0) := by
      have h0 := tendsto_pow_const_div_const_pow_of_one_lt 2 ha_gt
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / a ^ k) atTop (𝓝 0) := by
        simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 ha_gt
      simpa only [add_zero, mul_zero] using (h0.add h1).const_mul (6 * K)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend_comb.eventually (gt_mem_nhds zero_lt_one))
    have hpoly_le : ∀ k : ℕ, K₀ ≤ k → (((k : ℝ) + 1) * ((k : ℝ) + 2)) * K ≤ a ^ k := fun k hk ↦ by
      have ha_pos : 0 < a ^ k := pow_pos (zero_lt_one.trans ha_gt) k
      have hquad : (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 6 * ((k : ℝ) ^ 2 + 1) := by
        nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have h2 := mul_lt_mul_of_pos_right (hK₀ k hk) ha_pos
      rw [one_mul, mul_assoc, add_mul, div_mul_cancel₀ _ ha_pos.ne',
        div_mul_cancel₀ _ ha_pos.ne'] at h2
      nlinarith
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) ≤ (t : ℝ≥0∞) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (max K₀ 1))] with r hr
      have hr1 : r < 1 := hr.2.trans_le (pow_le_one₀ (by positivity) (by norm_num))
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_ge : ((max K₀ 1 : ℕ) : ℝ) < -Real.log r / Real.log 2 := by
        rw [lt_div_iff₀ hlog2]
        have hlt := Real.log_lt_log hr.1 hr.2; rw [Real.log_pow, Real.log_inv] at hlt; linarith
      let k : ℕ := ⌊-Real.log r / Real.log 2⌋₊
      have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ 1).trans (Nat.le_floor hlog_ge.le)
      have hεk_lt_r : (ε k : ℝ) < r := by
        have hlog : Real.log ((2 : ℝ)⁻¹ ^ (k + 1)) < Real.log r := by
          rw [Real.log_pow, Real.log_inv]; push_cast
          linarith [(div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one (-Real.log r / Real.log 2))]
        rw [show (ε k : ℝ) = (2 : ℝ)⁻¹ ^ (k + 1) by simp [ε],
          ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)), ← Real.exp_log hr.1]
        exact Real.exp_lt_exp.mpr hlog
      have hr_le_pow : r ≤ (2 : ℝ)⁻¹ ^ k := by
        have hlog : Real.log r ≤ Real.log ((2 : ℝ)⁻¹ ^ k) := by
          rw [Real.log_pow, Real.log_inv]
          linarith [(le_div_iff₀ hlog2).mp (Nat.floor_le (le_trans (Nat.cast_nonneg _) hlog_ge.le))]
        rw [← Real.exp_log hr.1, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]
        exact Real.exp_le_exp.mpr hlog
      refine iSup₂_le fun x hxE ↦ ?_
      have hcard_le : (Metric.coveringNumber (ε k) E : ℝ≥0∞) ≤
          ENNReal.ofReal (K * ((2 : ℝ) ^ k) ^ (s : ℝ)) := by
        refine (hCs.2 (hε_pos k) (hε_le k)).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
        have hinv : ((ε k)⁻¹ : ℝ≥0) = (2 : ℝ≥0) ^ (k + 1) := by simp [ε, inv_pow, inv_inv]
        rw [hinv, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_pow, NNReal.coe_ofNat, pow_succ,
          Real.mul_rpow (by positivity) zero_le_two]
        calc (C : ℝ) * (((2 : ℝ) ^ k) ^ (s : ℝ) * (2 : ℝ) ^ (s : ℝ))
            = (C : ℝ) * ((2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ k) ^ (s : ℝ)) := by ring
          _ ≤ max (C : ℝ) 1 * ((2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ k) ^ (s : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = K * ((2 : ℝ) ^ k) ^ (s : ℝ) := by dsimp [K]; ring
      have hmass_ge : ENNReal.ofReal (r ^ (t : ℝ)) ≤ μ (Metric.closedBall x r) := by
        refine le_trans ?_ (hμ_ge k x hxE hεk_lt_r.le)
        have hK2s_pos : 0 < K * ((2 : ℝ) ^ k) ^ (s : ℝ) := mul_pos hK_pos (by positivity)
        have hcard_inv : ENNReal.ofReal ((K * ((2 : ℝ) ^ k) ^ (s : ℝ))⁻¹) ≤
            (Metric.coveringNumber (ε k) E : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hK2s_pos]; exact ENNReal.inv_le_inv.mpr hcard_le
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hcard_inv zero_le)
        rw [telescopingWeight, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal <|
          (Real.rpow_le_rpow hr.1.le hr_le_pow t.coe_nonneg).trans ?_
        have hpow_a : a ^ k = ((2 : ℝ) ^ k) ^ (t : ℝ) / ((2 : ℝ) ^ k) ^ (s : ℝ) := by
          dsimp [a]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_sub two_pos]
          congr 1; ring
        have h2ks_pos : 0 < ((2 : ℝ) ^ k) ^ (s : ℝ) := by positivity
        rw [inv_pow, Real.inv_rpow (by positivity), one_div, ← mul_inv,
          inv_le_inv₀ (by positivity) (mul_pos (by positivity) hK2s_pos)]
        have hpoly := hpoly_le k hk_ge_K₀; rw [hpow_a, le_div_iff₀ h2ks_pos] at hpoly; linarith
      exact (scaleLogRatio_le_ofReal_of_rpow_le hr.1 hr1 hmass_ge).trans_eq
        ENNReal.ofReal_coe_nnreal
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt htb

/-- Anti-Frostman minimum attainment for lower box-counting dimension on any nonempty subset of a
Borel metric space (bounded or unbounded, without requiring measurability of $E$). -/
theorem exists_probMeasuresOn_attaining_lowerBoxDim {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X} (hE : E.Nonempty) :
    ∃ μ ∈ probMeasuresOn E,
      Filter.liminf (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) = lowerBoxDim E := by
  by_cases htop : lowerBoxDim E = ⊤
  · rcases hE with ⟨x₀, hx₀⟩
    refine ⟨Measure.dirac x₀, dirac_mem_probMeasuresOn hx₀, le_antisymm ?_
      (lowerBoxDim_le_antiFrostman (dirac_mem_probMeasuresOn hx₀))⟩
    rw [htop]; exact le_top
  · have hstep_ex : ∀ k : ℕ, ∃ (s C ε : ℝ≥0),
        (s : ℝ≥0∞) < lowerBoxDim E + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
        0 < ε ∧ (ε : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) ∧
        (ε : ℝ) ≤ Real.exp (-(((k : ℝ) + 1) *
          Real.log ((((k : ℝ) + 1) * ((k : ℝ) + 2)) * max (C : ℝ) 1))) ∧
        (Metric.coveringNumber ε E : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := fun k ↦ by
      have hlt : lowerBoxDim E < lowerBoxDim E + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨s, hs, C, hCs⟩ := exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt
      let A : ℝ := (((k : ℝ) + 1) * ((k : ℝ) + 2)) * max (C : ℝ) 1
      let δ : ℝ≥0 := Real.toNNReal (min ((2 : ℝ)⁻¹ ^ (k + 1))
        (Real.exp (-(((k : ℝ) + 1) * Real.log A))))
      obtain ⟨ε, hε0, hεδ, hcov⟩ := hCs.2
        (Real.toNNReal_pos.mpr (lt_min (by positivity) (Real.exp_pos _)) : 0 < δ)
      have hε_coe : (ε : ℝ) ≤ min ((2 : ℝ)⁻¹ ^ (k + 1))
          (Real.exp (-(((k : ℝ) + 1) * Real.log A))) := by
        have h := NNReal.coe_le_coe.mpr hεδ
        rwa [Real.coe_toNNReal _ (le_min (by positivity) (Real.exp_pos _).le)] at h
      exact ⟨s, C, ε, hs, hε0, hε_coe.trans (min_le_left _ _),
        hε_coe.trans (min_le_right _ _), hcov⟩
    choose s C ε hs hε0 hε_pow hε_exp hcov using hstep_ex
    have hcov_ne : ∀ k, Metric.coveringNumber (ε k) E ≠ ⊤ := fun k h ↦
      (lt_of_le_of_lt (h ▸ hcov k) ENNReal.coe_lt_top).false
    obtain ⟨μ, hμ, hμ_ge⟩ := exists_mixture_of_minimalCovers hE ε hcov_ne
    refine ⟨μ, hμ, le_antisymm ?_ (lowerBoxDim_le_antiFrostman hμ)⟩
    have htend_ε : Tendsto (fun k : ℕ ↦ (ε k : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (squeeze_zero (fun k ↦ (ε k).coe_nonneg) hε_pow
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)))
        (Eventually.of_forall fun k ↦ NNReal.coe_pos.mpr (hε0 k))
    have hpoint : ∀ k : ℕ,
        (⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (ε k : ℝ))) (ε k : ℝ)) ≤
          lowerBoxDim E + ENNReal.ofReal (2 / ((k : ℝ) + 1)) := fun k ↦ by
      have hε_pos_r : (0 : ℝ) < (ε k : ℝ) := hε0 k
      have hε_lt_one : (ε k : ℝ) < 1 :=
        (hε_pow k).trans_lt (pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero k))
      have hmax : (0 : ℝ) < max (C k : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let A : ℝ := (((k : ℝ) + 1) * ((k : ℝ) + 2)) * max (C k : ℝ) 1
      have hA_pos : 0 < A := by positivity
      have hε_rpow_le : (ε k : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ A⁻¹ := by
        have hlog_ε : Real.log (ε k : ℝ) ≤ -(((k : ℝ) + 1) * Real.log A) :=
          (Real.log_le_log hε_pos_r (hε_exp k)).trans_eq (Real.log_exp _)
        have hlog_rpow : Real.log ((ε k : ℝ) ^ (1 / ((k : ℝ) + 1))) ≤ Real.log A⁻¹ := by
          rw [Real.log_rpow hε_pos_r, Real.log_inv]
          have h1 := mul_le_mul_of_nonneg_left hlog_ε (by positivity : 0 ≤ 1 / ((k : ℝ) + 1))
          have hcancel : (1 / ((k : ℝ) + 1)) * (-(((k : ℝ) + 1) * Real.log A)) = -Real.log A := by
            have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hkpos]
          linarith
        rw [← Real.exp_log (Real.rpow_pos_of_pos hε_pos_r _), ← Real.exp_log (inv_pos.mpr hA_pos)]
        exact Real.exp_le_exp.mpr hlog_rpow
      refine iSup₂_le fun x hxE ↦ ?_
      have hcard_le : (Metric.coveringNumber (ε k) E : ℝ≥0∞) ≤
          ENNReal.ofReal (max (C k : ℝ) 1 * (ε k : ℝ)⁻¹ ^ (s k : ℝ)) := by
        refine (hcov k).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
        push_cast; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hmass_ge :
          ENNReal.ofReal ((ε k : ℝ) ^ ((s k : ℝ) + 1 / ((k : ℝ) + 1))) ≤
            μ (Metric.closedBall x (ε k : ℝ)) := by
        refine le_trans ?_ (hμ_ge k x hxE le_rfl)
        have hM_pos : 0 < max (C k : ℝ) 1 * (ε k : ℝ)⁻¹ ^ (s k : ℝ) := mul_pos hmax (by positivity)
        have hcard_inv : ENNReal.ofReal ((max (C k : ℝ) 1 * (ε k : ℝ)⁻¹ ^ (s k : ℝ))⁻¹) ≤
            (Metric.coveringNumber (ε k) E : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hM_pos]; exact ENNReal.inv_le_inv.mpr hcard_le
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hcard_inv zero_le)
        rw [telescopingWeight, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_add hε_pos_r, mul_comm ((ε k : ℝ) ^ (s k : ℝ))]
        have hrhs : (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
            (max (C k : ℝ) 1 * (ε k : ℝ)⁻¹ ^ (s k : ℝ))⁻¹ = A⁻¹ * (ε k : ℝ) ^ (s k : ℝ) := by
          dsimp only [A]
          rw [one_div, mul_inv (max (C k : ℝ) 1), Real.inv_rpow hε_pos_r.le, inv_inv,
            ← mul_assoc, ← mul_inv]
        rw [hrhs]; exact mul_le_mul_of_nonneg_right hε_rpow_le (by positivity)
      calc scaleLogRatio (μ (Metric.closedBall x (ε k : ℝ))) (ε k : ℝ)
          ≤ ENNReal.ofReal ((s k : ℝ) + 1 / ((k : ℝ) + 1)) :=
            scaleLogRatio_le_ofReal_of_rpow_le hε_pos_r hε_lt_one hmass_ge
        _ = (s k : ℝ≥0∞) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
            rw [ENNReal.ofReal_add (s k).coe_nonneg (by positivity), ENNReal.ofReal_coe_nnreal]
        _ ≤ (lowerBoxDim E + ENNReal.ofReal (1 / ((k : ℝ) + 1))) +
              ENNReal.ofReal (1 / ((k : ℝ) + 1)) := add_le_add_left (hs k).le _
        _ = lowerBoxDim E + ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
    have htend_rhs : Tendsto (fun k : ℕ ↦ lowerBoxDim E + ENNReal.ofReal (2 / ((k : ℝ) + 1)))
        atTop (𝓝 (lowerBoxDim E)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [mul_zero, mul_one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      have h0_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa only [add_zero] using tendsto_const_nhds.add h0_enn
    calc Filter.liminf
            (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0)
        ≤ Filter.liminf (fun k : ℕ ↦
            ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (ε k : ℝ))) (ε k : ℝ))
            atTop := htend_ε.liminf_le_liminf_comp
      _ ≤ Filter.liminf (fun k : ℕ ↦ lowerBoxDim E + ENNReal.ofReal (2 / ((k : ℝ) + 1))) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hpoint)
      _ = lowerBoxDim E := htend_rhs.liminf_eq

/-- Anti-Frostman infimum characterization of lower box-counting dimension for every nonempty
subset of a Borel metric space. -/
theorem lowerBoxDim_eq_iInf_antiFrostman {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Set X} (hE : E.Nonempty) :
    lowerBoxDim E = ⨅ μ ∈ probMeasuresOn E,
      Filter.liminf (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) := by
  refine le_antisymm (le_iInf₂ fun _ hμ ↦ lowerBoxDim_le_antiFrostman hμ) ?_
  obtain ⟨μ, hμ, hEq⟩ := exists_probMeasuresOn_attaining_lowerBoxDim hE
  exact (iInf₂_le μ hμ).trans_eq hEq

/-- Anti-Frostman infimum characterization of upper box-counting dimension for every nonempty
subset of a Borel metric space. -/
theorem upperBoxDim_eq_iInf_antiFrostman {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Set X} (hE : E.Nonempty) :
    upperBoxDim E = ⨅ μ ∈ probMeasuresOn E,
      Filter.limsup (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) := by
  refine le_antisymm (le_iInf₂ fun _ hμ ↦ upperBoxDim_le_antiFrostman hμ) ?_
  obtain ⟨μ, hμ, hEq⟩ := exists_probMeasuresOn_attaining_upperBoxDim hE
  exact (iInf₂_le μ hμ).trans_eq hEq

end AntiFrostman

/-! ### 6. Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private lemma closure_unitCube_eq_image_Icc :
    closure (euclideanDyadicCube (d := 1) 0 0) =
      (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (0 : ℝ) 1 := by
  rw [closure_euclideanDyadicCube]; ext x
  simp only [Pi.zero_apply, Int.cast_zero, zero_add, pow_zero, mul_one, Set.mem_ofPred_eq,
    Set.mem_image]
  refine ⟨fun hx ↦ ⟨x 0, hx 0, by ext i; fin_cases i; rfl⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩ i; fin_cases i; exact ht

private lemma biLipschitzOnWith_toEuclideanOne (S : Set ℝ) :
    BiLipschitzOnWith 1 1 (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) S := by
  have hiso : Isometry (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) :=
    Isometry.of_dist_eq fun s t ↦ by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  exact ⟨hiso.antilipschitzWith.antilipschitzOnWith, hiso.lipschitzWith.lipschitzOnWith⟩

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}^1$ has lower box-counting dimension $1$.
-/
theorem lowerBoxDim_closure_unitCube_euclideanOne :
    lowerBoxDim (closure (euclideanDyadicCube (d := 1) 0 0)) = 1 := by
  rw [closure_unitCube_eq_image_Icc,
    (biLipschitzOnWith_toEuclideanOne (Set.Icc 0 1)).lowerBoxDim_image, lowerBoxDim_Icc_zero_one]

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}^1$ has upper box-counting dimension $1$.
-/
theorem upperBoxDim_closure_unitCube_euclideanOne :
    upperBoxDim (closure (euclideanDyadicCube (d := 1) 0 0)) = 1 := by
  rw [closure_unitCube_eq_image_Icc,
    (biLipschitzOnWith_toEuclideanOne (Set.Icc 0 1)).upperBoxDim_image, upperBoxDim_Icc_zero_one]

/-- Concrete non-vacuity witness on $[0, 1] \subseteq \mathbb{R}^1$ instantiating the extremal
ball-correlation characterizations and anti-Frostman minimum attainment at dimension $1$. -/
theorem exists_probMeasuresOn_attaining_unitCube_euclideanOne :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := closure (euclideanDyadicCube (d := 1) 0 0)
    E.Nonempty ∧
      Filter.liminf (fun r ↦ scaleLogRatio
        (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) r) (𝓝[>] 0) = 1 ∧
      Filter.limsup (fun r ↦ scaleLogRatio
        (⨅ μ ∈ probMeasuresOn E, ballCorrelation μ r) r) (𝓝[>] 0) = 1 ∧
      (∃ μ ∈ probMeasuresOn E,
        Filter.liminf (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
          (𝓝[>] 0) = 1) ∧
      (∃ μ ∈ probMeasuresOn E,
        Filter.limsup (fun r ↦ ⨆ x ∈ E, scaleLogRatio (μ (Metric.closedBall x r)) r)
          (𝓝[>] 0) = 1) := by
  intro E
  have hEne : E.Nonempty := (nonempty_euclideanDyadicCube 0 0).closure
  refine ⟨hEne, ?_, ?_, ?_, ?_⟩
  · rw [← lowerBoxDim_eq_liminf_iInf_ballCorrelation, lowerBoxDim_closure_unitCube_euclideanOne]
  · rw [← upperBoxDim_eq_limsup_iInf_ballCorrelation, upperBoxDim_closure_unitCube_euclideanOne]
  · obtain ⟨μ, hμ, hEq⟩ := exists_probMeasuresOn_attaining_lowerBoxDim hEne
    exact ⟨μ, hμ, hEq.trans lowerBoxDim_closure_unitCube_euclideanOne⟩
  · obtain ⟨μ, hμ, hEq⟩ := exists_probMeasuresOn_attaining_upperBoxDim hEne
    exact ⟨μ, hμ, hEq.trans upperBoxDim_closure_unitCube_euclideanOne⟩

/-- Concrete non-vacuity witness for `latticeCubeCount` on $[0, 1] \subseteq \mathbb{R}^1$:
at scale $r = 1$, the lattice-cube count is strictly positive and finite. -/
theorem latticeCubeCount_closure_unitCube_euclideanOne_bounds :
    0 < latticeCubeCount 1 (closure (euclideanDyadicCube (d := 1) 0 0)) ∧
      latticeCubeCount 1 (closure (euclideanDyadicCube (d := 1) 0 0)) < ⊤ := by
  let E : Set (EuclideanSpace ℝ (Fin 1)) := closure (euclideanDyadicCube (d := 1) 0 0)
  have hEne : E.Nonempty := (nonempty_euclideanDyadicCube 0 0).closure
  have hpos : 0 < latticeCubeCount 1 E :=
    (Metric.coveringNumber_pos_iff.mpr hEne).trans_le
      (coveringNumber_le_latticeCubeCount le_rfl zero_lt_one E)
  have htb : TotallyBounded E :=
    (isBounded_euclideanDyadicCube 0 0).closure.isCompact_closure.totallyBounded.subset
      subset_closure
  have hlt : latticeCubeCount 1 E < ⊤ := by
    have hcov_ne : Metric.coveringNumber (Real.toNNReal ((1 : ℝ) * 1)) E ≠ ⊤ :=
      coveringNumber_ne_top_of_totallyBounded htb (Real.toNNReal_pos.mpr (by norm_num))
    refine lt_of_le_of_lt (latticeCubeCount_le_const_mul_coveringNumber le_rfl zero_lt_one
      zero_lt_one E) ?_
    rw [lt_top_iff_ne_top]
    exact WithTop.mul_ne_top (ENat.natCast_ne_top _) hcov_ne
  exact ⟨hpos, hlt⟩

end Witnesses


end Papers.arxiv_2505_21217
