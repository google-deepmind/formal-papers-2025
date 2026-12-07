module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08017.Solutions

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical Properties of Generalized Moments for the Smoluchowski Coagulation Equation

This module formalizes Section 4 of Kimura and Miyata (`arXiv:2506.08017v1`): the truncated
generalized moment identity (Theorem 4.2), Pego's generalized moment identity for compactly
supported weights (Proposition 4.1), differential inequalities and time monotonicity for
nonnegative subadditive weights (Corollary 4.3 and Proposition 4.4), and decay of the zeroth
moment $M_0(t) \to 0$ as $t \to \infty$ for strictly positive kernels (Theorem 4.5).

## Main declarations

* `Papers.«arxiv-2506.08017».weakSolution_coagOp_integrable_at_ae`: a.e.-in-time integrability
  bridge connecting `IsWeakSolution` to `integral_mul_coagOp_eq`.
* `Papers.«arxiv-2506.08017».truncGenMoment_hasDerivAt_eq`: Theorem 4.2 (`\label{TMI}`).
* `Papers.«arxiv-2506.08017».pego_generalized_moment_identity`: Proposition 4.1.
* `Papers.«arxiv-2506.08017».truncGenMoment_hasDerivAt_le`,
  `Papers.«arxiv-2506.08017».truncGenMoment_hasDerivAt_nonpos_of_subadditiveOn`, and
  `Papers.«arxiv-2506.08017».truncGenMoment_antitoneOn_of_subadditiveOn`: Corollary 4.3.
* `Papers.«arxiv-2506.08017».genMomentENNReal_antitoneOn_of_subadditiveOn`,
  `Papers.«arxiv-2506.08017».genMomentENNReal_lt_top_of_subadditiveOn`,
  `Papers.«arxiv-2506.08017».genMoment_antitoneOn_of_subadditiveOn`,
  `Papers.«arxiv-2506.08017».momentENNReal_zero_antitoneOn`,
  `Papers.«arxiv-2506.08017».momentENNReal_one_antitoneOn`,
  `Papers.«arxiv-2506.08017».moment_zero_antitoneOn`, and
  `Papers.«arxiv-2506.08017».moment_one_antitoneOn`: Proposition 4.4.
* `Papers.«arxiv-2506.08017».kernelTailInf_pos_iff`,
  `Papers.«arxiv-2506.08017».tendsto_moment_zero_atTop_eq_zero`, and
  `Papers.«arxiv-2506.08017».tendsto_moment_zero_atTop_eq_zero_of_sInf`:
  Theorem 4.5 (`\label{M0inf}`).

## Source correspondence

* Proposition 4.1 (`Kimura-Miyata-SCE-v2.tex`, lines 506--551):
  `pego_generalized_moment_identity`.
* Theorem `\ref{TMI}` (`Kimura-Miyata-SCE-v2.tex`, lines 554--604):
  `truncGenMoment_hasDerivAt_eq`.
* Corollary `\ref{truncated moment identity cor}` (`Kimura-Miyata-SCE-v2.tex`, lines 606--616):
  `truncGenMoment_hasDerivAt_le`, `truncGenMoment_hasDerivAt_nonpos_of_subadditiveOn`,
  `truncGenMoment_antitoneOn_of_subadditiveOn`.
* Proposition `\ref{Monotonically decreasing property of the moment}`
  (`Kimura-Miyata-SCE-v2.tex`, lines 618--633): `genMomentENNReal_antitoneOn_of_subadditiveOn`,
  `genMomentENNReal_lt_top_of_subadditiveOn`, `genMoment_antitoneOn_of_subadditiveOn`,
  `momentENNReal_zero_antitoneOn`, `momentENNReal_one_antitoneOn`, `moment_zero_antitoneOn`,
  `moment_one_antitoneOn`.
* Theorem `\ref{M0inf}` (`Kimura-Miyata-SCE-v2.tex`, lines 637--694):
  `kernelTailInf_pos_iff`, `tendsto_moment_zero_atTop_eq_zero`,
  `tendsto_moment_zero_atTop_eq_zero_of_sInf`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section IntegrabilityBridge

private theorem weakSolution_aestronglyMeasurable_slice {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict (Ioi (0 : ℝ))) := by
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  rw [← hunion]
  refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
  exact (hu.u_locInt_t t ht ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable

private theorem isCoagulationKernel_aestronglyMeasurable {K : ℝ → ℝ → ℝ}
    (hK : IsCoagulationKernel K) :
    AEStronglyMeasurable (Function.uncurry K)
      (volume.restrict (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) := by
  have hunion :
      (⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ) + 1) ×ˢ Icc (0 : ℝ) ((n : ℝ) + 1)) =
        Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_Icc, mem_Ici]
    refine ⟨fun ⟨_, ⟨hx, _⟩, ⟨hy, _⟩⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max x y)
    have hxn : x ≤ (n : ℝ) + 1 := by linarith [le_max_left x y]
    have hyn : y ≤ (n : ℝ) + 1 := by linarith [le_max_right x y]
    exact ⟨n, ⟨hx, hxn⟩, ⟨hy, hyn⟩⟩
  rw [← hunion]
  refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
  have hcomp : IsCompact (Icc (0 : ℝ) ((n : ℝ) + 1) ×ˢ Icc (0 : ℝ) ((n : ℝ) + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub :
      Icc (0 : ℝ) ((n : ℝ) + 1) ×ˢ Icc (0 : ℝ) ((n : ℝ) + 1) ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    prod_mono Icc_subset_Ici_self Icc_subset_Ici_self
  exact ((hK.locallyIntegrable.mono_set hsub).integrableOn_isCompact hcomp).aestronglyMeasurable

/-- Bridge lemma connecting `IsWeakSolution` to the triangle and tail integrability hypotheses
of `integral_mul_coagOp_eq` for a.e. $t \in (0, T)$. -/
theorem weakSolution_coagOp_integrable_at_ae {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t) ∧
      InL1Weighted (fun x ↦ u x t) ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 t * u p.2 t) (Ioc 0 r ×ˢ Ioi (0 : ℝ)) ∧
      IntegrableOn ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator
        (fun q ↦ b (q.1 + q.2) * K q.1 q.2 * u q.1 t * u q.2 t)) (Ioc 0 r ×ˢ Ioc 0 r) ∧
      IntegrableOn ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator
        (fun q ↦ b q.1 * K q.1 q.2 * u q.1 t * u q.2 t)) (Ioc 0 r ×ˢ Ioc 0 r) ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * K p.1 p.2 * u p.1 t * u p.2 t)
        (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
  have hloss_ae := weakSolution_loss_integrable_ae hu
  have hu_nn_prod :
      ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) T))),
        0 ≤ u p.1 p.2 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono Subset.rfl Ioo_subset_Icc_self) hu.u_nonneg
  have hu_nn_ae :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t := by
    have hmeas_u : AEStronglyMeasurable (Function.uncurry u)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) T))) := by
      rw [Measure.prod_restrict]
      exact hu.u_meas.mono_measure
        (Measure.restrict_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self) le_rfl)
    have hzero_prod :
        (∫⁻ p, ENNReal.ofReal ((-Function.uncurry u) p)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) T)))) = 0 := by
      rw [lintegral_eq_zero_iff' hmeas_u.neg.aemeasurable.ennreal_ofReal]
      filter_upwards [hu_nn_prod] with p hp
      simp [Function.uncurry, hp]
    rw [lintegral_prod_symm _ hmeas_u.neg.aemeasurable.ennreal_ofReal] at hzero_prod
    have hae_t := (lintegral_eq_zero_iff'
      hmeas_u.neg.aemeasurable.ennreal_ofReal.lintegral_prod_left').mp hzero_prod
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_t] with t ht_mem ht
    have hslice := (weakSolution_aestronglyMeasurable_slice hu
      (Ioo_subset_Icc_self ht_mem)).neg.aemeasurable.ennreal_ofReal
    have hae_x := (lintegral_eq_zero_iff' hslice).mp ht
    filter_upwards [hae_x] with x hx
    have hle : -u x t ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    linarith
  obtain ⟨_, hu_linfty_icc⟩ := hu.u_linfty
  have hu_linfty_ioo :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), InL1Weighted (fun x ↦ u x t) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hu_linfty_icc]
      with t ht
    exact ht.1
  have hloss_prod :
      Integrable (Function.uncurry (lossOp K u))
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioo (0 : ℝ) T))) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (Function.uncurry (lossOp K u)) (Ioc 0 r ×ˢ Ioo 0 T)
    have hcomp : IsCompact (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
    have hsub : Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) T ⊆ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T :=
      prod_mono Icc_subset_Ici_self Subset.rfl
    exact ((hu.loss_locInt.mono_set hsub).integrableOn_isCompact hcomp).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hloss_x_ae :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        IntegrableOn (fun x ↦ lossOp K u x t) (Ioc 0 r) :=
    Integrable.prod_left_ae hloss_prod
  have hK_meas_all := isCoagulationKernel_aestronglyMeasurable hK
  have hIoc_Ici : Ioc (0 : ℝ) r ⊆ Ici 0 := Ioc_subset_Icc_self.trans Icc_subset_Ici_self
  have hK_meas :
      AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hK_meas_all.mono_measure
      (Measure.restrict_mono (Set.prod_mono hIoc_Ici Ioi_subset_Ici_self) le_rfl)
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.mono (Icc_subset_Ici_self : Icc (0 : ℝ) r ⊆ Ici 0))
  have hb_sum_cont : ContinuousOn (fun q : ℝ × ℝ ↦ b (q.1 + q.2)) (Icc 0 r ×ˢ Icc 0 r) :=
    hb.comp (continuous_fst.add continuous_snd).continuousOn
      fun q hq ↦ add_nonneg hq.1.1 hq.2.1
  obtain ⟨Mb_sum, hMb_sum⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hb_sum_cont
  have hS_meas : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ≤ r} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [ae_restrict_iff' measurableSet_Ioo] at hu_nn_ae hu_linfty_ioo hloss_x_ae hloss_ae ⊢
  filter_upwards [hu_nn_ae, hu_linfty_ioo, hloss_x_ae, hloss_ae]
    with t hnn_t hlinfty_t hloss_x_t hloss_y_t ht_mem
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t := hnn_t ht_mem
  have hlinfty : InL1Weighted (fun x ↦ u x t) := hlinfty_t ht_mem
  have hloss_x : IntegrableOn (fun x ↦ lossOp K u x t) (Ioc 0 r) := hloss_x_t ht_mem
  have hloss_y :
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        IntegrableOn (fun y ↦ K x y * u x t * u y t) (Ioi (0 : ℝ)) :=
    hloss_y_t ht_mem
  have hv_meas : AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict (Ioi (0 : ℝ))) :=
    weakSolution_aestronglyMeasurable_slice hu (Ioo_subset_Icc_self ht_mem)
  have hv_meas_r : AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict (Ioc 0 r)) :=
    hv_meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  let μprod : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))
  have hker_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 t * u p.2 t) μprod :=
    ((hK_meas.mul (hv_meas_r.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      (hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hker_nn : ∀ᵐ p ∂μprod, 0 ≤ K p.1 p.2 * u p.1 t * u p.2 t := by
    have hp1 : ∀ᵐ p ∂μprod, p.1 ∈ Ioc 0 r :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hp2 : ∀ᵐ p ∂μprod, p.2 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    have hu1 : ∀ᵐ p ∂μprod, 0 ≤ u p.1 t :=
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn)
    have hu2 : ∀ᵐ p ∂μprod, 0 ≤ u p.2 t := Measure.quasiMeasurePreserving_snd.ae hnn
    filter_upwards [hp1, hp2, hu1, hu2] with p h1 h2 h3 h4
    exact mul_nonneg (mul_nonneg (hK.nonneg p.1 h1.1.le p.2 h2.le) h3) h4
  have hker_lintegral :
      (∫⁻ p, ENNReal.ofReal (K p.1 p.2 * u p.1 t * u p.2 t) ∂μprod) < ⊤ := by
    rw [lintegral_prod]
    · have hcongr :
          (fun x ↦ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (K x y * u x t * u y t)) =ᵐ[
            volume.restrict (Ioc 0 r)]
          fun x ↦ ENNReal.ofReal (lossOp K u x t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hloss_y]
          with x hx hux hint_y
        have hy_nn : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ K x y * u x t * u y t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with y hy huy
          exact mul_nonneg (mul_nonneg (hK.nonneg x hx.1.le y hy.le) hux) huy
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y hy_nn, lossOp_def]
      rw [lintegral_congr_ae hcongr]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hloss_x.2
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · exact hker_meas.aemeasurable.ennreal_ofReal
  have hker_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 t * u p.2 t) (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine ⟨hker_meas, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hker_lintegral
    filter_upwards [hker_nn] with p hp
    rw [Real.eNorm_eq_ofReal hp]
  have hb1_meas :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ b p.1)
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hb_ioc : AEStronglyMeasurable b (volume.restrict (Ioc 0 r)) :=
      (hb.mono hIoc_Ici).aestronglyMeasurable measurableSet_Ioc
    exact hb_ioc.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hloss_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * K p.1 p.2 * u p.1 t * u p.2 t)
        (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
    have hmul :
        IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * (K p.1 p.2 * u p.1 t * u p.2 t))
          (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hker_int ⊢
      refine hker_int.bdd_mul (c := Mb) hb1_meas ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with p hp
      exact hMb p.1 (Ioc_subset_Icc_self hp)
    refine hmul.congr_fun (fun p _ ↦ by ring) (measurableSet_Ioc.prod measurableSet_Ioi)
  have hdiag_tri :
      IntegrableOn ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator
        (fun q ↦ b q.1 * K q.1 q.2 * u q.1 t * u q.2 t)) (Ioc 0 r ×ˢ Ioc 0 r) :=
    (hloss_int.mono_set (prod_mono Subset.rfl Ioc_subset_Ioi_self)).indicator hS_meas
  have hker_sq :
      Integrable (fun q : ℝ × ℝ ↦ K q.1 q.2 * u q.1 t * u q.2 t)
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) := by
    rw [Measure.prod_restrict]
    exact hker_int.mono_set (prod_mono Subset.rfl Ioc_subset_Ioi_self)
  have hb_sum_meas :
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ b (q.1 + q.2))
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) := by
    rw [Measure.prod_restrict]
    exact (hb_sum_cont.mono
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hgain_tri :
      IntegrableOn ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator
        (fun q ↦ b (q.1 + q.2) * K q.1 q.2 * u q.1 t * u q.2 t)) (Ioc 0 r ×ˢ Ioc 0 r) := by
    have hmul :
        IntegrableOn (fun q : ℝ × ℝ ↦ b (q.1 + q.2) * (K q.1 q.2 * u q.1 t * u q.2 t))
          (Ioc 0 r ×ˢ Ioc 0 r) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      refine hker_sq.bdd_mul (c := Mb_sum) hb_sum_meas ?_
      rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq ↦ ?_
      exact hMb_sum q ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩
    exact (hmul.congr_fun (fun q _ ↦ by ring)
      (measurableSet_Ioc.prod measurableSet_Ioc)).indicator hS_meas
  exact ⟨hnn, hlinfty, hker_int, hgain_tri, hdiag_tri, hloss_int⟩

end IntegrabilityBridge

section TruncatedAndPegoIdentities

/-- **Theorem 4.2 (`\label{TMI}`, Truncated generalized moment identity)**:
For a weak solution $u$ on $[0, T]$, $b \in C^0(\overline{\mathbb{R}}_+)$, and $r \ge 0$,
$$\partial_t m^b(r, t) = \frac{1}{2} \int_0^r \int_0^{r-x}
  (b(x+y)-b(x)-b(y)) K(x,y) u(x,t) u(y,t)\,dy\,dx
  - \int_0^r b(x) u(x,t) \int_{r-x}^\infty K(x,y) u(y,t)\,dy\,dx$$
for almost every $t \in (0, T)$. -/
theorem truncGenMoment_hasDerivAt_eq {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (truncGenMoment u b r)
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
            (b (x + y) - b x - b y) * K x y * u x t * u y t) -
          ∫ x in (0 : ℝ)..r, b x * u x t * ∫ y in Ioi (r - x), K x y * u y t) t := by
  have hderiv := weakSolution_truncGenMoment_hasDerivAt hT hu hb hr
  have hint := weakSolution_coagOp_integrable_at_ae (r := r) hK hu hb
  filter_upwards [hderiv, hint] with t ht ⟨_, _, _, hgain_tri, hdiag_tri, hloss_int⟩
  have hid := integral_mul_coagOp_eq (v := fun x ↦ u x t) hK hr hgain_tri hdiag_tri hloss_int
  change (∫ x in (0 : ℝ)..r, b x * coagOp K u x t) = _ at hid
  rw [hid] at ht
  exact ht

/-- **Proposition 4.1 (Pego's generalized moment identity)**:
For a weak solution $u$ on $[0, T]$ and a compactly supported weight
$a \in C^0_0(\overline{\mathbb{R}}_+)$, $M^a(t) < \infty$ and $x \mapsto a(x) u(x, t)$ is
integrable on $(0, \infty)$ for all $t \in [0, T]$, and
$$\frac{d}{dt} M^a(t) = \frac{1}{2} \int_0^\infty \int_0^\infty
  (a(x + y) - a(x) - a(y)) K(x, y) u(x, t) u(y, t)\,dy\,dx$$
for almost every $t \in (0, T)$. -/
theorem pego_generalized_moment_identity {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Ici (0 : ℝ)))
    (ha_supp : ∃ R > 0, ∀ x ≥ R, a x = 0) :
    (∀ t ∈ Icc (0 : ℝ) T, genMomentENNReal u a t < ⊤) ∧
    (∀ t ∈ Icc (0 : ℝ) T, IntegrableOn (fun x ↦ a x * u x t) (Ioi (0 : ℝ))) ∧
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun s ↦ genMoment u a s)
        ((1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          (a (x + y) - a x - a y) * K x y * u x t * u y t) t := by
  obtain ⟨R, hR_pos, ha_zero⟩ := ha_supp
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0))
  have hint_ioc : ∀ t ∈ Icc (0 : ℝ) T, IntegrableOn (fun x ↦ a x * u x t) (Ioc 0 R) := by
    intro t ht
    have ha_ioc_meas : AEStronglyMeasurable a (volume.restrict (Ioc 0 R)) :=
      (ha.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioc
    refine (hu.u_locInt_t t ht R hR_pos.le).bdd_mul (c := Ma) ha_ioc_meas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    exact hMa x (Ioc_subset_Icc_self hx)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [genMomentENNReal_def, ← Ioc_union_Ioi_eq_Ioi hR_pos.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have htail_zero : (∫⁻ x in Ioi R, ENNReal.ofReal (a x * u x t)) = 0 := by
      have hsub_zero : ∀ x ∈ Ioi R, ENNReal.ofReal (a x * u x t) = 0 := fun x hx ↦ by
        simp [ha_zero x (mem_Ioi.mp hx).le]
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hsub_zero),
        lintegral_zero]
    have hfin_ioc : (∫⁻ x in Ioc 0 R, ENNReal.ofReal (a x * u x t)) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hint_ioc t ht).2
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [htail_zero, add_zero]
    exact hfin_ioc
  · intro t ht
    have hint_tail : IntegrableOn (fun x ↦ a x * u x t) (Ioi R) := by
      refine (integrableOn_zero (μ := volume) (s := Ioi R)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      simp [ha_zero x (mem_Ioi.mp hx).le]
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le]
    exact (hint_ioc t ht).union hint_tail
  · have h2R_nonneg : (0 : ℝ) ≤ 2 * R := by positivity
    have hgen_eq : (fun s ↦ genMoment u a s) = truncGenMoment u a (2 * R) := by
      ext s
      rw [genMoment_def, truncGenMoment_eq_setIntegral h2R_nonneg,
        ← Ioc_union_Ioi_eq_Ioi h2R_nonneg]
      have hzero_tail : (∫ x in Ioi (2 * R), a x * u x s) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [ha_zero x (by linarith [mem_Ioi.mp hx])]
      by_cases hint_ioc_2R : IntegrableOn (fun x ↦ a x * u x s) (Ioc 0 (2 * R))
      · have hint_tail : IntegrableOn (fun x ↦ a x * u x s) (Ioi (2 * R)) := by
          refine (integrableOn_zero (μ := volume) (s := Ioi (2 * R))).congr_fun ?_
            measurableSet_Ioi
          intro x hx
          simp [ha_zero x (by linarith [mem_Ioi.mp hx])]
        rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_ioc_2R hint_tail,
          hzero_tail, add_zero]
      · have hnot_union :
            ¬IntegrableOn (fun x ↦ a x * u x s) (Ioc 0 (2 * R) ∪ Ioi (2 * R)) :=
          fun h ↦ hint_ioc_2R (h.mono_set subset_union_left)
        rw [integral_undef hnot_union, integral_undef hint_ioc_2R]
    have hderiv := truncGenMoment_hasDerivAt_eq hT hK hu ha h2R_nonneg
    have hint_R := weakSolution_coagOp_integrable_at_ae (r := R) hK hu ha
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv, hint_R]
      with t ht_mem ht ⟨_, _, hker_R, _, _, _⟩
    rw [hgen_eq]
    let μ : Measure (ℝ × ℝ) :=
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let Φ : ℝ × ℝ → ℝ :=
      fun p ↦ (a (p.1 + p.2) - a p.1 - a p.2) * K p.1 p.2 * u p.1 t * u p.2 t
    have ha_bound_all : ∀ x ≥ 0, ‖a x‖ ≤ Ma := by
      intro x hx
      rcases le_or_gt x R with hxR | hxR
      · exact hMa x ⟨hx, hxR⟩
      · rw [ha_zero x hxR.le, norm_zero]
        exact le_trans (norm_nonneg (a 0)) (hMa 0 ⟨le_rfl, hR_pos.le⟩)
    have hK_meas_all := isCoagulationKernel_aestronglyMeasurable hK
    have hv_meas := weakSolution_aestronglyMeasurable_slice hu (Ioo_subset_Icc_self ht_mem)
    have hΦ_meas : AEStronglyMeasurable Φ μ := by
      have hK_meas : AEStronglyMeasurable (Function.uncurry K) μ := by
        dsimp only [μ]
        rw [Measure.prod_restrict]
        exact hK_meas_all.mono_measure
          (Measure.restrict_mono (Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self) le_rfl)
      have ha_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ a (p.1 + p.2) - a p.1 - a p.2)
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
        refine ((ha.comp (continuous_fst.add continuous_snd).continuousOn
          fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ add_nonneg hp.1.le hp.2.le).sub
            (ha.comp continuous_fst.continuousOn
              fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.1.le)).sub
              (ha.comp continuous_snd.continuousOn
                fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.2.le)
      have ha_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ a (p.1 + p.2) - a p.1 - a p.2) μ := by
        dsimp only [μ]
        rw [Measure.prod_restrict]
        exact ha_cont_prod.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      exact ((ha_meas.mul hK_meas).mul
        (hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
        (hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hΦ_int_left : IntegrableOn Φ (Ioc 0 R ×ˢ Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hker_R ⊢
      have ha_meas_left :
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦ a (p.1 + p.2) - a p.1 - a p.2)
            ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        rw [Measure.prod_restrict]
        have hc : ContinuousOn (fun p : ℝ × ℝ ↦ a (p.1 + p.2) - a p.1 - a p.2)
            (Ioc 0 R ×ˢ Ioi (0 : ℝ)) :=
          ((ha.comp (continuous_fst.add continuous_snd).continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ Ioc 0 R ×ˢ Ioi 0) ↦ add_nonneg hp.1.1.le hp.2.le).sub
              (ha.comp continuous_fst.continuousOn
                fun (p : ℝ × ℝ) (hp : p ∈ Ioc 0 R ×ˢ Ioi 0) ↦ hp.1.1.le)).sub
                (ha.comp continuous_snd.continuousOn
                  fun (p : ℝ × ℝ) (hp : p ∈ Ioc 0 R ×ˢ Ioi 0) ↦ hp.2.le)
        exact hc.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)
      have hmul := hker_R.bdd_mul (c := 3 * Ma) ha_meas_left ?_
      · refine hmul.congr ?_
        refine ae_of_all _ fun p ↦ ?_
        dsimp only [Φ]
        ring
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp1 hp2
        have h1 : ‖a (p.1 + p.2)‖ ≤ Ma := ha_bound_all (p.1 + p.2) (add_nonneg hp1.1.le hp2.le)
        have h2 : ‖a p.1‖ ≤ Ma := ha_bound_all p.1 hp1.1.le
        have h3 : ‖a p.2‖ ≤ Ma := ha_bound_all p.2 hp2.le
        have htri1 := norm_sub_le (a (p.1 + p.2) - a p.1) (a p.2)
        have htri2 := norm_sub_le (a (p.1 + p.2)) (a p.1)
        linarith
    have hΦ_int_right : IntegrableOn Φ (Ioi (0 : ℝ) ×ˢ Ioc 0 R) := by
      have hswap : Integrable (Φ ∘ Prod.swap)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 R))) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦ_int_left
        exact hΦ_int_left.swap
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      refine hswap.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp1 hp2
      simp only [Function.comp_apply, Φ, Prod.fst_swap, Prod.snd_swap]
      rw [add_comm p.2 p.1, hK.symm p.2 hp2.1.le p.1 hp1.le]
      ring
    have hΦ_int : Integrable Φ μ := by
      dsimp only [μ]
      rw [Measure.prod_restrict]
      change IntegrableOn Φ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      have hunion_int : IntegrableOn Φ ((Ioc 0 R ×ˢ Ioi (0 : ℝ)) ∪ (Ioi (0 : ℝ) ×ˢ Ioc 0 R)) :=
        hΦ_int_left.union hΦ_int_right
      refine hunion_int.of_forall_sdiff_eq_zero
        (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
      have hp1 : R < p.1 := by
        by_contra hle
        exact hp.2 (Or.inl ⟨⟨hp.1.1, not_lt.mp hle⟩, hp.1.2⟩)
      have hp2 : R < p.2 := by
        by_contra hle
        exact hp.2 (Or.inr ⟨hp.1.1, ⟨hp.1.2, not_lt.mp hle⟩⟩)
      simp [Φ, ha_zero p.1 hp1.le, ha_zero p.2 hp2.le, ha_zero (p.1 + p.2) (by linarith)]
    let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * R}
    have hD_meas : MeasurableSet D :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have hsplit := integral_add_compl hD_meas hΦ_int
    have hD_eq : (∫ p in D, Φ p ∂μ) =
        ∫ x in (0 : ℝ)..(2 * R), ∫ y in (0 : ℝ)..(2 * R - x), Φ (x, y) := by
      rw [← integral_indicator hD_meas, integral_prod _ (hΦ_int.indicator hD_meas)]
      have houter : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), D.indicator Φ (x, y)) =
          ∫ x in Ioc 0 (2 * R), ∫ y in Ioi (0 : ℝ), D.indicator Φ (x, y) := by
        have hzero_outer : (∫ x in Ioi (2 * R), ∫ y in Ioi (0 : ℝ), D.indicator Φ (x, y)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          have : ¬(x + y ≤ 2 * R) := by linarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
          simp [D, this]
        have hint_outer : IntegrableOn
            (fun x ↦ ∫ y in Ioi (0 : ℝ), D.indicator Φ (x, y)) (Ioi (0 : ℝ)) :=
          (hΦ_int.indicator hD_meas).integral_prod_left
        have hunion_eq := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_outer.mono_set Ioc_subset_Ioi_self)
          (hint_outer.mono_set (Ioi_subset_Ioi h2R_nonneg))
        rw [Ioc_union_Ioi_eq_Ioi h2R_nonneg, hzero_outer, add_zero] at hunion_eq
        exact hunion_eq
      rw [houter, intervalIntegral.integral_of_le h2R_nonneg]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
          (Integrable.prod_right_ae (hΦ_int.indicator hD_meas))] with x hx hint_y
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
      have hzero_inner : (∫ y in Ioi (2 * R - x), D.indicator Φ (x, y)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have : ¬(x + y ≤ 2 * R) := by linarith [mem_Ioi.mp hy]
        simp [D, this]
      have hunion_in := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (IntegrableOn.mono_set hint_y Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set hint_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)))
      rw [Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2), hzero_inner, add_zero] at hunion_in
      rw [hunion_in]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have : x + y ≤ 2 * R := by linarith [hy.2]
      simp [D, this]
    let E₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < R}
    let E₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < R}
    have hE₁_meas : MeasurableSet E₁ := measurableSet_lt measurable_fst measurable_const
    have hE₂_meas : MeasurableSet E₂ := measurableSet_lt measurable_snd measurable_const
    have hDc_split : (∫ p in Dᶜ, Φ p ∂μ) =
        (∫ p in Dᶜ, E₁.indicator Φ p ∂μ) + (∫ p in Dᶜ, E₂.indicator Φ p ∂μ) := by
      rw [← integral_add (hΦ_int.integrableOn.indicator hE₁_meas)
        (hΦ_int.integrableOn.indicator hE₂_meas)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hD_meas.compl,
        ae_restrict_of_ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)),
        ae_restrict_of_ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))]
        with p hpDc hp1 hp2
      have hsum_gt : 2 * R < p.1 + p.2 := not_le.mp hpDc
      by_cases h1 : p.1 < R
      · have h2 : ¬(p.2 < R) := by linarith
        simp [E₁, E₂, h1, h2]
      · by_cases h2 : p.2 < R
        · simp [E₁, E₂, h1, h2]
        · have hp1_ge : R ≤ p.1 := not_lt.mp h1
          have hp2_ge : R ≤ p.2 := not_lt.mp h2
          simp [E₁, E₂, h1, h2, Φ, ha_zero p.1 hp1_ge, ha_zero p.2 hp2_ge,
            ha_zero (p.1 + p.2) (by linarith)]
    have hE₂_eq_E₁ : (∫ p in Dᶜ, E₂.indicator Φ p ∂μ) = ∫ p in Dᶜ, E₁.indicator Φ p ∂μ := by
      rw [← integral_indicator hD_meas.compl, ← integral_indicator hD_meas.compl,
        integral_prod _ ((hΦ_int.indicator hE₂_meas).indicator hD_meas.compl),
        integral_prod_symm _ ((hΦ_int.indicator hE₁_meas).indicator hD_meas.compl)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      by_cases hsum : x + y ≤ 2 * R
      · simp [D, hsum, add_comm y x]
      · by_cases hyR : y < R
        · simp only [D, E₁, E₂, indicator_apply, mem_compl_iff, mem_ofPred_eq, hsum,
            not_false_eq_true, ↓reduceIte, hyR, add_comm y x, Φ]
          rw [hK.symm y (mem_Ioi.mp hy).le x (mem_Ioi.mp hx).le]
          ring
        · simp [D, E₁, E₂, hsum, hyR, add_comm y x]
    have hE₁_int_prod := (hΦ_int.indicator hE₁_meas).indicator hD_meas.compl
    have hE₁_eq : (∫ p in Dᶜ, E₁.indicator Φ p ∂μ) =
        - ∫ x in (0 : ℝ)..(2 * R), a x * u x t * ∫ y in Ioi (2 * R - x), K x y * u y t := by
      rw [← integral_indicator hD_meas.compl, integral_prod _ hE₁_int_prod]
      have houter_R :
          (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Dᶜ.indicator (E₁.indicator Φ) (x, y)) =
          ∫ x in Ioc 0 (2 * R), ∫ y in Ioi (0 : ℝ), Dᶜ.indicator (E₁.indicator Φ) (x, y) := by
        have hzero_outer :
            (∫ x in Ioi (2 * R), ∫ y in Ioi (0 : ℝ),
              Dᶜ.indicator (E₁.indicator Φ) (x, y)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
          have : ¬(x < R) := by linarith [mem_Ioi.mp hx]
          simp [E₁, this]
        have hint_outer : IntegrableOn
            (fun x ↦ ∫ y in Ioi (0 : ℝ), Dᶜ.indicator (E₁.indicator Φ) (x, y)) (Ioi (0 : ℝ)) :=
          hE₁_int_prod.integral_prod_left
        have hunion_eq := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_outer.mono_set Ioc_subset_Ioi_self)
          (hint_outer.mono_set (Ioi_subset_Ioi h2R_nonneg))
        rw [Ioc_union_Ioi_eq_Ioi h2R_nonneg, hzero_outer, add_zero] at hunion_eq
        exact hunion_eq
      rw [houter_R, intervalIntegral.integral_of_le h2R_nonneg, ← integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      have hne_R : ∀ᵐ x ∂volume.restrict (Ioc 0 (2 * R)), x ≠ R :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton R))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_R,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
          (Integrable.prod_right_ae hE₁_int_prod)] with x hx hxR hint_y
      rcases lt_or_gt_of_ne hxR with hx_lt | hx_gt
      · have hinner :
            (∫ y in Ioi (0 : ℝ), Dᶜ.indicator (E₁.indicator Φ) (x, y)) =
            ∫ y in Ioi (2 * R - x), -(a x * u x t * (K x y * u y t)) := by
          have hzero_init :
              (∫ y in Ioc 0 (2 * R - x), Dᶜ.indicator (E₁.indicator Φ) (x, y)) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
            have hle : x + y ≤ 2 * R := by linarith [hy.2]
            simp [D, hle]
          have hunion_in := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            (IntegrableOn.mono_set hint_y Ioc_subset_Ioi_self)
            (IntegrableOn.mono_set hint_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)))
          rw [Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2), hzero_init, zero_add] at hunion_in
          rw [hunion_in]
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          have hy_gt : 2 * R - x < y := hy
          have hsum_gt : ¬(x + y ≤ 2 * R) := by linarith
          have hy_R : R ≤ y := by linarith
          simp only [D, E₁, indicator_apply, mem_compl_iff, mem_ofPred_eq, hsum_gt,
            not_false_eq_true, ↓reduceIte, hx_lt, Φ, ha_zero y hy_R,
            ha_zero (x + y) (by linarith)]
          ring
        rw [hinner, integral_neg, integral_const_mul]
      · have hzero_lhs : (∫ y in Ioi (0 : ℝ), Dᶜ.indicator (E₁.indicator Φ) (x, y)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
          have : ¬(x < R) := not_lt.mpr hx_gt.le
          simp [E₁, this]
        rw [hzero_lhs, ha_zero x hx_gt.le]
        simp
    have hfull_eq : (∫ p, Φ p ∂μ) =
        ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Φ (x, y) :=
      integral_prod _ hΦ_int
    have hcombine :
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * R), ∫ y in (0 : ℝ)..(2 * R - x), Φ (x, y)) -
          (∫ x in (0 : ℝ)..(2 * R), a x * u x t * ∫ y in Ioi (2 * R - x), K x y * u y t) =
        (1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Φ (x, y) := by
      rw [← hfull_eq, ← hsplit, hD_eq, hDc_split, hE₂_eq_E₁, hE₁_eq]
      ring
    dsimp only [Φ] at hcombine
    rw [hcombine] at ht
    exact ht

end TruncatedAndPegoIdentities

section MonotonicityOfMoments

/-- **Corollary 4.3 (`\label{truncated moment identity cor}`, first part)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$, then for $r \ge 0$ and a.e.
$t \in (0, T)$,
$$\partial_t m^b(r, t) \le \frac{1}{2} \int_0^r \int_0^{r-x}
  (b(x+y)-b(x)-b(y)) K(x,y) u(x,t) u(y,t)\,dy\,dx.$$ -/
theorem truncGenMoment_hasDerivAt_le {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∃ d : ℝ, HasDerivAt (truncGenMoment u b r) d t ∧
        d ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
          (b (x + y) - b x - b y) * K x y * u x t * u y t := by
  have hderiv := truncGenMoment_hasDerivAt_eq hT hK hu hb hr
  have hint := weakSolution_coagOp_integrable_at_ae (r := r) hK hu hb
  filter_upwards [hderiv, hint] with t ht ⟨hnn, _, _, _, _, _⟩
  refine ⟨_, ht, ?_⟩
  have htail_nn :
      0 ≤ ∫ x in (0 : ℝ)..r, b x * u x t * ∫ y in Ioi (r - x), K x y * u y t := by
    rw [intervalIntegral.integral_of_le hr]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn] with x hx hux
    have hinner_nn : 0 ≤ ∫ y in Ioi (r - x), K x y * u y t := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)) hnn]
        with y hy huy
      have hy0 : 0 ≤ y := le_trans (sub_nonneg.mpr hx.2) (mem_Ioi.mp hy).le
      exact mul_nonneg (hK.nonneg x hx.1.le y hy0) huy
    exact mul_nonneg (mul_nonneg (hb_nonneg x hx.1.le) hux) hinner_nn
  linarith

/-- **Corollary 4.3 (`\label{truncated moment identity cor}`, second part)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is subadditive on $[0, \infty)$,
then $\partial_t m^b(r, t) \le 0$ for $r \ge 0$ and a.e. $t \in (0, T)$. -/
theorem truncGenMoment_hasDerivAt_nonpos_of_subadditiveOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : SubadditiveOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∃ d : ℝ, HasDerivAt (truncGenMoment u b r) d t ∧ d ≤ 0 := by
  have hle := truncGenMoment_hasDerivAt_le hT hK hu hb hb_nonneg hr
  have hint := weakSolution_coagOp_integrable_at_ae (r := r) hK hu hb
  filter_upwards [hle, hint] with t ⟨d, hd_has, hd_le⟩ ⟨hnn, _, _, _, _, _⟩
  refine ⟨d, hd_has, ?_⟩
  have htri_nonpos :
      (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
        (b (x + y) - b x - b y) * K x y * u x t * u y t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hr]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn] with x hx hux
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn] with y hy huy
    have hb_diff : b (x + y) - b x - b y ≤ 0 := by
      linarith [hb_sub x hx.1.le y hy.1.le]
    have hker_nn : 0 ≤ K x y * u x t * u y t :=
      mul_nonneg (mul_nonneg (hK.nonneg x hx.1.le y hy.1.le) hux) huy
    have : (b (x + y) - b x - b y) * K x y * u x t * u y t =
        (b (x + y) - b x - b y) * (K x y * u x t * u y t) := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg hb_diff hker_nn
  linarith

/-- **Corollary 4.3 (time monotonicity of truncated moments)**:
For $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ subadditive on $[0, \infty)$ and
$r \ge 0$, $t \mapsto m^b(r, t)$ is antitone on $[0, T]$. -/
theorem truncGenMoment_antitoneOn_of_subadditiveOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : SubadditiveOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (truncGenMoment u b r) (Icc (0 : ℝ) T) := by
  have hae_nonpos :
      ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) T), ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ ≤ 0 := by
    have hderiv1 := weakSolution_truncGenMoment_hasDerivAt hT hu hb hr
    have hderiv2 := truncGenMoment_hasDerivAt_nonpos_of_subadditiveOn
      hT hK hu hb hb_nonneg hb_sub hr
    filter_upwards [hderiv1, hderiv2] with τ h1 ⟨d, h2, hd0⟩
    rwa [h1.unique h2]
  have hae_ioc :
      ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) T), ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ ≤ 0 := by
    have hdiff : Ioc (0 : ℝ) T \ Ioo (0 : ℝ) T ⊆ ({T} : Set ℝ) := by
      intro τ hτ
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hτ
      rcases hτ.2 with h0 | hT_le
      · linarith [hτ.1.1]
      · exact mem_singleton_iff.mpr (le_antisymm hτ.1.2 hT_le)
    have hnull : volume (Ioc (0 : ℝ) T \ Ioo (0 : ℝ) T) = 0 :=
      measure_mono_null hdiff (measure_singleton T)
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_nonpos
    have hcompl : ∀ᵐ τ, τ ∉ Ioc (0 : ℝ) T \ Ioo (0 : ℝ) T := compl_mem_ae_iff.mpr hnull
    filter_upwards [hae_nonpos, hcompl] with τ hτ hnot hτ_ioc
    by_cases hτ_ioo : τ ∈ Ioo (0 : ℝ) T
    · exact hτ hτ_ioo
    · exact False.elim (hnot ⟨hτ_ioc, hτ_ioo⟩)
  intro s hs t ht hst
  have hsub := weakSolution_truncGenMoment_sub_eq_integral hT hu hb hr hs ht
  have hsub_set : Ioc s t ⊆ Ioc (0 : ℝ) T := Ioc_subset_Ioc hs.1 ht.2
  have hint_nonpos : (∫ τ in s..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]
    exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset hsub_set hae_ioc)
  linarith

/-- **Proposition 4.4 (`\label{Monotonically decreasing property of the moment}`, extended-real)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is subadditive on $[0, \infty)$ and
$M^b(0) < \infty$, then $M^b(t) \le M^b(s) \le M^b(0)$ for all $0 \le s \le t \le T$. -/
theorem genMomentENNReal_antitoneOn_of_subadditiveOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : SubadditiveOn b (Ici (0 : ℝ))) :
    AntitoneOn (genMomentENNReal u b) (Icc (0 : ℝ) T) := by
  have hu_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t :=
    fun _ ht ↦ weakSolution_nonneg_at hT hu ht
  have h_tendsto : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun r ↦ ENNReal.ofReal (truncGenMoment u b r t)) atTop
        (nhds (genMomentENNReal u b t)) := by
    intro t ht
    refine tendsto_ofReal_truncGenMoment ?_ ?_
    · intro r hr
      obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hb.mono (Icc_subset_Ici_self : Icc (0 : ℝ) r ⊆ Ici 0))
      have hb_meas : AEStronglyMeasurable b (volume.restrict (Ioc 0 r)) :=
        (hb.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioc
      refine (hu.u_locInt_t t ht r hr).bdd_mul (c := Mb) hb_meas ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      exact hMb x (Ioc_subset_Icc_self hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht] with x hx hux
      exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hux
  intro s hs t ht hst
  refine le_of_tendsto_of_tendsto (h_tendsto t ht) (h_tendsto s hs) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact ENNReal.ofReal_le_ofReal
    (truncGenMoment_antitoneOn_of_subadditiveOn hT hK hu hb hb_nonneg hb_sub hr hs ht hst)

/-- **Proposition 4.4 (`\label{Monotonically decreasing property of the moment}`, finiteness)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is subadditive on $[0, \infty)$ and
$M^b(0) < \infty$, then $M^b(t) < \infty$ for all $t \in [0, T]$. -/
theorem genMomentENNReal_lt_top_of_subadditiveOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : SubadditiveOn b (Ici (0 : ℝ)))
    (h0 : genMomentENNReal u b 0 < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T, genMomentENNReal u b t < ⊤ := by
  have hanti := genMomentENNReal_antitoneOn_of_subadditiveOn hT hK hu hb hb_nonneg hb_sub
  intro t ht
  exact lt_of_le_of_lt (hanti (left_mem_Icc.mpr hT.le) ht ht.1) h0

/-- **Proposition 4.4 (`\label{Monotonically decreasing property of the moment}`, real-valued)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is subadditive on $[0, \infty)$ and
$M^b(0) < \infty$, then $M^b(t) \le M^b(s) \le M^b(0)$ for all $0 \le s \le t \le T$. -/
theorem genMoment_antitoneOn_of_subadditiveOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : SubadditiveOn b (Ici (0 : ℝ)))
    (h0 : genMomentENNReal u b 0 < ⊤) :
    AntitoneOn (genMoment u b) (Icc (0 : ℝ) T) := by
  have hu_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t :=
    fun _ ht ↦ weakSolution_nonneg_at hT hu ht
  have hanti_enn := genMomentENNReal_antitoneOn_of_subadditiveOn hT hK hu hb hb_nonneg hb_sub
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have h_eq_toReal : ∀ t ∈ Icc (0 : ℝ) T, genMoment u b t = (genMomentENNReal u b t).toReal := by
    intro t ht
    have ht_lt_top : genMomentENNReal u b t < ⊤ :=
      lt_of_le_of_lt (hanti_enn h0_mem ht ht.1) h0
    have hmeas_b : AEMeasurable (fun x ↦ b x * u x t) (volume.restrict (Ioi (0 : ℝ))) := by
      have hb_meas : AEMeasurable b (volume.restrict (Ioi (0 : ℝ))) :=
        (hb.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
      exact hb_meas.mul (weakSolution_aestronglyMeasurable_slice hu ht).aemeasurable
    have hnn_b : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht] with x hx hux
      exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hux
    have hint_b : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)) :=
      (genMomentENNReal_lt_top_iff hmeas_b hnn_b).mp ht_lt_top
    exact genMoment_eq_toReal_genMomentENNReal hint_b hnn_b
  intro s hs t ht hst
  rw [h_eq_toReal t ht, h_eq_toReal s hs]
  have hs_ne_top : genMomentENNReal u b s ≠ ⊤ :=
    (lt_of_le_of_lt (hanti_enn h0_mem hs hs.1) h0).ne
  exact ENNReal.toReal_mono hs_ne_top (hanti_enn hs ht hst)

/-- **Proposition 4.4 (specialization to $M_0$ in $\overline{\mathbb{R}}_+$)**:
$M_0$ is antitone on $[0, T]$. -/
theorem momentENNReal_zero_antitoneOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u) :
    AntitoneOn (momentENNReal u 0) (Icc (0 : ℝ) T) := by
  have hfun : momentENNReal u 0 = genMomentENNReal u (fun _ ↦ 1) := by
    ext t
    exact momentENNReal_zero_order u t
  rw [hfun]
  exact genMomentENNReal_antitoneOn_of_subadditiveOn hT hK hu
    continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num)

/-- **Proposition 4.4 (specialization to $M_1$ in $\overline{\mathbb{R}}_+$)**:
$M_1$ is antitone on $[0, T]$. -/
theorem momentENNReal_one_antitoneOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u) :
    AntitoneOn (momentENNReal u 1) (Icc (0 : ℝ) T) := by
  have hfun : momentENNReal u 1 = genMomentENNReal u (fun x ↦ x) := by
    ext t
    exact momentENNReal_one_order u t
  rw [hfun]
  exact genMomentENNReal_antitoneOn_of_subadditiveOn hT hK hu
    continuousOn_id (fun _ hx ↦ hx) (fun _ _ _ _ ↦ le_rfl)

/-- **Proposition 4.4 (specialization to $M_0$)**:
If $M_0(0) < \infty$, then $M_0$ is antitone on $[0, T]$. -/
theorem moment_zero_antitoneOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (h0 : momentENNReal u 0 0 < ⊤) :
    AntitoneOn (moment u 0) (Icc (0 : ℝ) T) := by
  have hfun : moment u 0 = genMoment u (fun _ ↦ 1) := by
    ext t
    exact moment_zero_order u t
  rw [hfun]
  rw [momentENNReal_zero_order] at h0
  exact genMoment_antitoneOn_of_subadditiveOn hT hK hu
    continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num) h0

/-- **Proposition 4.4 (specialization to $M_1$)**:
If $M_1(0) < \infty$, then $M_1$ is antitone on $[0, T]$. -/
theorem moment_one_antitoneOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (h0 : momentENNReal u 1 0 < ⊤) :
    AntitoneOn (moment u 1) (Icc (0 : ℝ) T) := by
  have hfun : moment u 1 = genMoment u (fun x ↦ x) := by
    ext t
    exact moment_one_order u t
  rw [hfun]
  rw [momentENNReal_one_order] at h0
  exact genMoment_antitoneOn_of_subadditiveOn hT hK hu
    continuousOn_id (fun _ hx ↦ hx) (fun _ _ _ _ ↦ le_rfl) h0

end MonotonicityOfMoments

section ZeroMomentAsymptotics

/-- Equivalence between positivity of the tail infimum $\inf_{x, y \ge r} K(x, y) > 0$ and
existence of a uniform positive lower bound on $[r, \infty)^2$ for a nonnegative kernel. -/
theorem kernelTailInf_pos_iff {K : ℝ → ℝ → ℝ} (hK_nn : ∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ K x y)
    {r : ℝ} (hr : 0 ≤ r) :
    0 < sInf ((Function.uncurry K) '' (Ici r ×ˢ Ici r)) ↔
      ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ K x y := by
  let S : Set ℝ := (Function.uncurry K) '' (Ici r ×ˢ Ici r)
  have hS_ne : S.Nonempty := ⟨K r r, (r, r), ⟨le_rfl, le_rfl⟩, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hK_nn x (le_trans hr hx) y (le_trans hr hy)
  constructor
  · intro hpos
    refine ⟨sInf S, hpos, fun x hx y hy ↦ ?_⟩
    exact csInf_le hS_bdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro ⟨k₀, hk₀_pos, hk₀⟩
    refine lt_of_lt_of_le hk₀_pos (le_csInf hS_ne ?_)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hk₀ x hx y hy

/-- **Theorem 4.5 (`\label{M0inf}`)**:
Let $u$ be a global weak solution to the SCE on $\overline{\mathbb{R}}_+$.
If $\inf_{x, y \ge r} K(x, y) > 0$ for every $r > 0$, then $\lim_{t \to \infty} M_0(t) = 0$. -/
theorem tendsto_moment_zero_atTop_eq_zero {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hK : IsCoagulationKernel K) (hu : IsGlobalWeakSolution K u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hK_pos : ∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ K x y) :
    Tendsto (fun t ↦ moment u 0 t) atTop (nhds 0) := by
  have hu_nonneg : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t := fun t ht ↦
    weakSolution_nonneg_at (by linarith : 0 < t + 1) (hu (t + 1) (by linarith))
      ⟨ht, by linarith⟩
  have hu1 := hu 1 zero_lt_one
  have hM0_init_lt : momentENNReal u 0 0 < ⊤ := by
    rw [momentENNReal_zero_order]
    have ht_lim : Tendsto (fun r ↦ ENNReal.ofReal (truncGenMoment u (fun _ ↦ 1) r 0))
        atTop (nhds (genMomentENNReal u (fun _ ↦ 1) 0)) := by
      refine tendsto_ofReal_truncGenMoment ?_ ?_
      · intro r hr
        simpa using hu1.u_locInt_t 0 (left_mem_Icc.mpr zero_le_one) r hr
      · filter_upwards [hu_nonneg 0 le_rfl] with x hx
        simpa using hx
    have hbound : ∀ r ≥ 0, ENNReal.ofReal (truncGenMoment u (fun _ ↦ 1) r 0) ≤
        ∫⁻ x in Ioi (0 : ℝ), ‖(1 + x) * |u₀ x|‖ₑ := by
      intro r hr
      rw [weakSolution_truncGenMoment_zero_time zero_lt_one hu1 continuousOn_const hr,
        intervalIntegral.integral_of_le hr]
      simp only [one_mul]
      refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm u₀).trans ?_)
      refine (lintegral_mono_set Ioc_subset_Ioi_self).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nonneg] with x hx hx0
      have hx1 : 0 ≤ 1 + x := by linarith [show 0 < x from hx]
      simp only [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hx1, abs_of_nonneg hx0]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [show 0 < x from hx])
    have hle : genMomentENNReal u (fun _ ↦ 1) 0 ≤
        ∫⁻ x in Ioi (0 : ℝ), ‖(1 + x) * |u₀ x|‖ₑ := by
      refine le_of_tendsto ht_lim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact hbound r hr
    exact lt_of_le_of_lt hle hu₀_inL1.2.2
  have hM0_nonneg : ∀ t ≥ 0, 0 ≤ moment u 0 t := by
    intro t ht
    rw [moment_zero_order, genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nonneg t ht] with x hx
    simpa using hx
  have hM0_anti : AntitoneOn (moment u 0) (Ici (0 : ℝ)) := by
    intro s hs t ht hst
    have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
    refine moment_zero_antitoneOn hT hK (hu (t + 1) hT) hM0_init_lt ?_ ?_ hst
    · exact ⟨hs, by linarith⟩
    · exact ⟨ht, by linarith⟩
  have hm0_anti : ∀ r ≥ 0, AntitoneOn (truncMoment u 0 r) (Ici (0 : ℝ)) := by
    intro r hr s hs t ht hst
    have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
    have hfun : truncMoment u 0 r = truncGenMoment u (fun _ ↦ 1) r := by
      ext τ
      exact truncMoment_zero_order u r τ
    rw [hfun]
    refine truncGenMoment_antitoneOn_of_subadditiveOn hT hK (hu (t + 1) hT)
      continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num) hr ?_ ?_ hst
    · exact ⟨hs, by linarith⟩
    · exact ⟨ht, by linarith⟩
  have hM0_int_t : ∀ t ≥ 0, IntegrableOn (fun x ↦ u x t) (Ioi (0 : ℝ)) := by
    intro t ht
    have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
    have ht_lt : momentENNReal u 0 t < ⊤ := by
      have hanti_enn := momentENNReal_zero_antitoneOn hT hK (hu (t + 1) hT)
      exact lt_of_le_of_lt (hanti_enn ⟨le_rfl, hT.le⟩ ⟨ht, by linarith⟩ ht) hM0_init_lt
    rw [momentENNReal_zero_order, genMomentENNReal_lt_top_iff] at ht_lt
    · simpa using ht_lt
    · simpa using (weakSolution_aestronglyMeasurable_slice (hu (t + 1) hT)
        ⟨ht, by linarith⟩).aemeasurable
    · filter_upwards [hu_nonneg t ht] with x hx
      simpa using hx
  have hm0_le_M0 : ∀ r ≥ 0, ∀ t ≥ 0, truncMoment u 0 r t ≤ moment u 0 t := by
    intro r hr t ht
    rw [truncMoment_zero_order, truncGenMoment_eq_setIntegral hr,
      moment_zero_order, genMoment_def]
    simp only [one_mul]
    refine setIntegral_mono_set (hM0_int_t t ht) (hu_nonneg t ht)
      Ioc_subset_Ioi_self.eventuallySubset
  have hm0_nonneg : ∀ r ≥ 0, ∀ t ≥ 0, 0 ≤ truncMoment u 0 r t := by
    intro r hr t ht
    rw [truncMoment_zero_order]
    refine truncGenMoment_nonneg hr (fun _ _ ↦ zero_le_one) ?_
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hu_nonneg t ht)
  let S : Set ℝ := (fun t ↦ moment u 0 t) '' Ici (0 : ℝ)
  have hS_ne : S.Nonempty := ⟨moment u 0 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hM0_nonneg t ht⟩
  let L : ℝ := sInf S
  have hL_nonneg : 0 ≤ L := le_csInf hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact hM0_nonneg t ht)
  have hL_le : ∀ t ≥ 0, L ≤ moment u 0 t := fun t ht ↦ csInf_le hS_bdd ⟨t, ht, rfl⟩
  have hL_tendsto : Tendsto (fun t ↦ moment u 0 t) atTop (nhds L) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact lt_of_lt_of_le ha (hL_le t ht)
    · intro b hb
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_lt⟩ := exists_lt_of_csInf_lt hS_ne hb
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact lt_of_le_of_lt (hM0_anti ht₀ (le_trans ht₀ ht) ht) ht₀_lt
  by_cases hL_zero : L = 0
  · rwa [hL_zero] at hL_tendsto
  exfalso
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_zero)
  let ε : ℝ := L / 2
  have hε_pos : 0 < ε := by positivity
  have hu0_ioc1 : IntegrableOn (fun x ↦ u x 0) (Ioc 0 1) :=
    hu1.u_locInt_t 0 (left_mem_Icc.mpr zero_le_one) 1 zero_le_one
  have hm0_tendsto_zero :
      Tendsto (fun n : ℕ ↦ truncMoment u 0 (1 / ((n : ℝ) + 1)) 0) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ truncMoment u 0 (1 / ((n : ℝ) + 1)) 0) =
        fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1,
          (Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun y ↦ u y 0) x := by
      ext n
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [truncMoment_zero_order, truncGenMoment_eq_setIntegral hn_pos.le,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right hn_le1)]
      simp only [one_mul]
    have hlim0 : Tendsto
        (fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1,
          (Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun y ↦ u y 0) x)
        atTop (nhds (∫ _ in Ioc (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x 0‖) ?_ hu0_ioc1.norm ?_ ?_
      · intro n
        exact hu0_ioc1.aestronglyMeasurable.indicator measurableSet_Ioc
      · intro n
        refine ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hn_cast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h1x : 1 / x < (n : ℝ) + 1 := by linarith
        have hlt_x : 1 / ((n : ℝ) + 1) < x := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ hx.1).mp h1x
          linarith
        have hnot_mem : x ∉ Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h ↦ not_lt.mpr h.2 hlt_x
        exact indicator_of_notMem hnot_mem _
    rw [heq]
    simpa using hlim0
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp hm0_tendsto_zero).2 ε hε_pos).exists
  let r₀ : ℝ := 1 / ((N₀ : ℝ) + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hm0_r₀_init : truncMoment u 0 r₀ 0 ≤ ε := hN₀.le
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := hK_pos r₀ hr₀_pos
  have hgap : ∀ s ≥ 0, ε ≤ moment u 0 s - truncMoment u 0 r₀ s := by
    intro s hs
    have h1 : 2 * ε ≤ moment u 0 s := by
      dsimp only [ε]
      linarith [hL_le s hs]
    have h2 : truncMoment u 0 r₀ s ≤ ε :=
      (hm0_anti r₀ hr₀_pos.le le_rfl hs hs).trans hm0_r₀_init
    linarith
  let t_star : ℝ := max 1 (2 * moment u 0 0 / (k₀ * ε ^ 2) + 1)
  have ht_pos : 0 < t_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT : 0 < t_star + 1 := by linarith
  let b1 : ℝ → ℝ := fun _ ↦ 1
  have hb1 : ContinuousOn b1 (Ici (0 : ℝ)) := continuousOn_const
  have h_integral_bound : ∀ r > r₀,
      (k₀ / 2) * ∫ τ in Ioc 0 t_star, (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2 ≤
        truncMoment u 0 r 0 - truncMoment u 0 r t_star := by
    intro r hr_gt
    have hr_pos : 0 < r := lt_trans hr₀_pos hr_gt
    have hderiv1 := weakSolution_truncGenMoment_hasDerivAt hT (hu (t_star + 1) hT)
      hb1 hr_pos.le
    have hderiv2 := truncGenMoment_hasDerivAt_eq hT hK (hu (t_star + 1) hT) hb1 hr_pos.le
    have hint_r := weakSolution_coagOp_integrable_at_ae (r := r) hK (hu (t_star + 1) hT) hb1
    have hae_ioo :
        ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) (t_star + 1)),
          (k₀ / 2) * (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2 ≤
            -(∫ x in (0 : ℝ)..r, (1 : ℝ) * coagOp K u x τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv1, hderiv2, hint_r]
        with τ hτ_mem hd1 hd2 ⟨hnn, _, hker_r, _, _, _⟩
      have heq_deriv := hd1.unique hd2
      rw [heq_deriv]
      have htail_nn :
          0 ≤ ∫ x in (0 : ℝ)..r, (1 : ℝ) * u x τ * ∫ y in Ioi (r - x), K x y * u y τ := by
        rw [intervalIntegral.integral_of_le hr_pos.le]
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn] with x hx hux
        have hinner_nn : 0 ≤ ∫ y in Ioi (r - x), K x y * u y τ := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)) hnn]
            with y hy huy
          have hy0 : 0 ≤ y := le_trans (sub_nonneg.mpr hx.2) (mem_Ioi.mp hy).le
          exact mul_nonneg (hK.nonneg x hx.1.le y hy0) huy
        exact mul_nonneg (by linarith) hinner_nn
      have hhalf_step :
          (1 / 2 : ℝ) *
            ((∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x), K x y * u x τ * u y τ) +
              (∫ x in (0 : ℝ)..r, u x τ * ∫ y in Ioi (r - x), K x y * u y τ)) ≤
          -((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
              ((1 : ℝ) - 1 - 1) * K x y * u x τ * u y τ) -
            ∫ x in (0 : ℝ)..r, (1 : ℝ) * u x τ * ∫ y in Ioi (r - x), K x y * u y τ) := by
        have htri_neg :
            (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
              ((1 : ℝ) - 1 - 1) * K x y * u x τ * u y τ) =
            -(∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x), K x y * u x τ * u y τ) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          ring
        rw [htri_neg]
        simp only [one_mul] at htail_nn ⊢
        linarith
      have hunion_r :
          (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x), K x y * u x τ * u y τ) +
            (∫ x in (0 : ℝ)..r, u x τ * ∫ y in Ioi (r - x), K x y * u y τ) =
          ∫ x in Ioc 0 r, ∫ y in Ioi (0 : ℝ), K x y * u x τ * u y τ := by
        rw [intervalIntegral.integral_of_le hr_pos.le, intervalIntegral.integral_of_le hr_pos.le]
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hker_r
        let Sr : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ r}
        have hSr_meas : MeasurableSet Sr :=
          measurableSet_le (measurable_fst.add measurable_snd) measurable_const
        have hint_1 : IntegrableOn
            (fun x ↦ ∫ y in Ioc 0 (r - x), K x y * u x τ * u y τ) (Ioc 0 r) := by
          refine IntegrableOn.congr_fun
            (Integrable.integral_prod_left (hker_r.indicator hSr_meas)) ?_ measurableSet_Ioc
          intro x hx
          dsimp only
          have hsub : Ioc 0 (r - x) ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
          rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          simp only [Sr, indicator_apply, mem_ofPred_eq, mem_Ioc, mem_Ioi.mp hy, true_and]
          by_cases hxy : x + y ≤ r
          · simp [hxy, (show y ≤ r - x by linarith)]
          · simp [hxy, (show ¬(y ≤ r - x) by linarith)]
        have hint_2 : IntegrableOn
            (fun x ↦ u x τ * ∫ y in Ioi (r - x), K x y * u y τ) (Ioc 0 r) := by
          refine IntegrableOn.congr_fun
            (Integrable.integral_prod_left (hker_r.indicator hSr_meas.compl))
            ?_ measurableSet_Ioc
          intro x hx
          dsimp only
          have hsub : Ioi (r - x) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (sub_nonneg.mpr hx.2)
          rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioi,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          simp only [Sr, indicator_apply, mem_compl_iff, mem_ofPred_eq, mem_Ioi]
          by_cases hxy : x + y ≤ r
          · have : ¬(r - x < y) := by linarith
            simp [hxy, this]
          · have : r - x < y := by linarith [not_le.mp hxy]
            simp only [hxy, not_false_eq_true, ↓reduceIte, this]
            ring
        have heq_1 : (∫ x in Ioc 0 r, ∫ y in (0 : ℝ)..(r - x), K x y * u x τ * u y τ) =
            ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), K x y * u x τ * u y τ :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
            intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)
        rw [heq_1, ← integral_add hint_1 hint_2]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          Integrable.prod_right_ae hker_r] with x hx hint_y
        rw [← integral_const_mul]
        have hcomm : (∫ y in Ioi (r - x), u x τ * (K x y * u y τ)) =
            ∫ y in Ioi (r - x), K x y * u x τ * u y τ :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
        have hunion_in := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (IntegrableOn.mono_set hint_y Ioc_subset_Ioi_self)
          (IntegrableOn.mono_set hint_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)))
        rw [Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2)] at hunion_in
        rw [hcomm, ← hunion_in]
      have hsub_r₀_ioi : Ioc r₀ r ⊆ Ioi (0 : ℝ) :=
        Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hr₀_pos.le)
      have hsub_r₀_ioc : Ioc r₀ r ⊆ Ioc 0 r := Ioc_subset_Ioc_left hr₀_pos.le
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hker_r
      have hker_r₀_r : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 τ * u p.2 τ)
          ((volume.restrict (Ioc r₀ r)).prod (volume.restrict (Ioc r₀ r))) :=
        hker_r.mono_measure (Measure.prod_mono
          (Measure.restrict_mono hsub_r₀_ioc le_rfl) (Measure.restrict_mono hsub_r₀_ioi le_rfl))
      have h_restrict_y :
          (∫ x in Ioc 0 r, ∫ y in Ioc r₀ r, K x y * u x τ * u y τ) ≤
            ∫ x in Ioc 0 r, ∫ y in Ioi (0 : ℝ), K x y * u x τ * u y τ := by
        have hint_lhs : IntegrableOn
            (fun x ↦ ∫ y in Ioc r₀ r, K x y * u x τ * u y τ) (Ioc 0 r) :=
          Integrable.integral_prod_left (hker_r.mono_measure
            (Measure.prod_mono le_rfl (Measure.restrict_mono hsub_r₀_ioi le_rfl)))
        refine integral_mono_ae hint_lhs (Integrable.integral_prod_left hker_r) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn,
          Integrable.prod_right_ae hker_r] with x hx hux hint_y
        have hy_nn : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ K x y * u x τ * u y τ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with y hy huy
          exact mul_nonneg (mul_nonneg (hK.nonneg x hx.1.le y hy.le) hux) huy
        exact setIntegral_mono_set hint_y hy_nn hsub_r₀_ioi.eventuallySubset
      have h_restrict_x :
          (∫ x in Ioc r₀ r, ∫ y in Ioc r₀ r, K x y * u x τ * u y τ) ≤
            ∫ x in Ioc 0 r, ∫ y in Ioc r₀ r, K x y * u x τ * u y τ := by
        have hint_outer : IntegrableOn
            (fun x ↦ ∫ y in Ioc r₀ r, K x y * u x τ * u y τ) (Ioc 0 r) :=
          Integrable.integral_prod_left (hker_r.mono_measure
            (Measure.prod_mono le_rfl (Measure.restrict_mono hsub_r₀_ioi le_rfl)))
        have hx_nn : ∀ᵐ x ∂volume.restrict (Ioc 0 r),
            0 ≤ ∫ y in Ioc r₀ r, K x y * u x τ * u y τ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn] with x hx hux
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset hsub_r₀_ioi hnn] with y hy huy
          exact mul_nonneg (mul_nonneg (hK.nonneg x hx.1.le y (by linarith [hy.1])) hux) huy
        exact setIntegral_mono_set hint_outer hx_nn hsub_r₀_ioc.eventuallySubset
      have h_lower_k0 :
          k₀ * (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2 ≤
            ∫ x in Ioc r₀ r, ∫ y in Ioc r₀ r, K x y * u x τ * u y τ := by
        have hu_int_r : IntegrableOn (fun x ↦ u x τ) (Ioc 0 r) :=
          (hu (t_star + 1) hT).u_locInt_t τ (Ioo_subset_Icc_self hτ_mem) r hr_pos.le
        have hu_int_sub : IntegrableOn (fun x ↦ u x τ) (Ioc r₀ r) :=
          hu_int_r.mono_set hsub_r₀_ioc
        have hdiff_eq :
            (∫ x in Ioc r₀ r, u x τ) = truncMoment u 0 r τ - truncMoment u 0 r₀ τ := by
          rw [truncMoment_zero_order, truncGenMoment_eq_setIntegral hr_pos.le,
            truncMoment_zero_order, truncGenMoment_eq_setIntegral hr₀_pos.le]
          simp only [one_mul]
          have hunion_r₀ : Ioc 0 r = Ioc 0 r₀ ∪ Ioc r₀ r :=
            (Ioc_union_Ioc_eq_Ioc hr₀_pos.le hr_gt.le).symm
          rw [hunion_r₀, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hu_int_r.mono_set (Ioc_subset_Ioc_right hr_gt.le)) hu_int_sub, add_sub_cancel_left]
        have hprod_u : (∫ x in Ioc r₀ r, ∫ y in Ioc r₀ r, k₀ * (u x τ * u y τ)) =
            k₀ * (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2 := by
          simp_rw [integral_const_mul, integral_mul_const]
          rw [hdiff_eq]
          ring
        rw [← hprod_u]
        have hint_lhs : IntegrableOn
            (fun x ↦ ∫ y in Ioc r₀ r, k₀ * (u x τ * u y τ)) (Ioc r₀ r) :=
          IntegrableOn.congr_fun ((hu_int_sub.mul_const _).const_mul k₀)
            (fun x _ ↦ by rw [integral_const_mul, integral_const_mul]) measurableSet_Ioc
        refine integral_mono_ae hint_lhs (Integrable.integral_prod_left hker_r₀_r) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset hsub_r₀_ioi hnn,
          Integrable.prod_right_ae hker_r₀_r] with x hx hux hint_y
        refine integral_mono_ae ((hu_int_sub.const_mul (u x τ)).const_mul k₀) hint_y ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset hsub_r₀_ioi hnn] with y hy huy
        have hK_ge : k₀ ≤ K x y := hk₀ x hx.1.le y hy.1.le
        have hu_nn : 0 ≤ u x τ * u y τ := mul_nonneg hux huy
        nlinarith
      linarith
    have hae_ioc :
        ∀ᵐ τ ∂volume.restrict (Ioc 0 t_star),
          (k₀ / 2) * (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2 ≤
            -(∫ x in (0 : ℝ)..r, (1 : ℝ) * coagOp K u x τ) := by
      have hsub_ioo : Ioc 0 t_star ⊆ Ioo (0 : ℝ) (t_star + 1) := by
        intro τ hτ
        exact ⟨hτ.1, by linarith [hτ.2]⟩
      exact ae_restrict_of_ae_restrict_of_subset hsub_ioo hae_ioo
    have hsub := weakSolution_truncGenMoment_sub_eq_integral hT (hu (t_star + 1) hT)
      hb1 hr_pos.le (left_mem_Icc.mpr hT.le) ⟨ht_pos.le, by linarith⟩
    have hint_sq : IntegrableOn
        (fun τ ↦ (k₀ / 2) * (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2) (Ioc 0 t_star) := by
      have hcont_r := weakSolution_truncGenMoment_continuousOn hT (hu (t_star + 1) hT)
        hb1 hr_pos.le
      have hcont_r₀ := weakSolution_truncGenMoment_continuousOn hT (hu (t_star + 1) hT)
        hb1 hr₀_pos.le
      have hsub_icc : Ioc 0 t_star ⊆ Icc (0 : ℝ) (t_star + 1) := fun τ hτ ↦
        ⟨hτ.1.le, by linarith [hτ.2]⟩
      have hcont_diff : ContinuousOn
          (fun τ ↦ (k₀ / 2) * (truncMoment u 0 r τ - truncMoment u 0 r₀ τ) ^ 2)
          (Icc (0 : ℝ) (t_star + 1)) :=
        continuousOn_const.mul ((hcont_r.sub hcont_r₀).pow 2)
      exact (hcont_diff.integrableOn_Icc).mono_set hsub_icc
    have hint_coag : IntegrableOn
        (fun τ ↦ -(∫ x in (0 : ℝ)..r, (1 : ℝ) * coagOp K u x τ)) (Ioc 0 t_star) := by
      have hprod := weakSolution_truncGenMoment_integrable_prod
        (hu (t_star + 1) hT) hb1 (r := r)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
      have h_all : IntegrableOn
          (fun τ ↦ ∫ x in (0 : ℝ)..r, (1 : ℝ) * coagOp K u x τ) (Ioc 0 (t_star + 1)) := by
        refine IntegrableOn.congr_fun (Integrable.integral_prod_right hprod)
          ?_ measurableSet_Ioc
        intro τ _
        dsimp only
        rw [intervalIntegral.integral_of_le hr_pos.le]
      exact (h_all.mono_set (Ioc_subset_Ioc_right (by linarith))).neg
    have hsub' : truncGenMoment u b1 r t_star - truncGenMoment u b1 r 0 =
        ∫ τ in Ioc 0 t_star, ∫ x in (0 : ℝ)..r, (1 : ℝ) * coagOp K u x τ := by
      rw [← intervalIntegral.integral_of_le ht_pos.le]
      exact hsub
    have hmono := integral_mono_ae hint_sq hint_coag hae_ioc
    rw [integral_const_mul, integral_neg, ← hsub'] at hmono
    have htm_r : ∀ s : ℝ, truncMoment u 0 r s = truncGenMoment u b1 r s :=
      fun s ↦ truncMoment_zero_order u r s
    rw [htm_r t_star, htm_r 0]
    linarith
  let r_seq : ℕ → ℝ := fun n ↦ r₀ + (n : ℝ) + 1
  have hr_seq_gt : ∀ n : ℕ, r₀ < r_seq n := fun n ↦ by
    dsimp only [r_seq]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_seq_tendsto : Tendsto r_seq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ by dsimp only [r_seq]; linarith) tendsto_natCast_atTop_atTop
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦ truncMoment u 0 (r_seq n) 0 - truncMoment u 0 (r_seq n) t_star)
        atTop (nhds (moment u 0 0 - moment u 0 t_star)) :=
    ((tendsto_truncMoment (by simpa using hM0_int_t 0 le_rfl)
      (by simpa using hu_nonneg 0 le_rfl)).comp hr_seq_tendsto).sub
      ((tendsto_truncMoment (by simpa using hM0_int_t t_star ht_pos.le)
        (by simpa using hu_nonneg t_star ht_pos.le)).comp hr_seq_tendsto)
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ (k₀ / 2) *
        ∫ τ in Ioc 0 t_star, (truncMoment u 0 (r_seq n) τ - truncMoment u 0 r₀ τ) ^ 2)
      atTop (nhds ((k₀ / 2) *
        ∫ τ in Ioc 0 t_star, (moment u 0 τ - truncMoment u 0 r₀ τ) ^ 2)) := by
    refine Tendsto.const_mul (k₀ / 2) ?_
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (moment u 0 0) ^ 2) ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hr : 0 ≤ r_seq n := (lt_trans hr₀_pos (hr_seq_gt n)).le
      have hcont_r := weakSolution_truncGenMoment_continuousOn hT (hu (t_star + 1) hT)
        hb1 hr
      have hcont_r₀ := weakSolution_truncGenMoment_continuousOn hT (hu (t_star + 1) hT)
        hb1 hr₀_pos.le
      have hfun_r : truncMoment u 0 (r_seq n) = truncGenMoment u b1 (r_seq n) := by
        ext τ
        exact truncMoment_zero_order u (r_seq n) τ
      have hfun_r₀ : truncMoment u 0 r₀ = truncGenMoment u b1 r₀ := by
        ext τ
        exact truncMoment_zero_order u r₀ τ
      rw [hfun_r, hfun_r₀]
      have hsub_icc : Ioc 0 t_star ⊆ Icc (0 : ℝ) (t_star + 1) := fun τ hτ ↦
        ⟨hτ.1.le, by linarith [hτ.2]⟩
      exact (((hcont_r.sub hcont_r₀).pow 2).mono hsub_icc).aestronglyMeasurable
        measurableSet_Ioc
    · intro n
      have hr : 0 ≤ r_seq n := (lt_trans hr₀_pos (hr_seq_gt n)).le
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      have hm_r₀_nn : 0 ≤ truncMoment u 0 r₀ τ := hm0_nonneg r₀ hr₀_pos.le τ hτ.1.le
      have hm_r₀_le : truncMoment u 0 r₀ τ ≤ moment u 0 0 :=
        (hm0_le_M0 r₀ hr₀_pos.le τ hτ.1.le).trans (hM0_anti le_rfl hτ.1.le hτ.1.le)
      have hm_r_nn : 0 ≤ truncMoment u 0 (r_seq n) τ := hm0_nonneg (r_seq n) hr τ hτ.1.le
      have hm_r_le : truncMoment u 0 (r_seq n) τ ≤ moment u 0 0 :=
        (hm0_le_M0 (r_seq n) hr τ hτ.1.le).trans (hM0_anti le_rfl hτ.1.le hτ.1.le)
      have habs : |truncMoment u 0 (r_seq n) τ - truncMoment u 0 r₀ τ| ≤ moment u 0 0 := by
        rw [abs_le]
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      have ht_r := (tendsto_truncMoment (u := u) (k := 0) (t := τ)
        (by simpa using hM0_int_t τ hτ.1.le)
        (by simpa using hu_nonneg τ hτ.1.le)).comp hr_seq_tendsto
      exact (ht_r.sub tendsto_const_nhds).pow 2
  have h_final_ineq :
      (k₀ / 2) * ∫ τ in Ioc 0 t_star, (moment u 0 τ - truncMoment u 0 r₀ τ) ^ 2 ≤
        moment u 0 0 - moment u 0 t_star := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards with n
    exact h_integral_bound (r_seq n) (hr_seq_gt n)
  have h_eps_int :
      (k₀ / 2) * (ε ^ 2 * t_star) ≤
        (k₀ / 2) * ∫ τ in Ioc 0 t_star, (moment u 0 τ - truncMoment u 0 r₀ τ) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hconst_int :
        (∫ _ in Ioc 0 t_star, ε ^ 2) = ε ^ 2 * t_star := by
      simp [sub_zero, max_eq_left ht_pos.le, mul_comm]
    rw [← hconst_int]
    refine integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · have hcont_r₀ := weakSolution_truncGenMoment_continuousOn hT (hu (t_star + 1) hT)
        hb1 hr₀_pos.le
      have hfun_r₀ : truncMoment u 0 r₀ = truncGenMoment u b1 r₀ := by
        ext τ
        exact truncMoment_zero_order u r₀ τ
      have hsub_icc : Ioc 0 t_star ⊆ Icc (0 : ℝ) (t_star + 1) := fun τ hτ ↦
        ⟨hτ.1.le, by linarith [hτ.2]⟩
      have hint_r₀ : IntegrableOn (fun τ ↦ truncMoment u 0 r₀ τ) (Ioc 0 t_star) := by
        rw [hfun_r₀]
        exact (hcont_r₀.integrableOn_Icc).mono_set hsub_icc
      have hint_M₀ : IntegrableOn (fun τ ↦ moment u 0 τ) (Ioc 0 t_star) :=
        ((hM0_anti.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hdom : IntegrableOn (fun _ : ℝ ↦ (moment u 0 0) ^ 2) (Ioc 0 t_star) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hdom.mono' ((hint_M₀.sub hint_r₀).aestronglyMeasurable.pow 2) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      have h1 := hgap τ hτ.1.le
      have h2 : moment u 0 τ - truncMoment u 0 r₀ τ ≤ moment u 0 0 := by
        linarith [hM0_anti le_rfl hτ.1.le hτ.1.le, hm0_nonneg r₀ hr₀_pos.le τ hτ.1.le]
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (by linarith) h2 2
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      exact pow_le_pow_left₀ hε_pos.le (hgap τ hτ.1.le) 2
  have h_pos_denom : 0 < k₀ * ε ^ 2 := by positivity
  have ht_ge : 2 * moment u 0 0 / (k₀ * ε ^ 2) + 1 ≤ t_star := le_max_right _ _
  have hmul_gt : 2 * moment u 0 0 < (k₀ * ε ^ 2) * t_star := by
    have hlt : 2 * moment u 0 0 / (k₀ * ε ^ 2) < t_star := by linarith
    have h1 := (div_lt_iff₀ h_pos_denom).mp hlt
    linarith
  linarith [hM0_nonneg t_star ht_pos.le]

/-- **Theorem 4.5 (`\label{M0inf}`, infimum formulation)**:
Let $u$ be a global weak solution to the SCE on $\overline{\mathbb{R}}_+$.
If $\inf_{x, y \ge r} K(x, y) > 0$ for every $r > 0$, then $\lim_{t \to \infty} M_0(t) = 0$. -/
theorem tendsto_moment_zero_atTop_eq_zero_of_sInf {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hK : IsCoagulationKernel K) (hu : IsGlobalWeakSolution K u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hK_pos : ∀ r > 0, 0 < sInf ((Function.uncurry K) '' (Ici r ×ˢ Ici r))) :
    Tendsto (fun t ↦ moment u 0 t) atTop (nhds 0) :=
  tendsto_moment_zero_atTop_eq_zero hK hu hu₀_nonneg hu₀_inL1 fun r hr ↦
    (kernelTailInf_pos_iff hK.nonneg hr.le).mp (hK_pos r hr)

end ZeroMomentAsymptotics

end Papers.arxiv_2506_08017
