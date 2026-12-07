/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20330.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.MeasureTheory.Function.RieszRearrangement
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz

/-!
# Symmetrization Regularity, Radial Integration by Parts, and Bathtub Extremal

Formalization of Section 2 preliminary analytic lemmas (`Lemmas 2.1–2.3`) from Zaihui Gan,
Renjin Jiang, and Fanghua Lin, *Improved Berezin-Li-Yau inequality and Kröger inequality and
consequences* (`arXiv:2507.20330`).

## Main declarations

* `Papers.«arxiv-2507.20330».radialRearrangementProfile_lipschitzOnWith`,
  `Papers.«arxiv-2507.20330».radialRearrangementProfile_antitone`,
  `Papers.«arxiv-2507.20330».radialRearrangementProfile_ae_deriv_bounds`,
  `Papers.«arxiv-2507.20330».radialRearrangementProfile_eq_sub_integral_deriv`,
  `Papers.«arxiv-2507.20330».schwarzSymmetrization_grad_integral_rpow_le`,
  `Papers.«arxiv-2507.20330».schwarzSymmetrization_grad_eLpNorm_le`,
  `Papers.«arxiv-2507.20330».schwarzSymmetrization_lipschitzWith`: Lipschitz regularity,
  monotonicity, fundamental theorem of calculus, and Pólya–Szegő `W^{1,p}` gradient bounds for
  the Schwarz decreasing rearrangement (`Lemma 2.1`).
* `Papers.«arxiv-2507.20330».radial_integration_by_parts_bound`: Hardy–Littlewood rearrangement
  comparison, polar-coordinate reduction, and improper radial integration by parts (`Lemma 2.2`).
* `Papers.«arxiv-2507.20330».exists_unique_bathtub_shift`,
  `Papers.«arxiv-2507.20330».bathtub_integral_le`: existence and uniqueness of the symmetric level
  shift `t_0` and the sharp bathtub upper bound (`Lemma 2.3`).

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Lemma 2.1 (lines 465–515): `radialRearrangementProfile_lipschitzOnWith`,
  `radialRearrangementProfile_antitone`, `radialRearrangementProfile_ae_deriv_bounds`,
  `radialRearrangementProfile_eq_sub_integral_deriv`,
  `schwarzSymmetrization_grad_integral_rpow_le`, `schwarzSymmetrization_grad_eLpNorm_le`,
  `schwarzSymmetrization_lipschitzWith`.
* Lemma 2.2 (lines 518–580): `radial_integration_by_parts_bound`.
* Lemma 2.3 (lines 583–654): `exists_unique_bathtub_shift`,
  `bathtub_integral_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Gradient NNReal ENNReal InnerProductSpace Real Topology Interval

/-! ### Lemma 2.1: Regularity and Pólya–Szegő Bounds for Schwarz Symmetrization -/

private lemma nontrivial_euclideanSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  exact Module.nontrivial_of_finrank_pos hpos

/-- The radial decreasing rearrangement profile `\psi(r)` of a `K`-Lipschitz function on
`\mathbb{R}^n` (`n \ge 2`) is `K`-Lipschitz on `[0, \infty)`. -/
theorem radialRearrangementProfile_lipschitzOnWith {n : ℕ} (hn : 2 ≤ n)
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_lip : LipschitzWith K F) :
    LipschitzOnWith K (radialRearrangementProfile n F) (Ici 0) := by
  have := nontrivial_euclideanSpace_of_two_le hn
  exact TauCeti.lipschitzOnWith_schwarzRearrangementProfile_Ici volume hF_lip

/-- If `F` is bounded above on `\mathbb{R}^n`, its radial rearrangement profile `\psi` is
antitone on `\mathbb{R}`. -/
theorem radialRearrangementProfile_antitone {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hF_le : ∀ x, F x ≤ M) :
    Antitone (radialRearrangementProfile n F) := by
  have hess : essSup (fun x ↦ ENNReal.ofReal (F x)) volume ≠ ∞ := by
    refine ne_top_of_le_ne_top (@ENNReal.ofReal_ne_top M) ?_
    exact essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hF_le x))
  exact TauCeti.schwarzRearrangementProfile_antitone volume hess

/-- If `F` is bounded above on `\mathbb{R}^n`, its radial rearrangement profile `\psi` is
antitone on `[0, \infty)`. -/
theorem radialRearrangementProfile_antitoneOn {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hF_le : ∀ x, F x ≤ M) :
    AntitoneOn (radialRearrangementProfile n F) (Ici 0) :=
  (radialRearrangementProfile_antitone hF_le).antitoneOn (Ici 0)

/-- Pointwise upper bound `\psi(r) \le M` whenever `0 \le M` and `F(x) \le M` everywhere. -/
theorem radialRearrangementProfile_le_of_forall_le {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF_le : ∀ x, F x ≤ M)
    (r : ℝ) :
    radialRearrangementProfile n F r ≤ M := by
  rw [radialRearrangementProfile_def, TauCeti.schwarzRearrangementProfile_def]
  have hsup : (⨆ (t : ℝ≥0∞) (_ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) <
      volume {y | t < ENNReal.ofReal (F y)}), t) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun t ht ↦ ?_
    have hne : {y : EuclideanSpace ℝ (Fin n) | t < ENNReal.ofReal (F y)}.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at ht
    obtain ⟨y, hy⟩ := hne
    exact hy.le.trans (ENNReal.ofReal_le_ofReal (hF_le y))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq (ENNReal.toReal_ofReal hM)

/-- Upper bound `\psi(r) \le \sup_{x \in \mathbb{R}^n} F(x)` for nonnegative bounded `F`. -/
theorem radialRearrangementProfile_le_sSup {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_nn : ∀ x, 0 ≤ F x)
    {M : ℝ} (hF_le : ∀ x, F x ≤ M) (r : ℝ) :
    radialRearrangementProfile n F r ≤ sSup (range F) := by
  have hbdd : BddAbove (range F) := ⟨M, forall_mem_range.2 hF_le⟩
  have hS_nn : 0 ≤ sSup (range F) := (hF_nn 0).trans (le_csSup hbdd (mem_range_self 0))
  exact radialRearrangementProfile_le_of_forall_le hS_nn
    (fun x ↦ le_csSup hbdd (mem_range_self x)) r

/-- Almost everywhere (in fact, everywhere) on `(0, \infty)`, `0 \le -\psi'(r) \le K`. -/
theorem radialRearrangementProfile_ae_deriv_bounds {n : ℕ} (hn : 2 ≤ n)
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hF_le : ∀ x, F x ≤ M) (hF_lip : LipschitzWith K F) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ -deriv (radialRearrangementProfile n F) r ∧
        -deriv (radialRearrangementProfile n F) r ≤ K := by
  have hanti := radialRearrangementProfile_antitone hF_le
  have hlip := radialRearrangementProfile_lipschitzOnWith hn hF_lip
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_
  have hnonpos : deriv (radialRearrangementProfile n F) r ≤ 0 := hanti.deriv_nonpos
  have hnorm : ‖deriv (radialRearrangementProfile n F) r‖ ≤ K :=
    norm_deriv_le_of_lipschitzOn (Ici_mem_nhds hr) hlip
  rw [Real.norm_eq_abs, abs_le] at hnorm
  exact ⟨neg_nonneg.2 hnonpos, neg_le.2 hnorm.1⟩

/-- Fundamental theorem of calculus `\psi(b) - \psi(a) = \int_a^b \psi'(r)\,dr` for
`0 \le a \le b`. -/
theorem radialRearrangementProfile_eq_sub_integral_deriv {n : ℕ} (hn : 2 ≤ n)
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_lip : LipschitzWith K F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    radialRearrangementProfile n F b - radialRearrangementProfile n F a =
      ∫ r in a..b, deriv (radialRearrangementProfile n F) r := by
  have hlip := radialRearrangementProfile_lipschitzOnWith hn hF_lip
  have hsub : uIcc a b ⊆ Ici (0 : ℝ) := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)
  exact (hlip.mono hsub).absolutelyContinuousOnInterval.integral_deriv_eq_sub.symm

/-- The nonnegative radial derivative `-\psi'(r)` is integrable on `(0, \infty)`. -/
theorem integrableOn_neg_deriv_radialRearrangementProfile {n : ℕ} (hn : 2 ≤ n)
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hF_le : ∀ x, F x ≤ M) (hF_lip : LipschitzWith K F) :
    IntegrableOn (fun r ↦ -deriv (radialRearrangementProfile n F) r) (Ioi (0 : ℝ)) := by
  set ψ := radialRearrangementProfile n F
  have hanti := radialRearrangementProfile_antitone hF_le
  have hlip := radialRearrangementProfile_lipschitzOnWith hn hF_lip
  have hnonneg : ∀ r : ℝ, 0 ≤ -deriv ψ r := fun r ↦ neg_nonneg.2 hanti.deriv_nonpos
  have hmeas : Measurable (fun r ↦ -deriv ψ r) := (measurable_deriv ψ).neg
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hind_eq : (Ioi (0 : ℝ)).indicator (fun r ↦ ‖-deriv ψ r‖ₑ) =
      ⨆ k : ℕ, (Ioc (0 : ℝ) (k : ℝ)).indicator (fun r ↦ ‖-deriv ψ r‖ₑ) := by
    ext r
    rw [iSup_apply]
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr]
      refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ r)
      obtain ⟨k, hk⟩ := exists_nat_ge r
      have hmem : r ∈ Ioc (0 : ℝ) (k : ℝ) := ⟨hr, hk⟩
      exact le_iSup_of_le k (le_of_eq (indicator_of_mem hmem (fun r ↦ ‖-deriv ψ r‖ₑ)).symm)
    · rw [indicator_of_notMem hr]
      symm
      have h0 : ∀ k : ℕ, (Ioc (0 : ℝ) (k : ℝ)).indicator (fun r ↦ ‖-deriv ψ r‖ₑ) r = 0 :=
        fun k ↦ indicator_of_notMem (fun (h : r ∈ Ioc (0 : ℝ) (k : ℝ)) ↦ hr h.1) _
      simp_rw [h0]
      exact iSup_const
  have hsup : (∫⁻ r in Ioi (0 : ℝ), ‖-deriv ψ r‖ₑ) =
      ⨆ k : ℕ, ∫⁻ r in Ioc (0 : ℝ) (k : ℝ), ‖-deriv ψ r‖ₑ := by
    rw [← lintegral_indicator measurableSet_Ioi, hind_eq]
    simp_rw [iSup_apply]
    rw [lintegral_iSup (fun _ ↦ hmeas.eNorm.indicator measurableSet_Ioc)
        (fun _ _ hkl _ ↦ indicator_le_indicator_of_subset
          (Ioc_subset_Ioc_right (Nat.cast_le.2 hkl)) (fun _ ↦ bot_le) _)]
    simp_rw [lintegral_indicator measurableSet_Ioc]
  rw [HasFiniteIntegral, hsup]
  calc ⨆ k : ℕ, ∫⁻ r in Ioc (0 : ℝ) (k : ℝ), ‖-deriv ψ r‖ₑ
      ≤ ENNReal.ofReal (ψ 0) := iSup_le fun k ↦ by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsub : uIcc (0 : ℝ) (k : ℝ) ⊆ Ici (0 : ℝ) := by
          rw [uIcc_of_le hk0]
          exact Icc_subset_Ici_self
        have hac : AbsolutelyContinuousOnInterval ψ 0 (k : ℝ) :=
          (hlip.mono hsub).absolutelyContinuousOnInterval
        have hint_k : IntegrableOn (fun r ↦ -deriv ψ r) (Ioc (0 : ℝ) (k : ℝ)) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hk0]
          exact hac.intervalIntegrable_deriv.neg
        have hval : ∫ r in (0 : ℝ)..(k : ℝ), (-deriv ψ r) = ψ 0 - ψ (k : ℝ) := by
          rw [intervalIntegral.integral_neg, hac.integral_deriv_eq_sub, neg_sub]
        have hcongr_en : (∫⁻ r in Ioc (0 : ℝ) (k : ℝ), ‖-deriv ψ r‖ₑ) =
            ∫⁻ r in Ioc (0 : ℝ) (k : ℝ), ENNReal.ofReal (-deriv ψ r) :=
          setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg r)]
        rw [hcongr_en, ← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hnonneg),
          ← intervalIntegral.integral_of_le hk0, hval]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ (radialRearrangementProfile_nonneg n F _))
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Total variation bound `\int_0^\infty (-\psi'(r))\,dr \le \psi(0)`. -/
theorem integral_neg_deriv_radialRearrangementProfile_le {n : ℕ} (hn : 2 ≤ n)
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hF_le : ∀ x, F x ≤ M) (hF_lip : LipschitzWith K F) :
    ∫ r in Ioi (0 : ℝ), (-deriv (radialRearrangementProfile n F) r) ≤
      radialRearrangementProfile n F 0 := by
  set ψ := radialRearrangementProfile n F
  have hanti := radialRearrangementProfile_antitone hF_le
  have hnonneg : ∀ r : ℝ, 0 ≤ -deriv ψ r := fun r ↦ neg_nonneg.2 hanti.deriv_nonpos
  have hint := integrableOn_neg_deriv_radialRearrangementProfile hn hF_le hF_lip
  have htend : Tendsto (fun k : ℕ ↦ ∫ r in (0 : ℝ)..(k : ℝ), (-deriv ψ r)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), (-deriv ψ r))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_natCast_atTop_atTop
    simpa only [zero_add] using h1
  refine le_of_tendsto' htend fun k ↦ ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [intervalIntegral.integral_neg, ← radialRearrangementProfile_eq_sub_integral_deriv hn hF_lip
    le_rfl hk0, neg_sub]
  exact sub_le_self _ (radialRearrangementProfile_nonneg n F _)

/-- Pólya–Szegő `L^p` gradient integral inequality (`1 < p < \infty`) for nonnegative compactly
supported Lipschitz functions on `\mathbb{R}^n`. -/
theorem schwarzSymmetrization_grad_integral_rpow_le {n : ℕ}
    {p : ℝ} (hp : 1 < p) {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_lip : LipschitzWith K F) (hF_cpt : HasCompactSupport F) :
    ∫ x, ‖∇ (fun z ↦ (TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (F y)) z).toReal) x‖ ^ p ≤
      ∫ x, ‖∇ F x‖ ^ p :=
  TauCeti.integral_norm_gradient_toReal_schwarzRearrangement_rpow_le volume hp hF_nn hF_lip hF_cpt

/-- Pólya–Szegő `L^p` gradient seminorm inequality (`1 < p < \infty`). -/
theorem schwarzSymmetrization_grad_eLpNorm_le {n : ℕ}
    {p : ℝ} (hp : 1 < p) {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_lip : LipschitzWith K F) (hF_cpt : HasCompactSupport F) :
    eLpNorm (∇ (fun z ↦ (TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (F y)) z).toReal)) (ENNReal.ofReal p) volume ≤
      eLpNorm (∇ F) (ENNReal.ofReal p) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : ∀ g : EuclideanSpace ℝ (Fin 0) → ℝ, ∇ g = 0 := fun g ↦
      funext fun x ↦ Subsingleton.elim _ _
    simp_rw [h0, eLpNorm_zero, le_rfl]
  have hn_nt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      exact hn_pos
    exact Module.nontrivial_of_finrank_pos hfin
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  set Fstar := fun z ↦ (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) z).toReal
  have hFstar_lip : LipschitzWith K Fstar :=
    TauCeti.lipschitzWith_toReal_schwarzRearrangement volume hF_lip
  have hF_meas : AEStronglyMeasurable (∇ F) volume :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ F)).aestronglyMeasurable
  have hFstar_meas : AEStronglyMeasurable (∇ Fstar) volume :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ Fstar)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hFstar_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hF_meas,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hF_int : Integrable (fun x ↦ ‖∇ F x‖ ^ p) volume := by
    refine Integrable.mono' (g := fun x ↦ (tsupport F).indicator (fun _ ↦ (K : ℝ) ^ p) x) ?_
      (hF_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    · exact (integrableOn_const hF_cpt.isCompact.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport F).measurableSet
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      by_cases hx : x ∈ tsupport F
      · rw [indicator_of_mem hx]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
        rw [gradient, LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_lipschitz ℝ hF_lip
      · have hzero : ∇ F x = 0 := by
          have hev : F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
          rw [gradient, hev.fderiv_eq, fderiv_zero]; simp
        rw [indicator_of_notMem hx, hzero, norm_zero, Real.zero_rpow hp0.ne']
  have hFstar_int : Integrable (fun x ↦ ‖∇ Fstar x‖ ^ p) volume := by
    refine Integrable.mono' (g := fun x ↦ (closedBall (0 : EuclideanSpace ℝ (Fin n))
        (TauCeti.symmetrizedRadius volume (tsupport F))).indicator (fun _ ↦ (K : ℝ) ^ p) x) ?_
      (hFstar_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        isClosed_closedBall.measurableSet
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
          (TauCeti.symmetrizedRadius volume (tsupport F))
      · rw [indicator_of_mem hx]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
        rw [gradient, LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_lipschitz ℝ hFstar_lip
      · rw [indicator_of_notMem hx]
        have hgt : TauCeti.symmetrizedRadius volume (tsupport F) < ‖x‖ := by
          simpa only [mem_closedBall_zero_iff, not_le] using hx
        have hev : Fstar =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt] with y hy
          have hind_eq : (fun w ↦ ENNReal.ofReal (F w)) =
              (tsupport F).indicator (fun w ↦ ENNReal.ofReal (F w)) := by
            ext z; by_cases hz : z ∈ tsupport F <;> simp [hz, image_eq_zero_of_notMem_tsupport]
          have heq0 : TauCeti.schwarzRearrangementProfile volume
              (fun w ↦ ENNReal.ofReal (F w)) ‖y‖ = 0 := by
            rw [hind_eq]
            exact TauCeti.schwarzRearrangementProfile_eq_zero_of_symmetrizedRadius_le
              volume hF_cpt.isCompact.measure_lt_top.ne _ hy.le
          simpa only [Fstar, ← TauCeti.schwarzRearrangementProfile_norm, Pi.zero_apply] using heq0
        have hzero : ∇ Fstar x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_zero]; simp
        rw [hzero, norm_zero, Real.zero_rpow hp0.ne']
  have h1 : (∫⁻ x, ‖∇ Fstar x‖ₑ ^ p) = ENNReal.ofReal (∫ x, ‖∇ Fstar x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFstar_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le])
  have h2 : (∫⁻ x, ‖∇ F x‖ₑ ^ p) = ENNReal.ofReal (∫ x, ‖∇ F x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le])
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal
    (schwarzSymmetrization_grad_integral_rpow_le hp hF_nn hF_lip hF_cpt)

/-- Endpoint `p = \infty` Pólya–Szegő bound: the Schwarz decreasing rearrangement preserves the
Lipschitz constant `K`. -/
theorem schwarzSymmetrization_lipschitzWith {n : ℕ}
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_lip : LipschitzWith K F) :
    LipschitzWith K (fun z ↦ (TauCeti.schwarzRearrangement volume
      (fun y ↦ ENNReal.ofReal (F y)) z).toReal) :=
  TauCeti.lipschitzWith_toReal_schwarzRearrangement volume hF_lip

/-- Subtracting a finite constant commutes with `TauCeti.schwarzRearrangement`. -/
theorem schwarzRearrangement_sub_const {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    TauCeti.schwarzRearrangement volume (fun x ↦ f x - c) =
      fun x ↦ TauCeti.schwarzRearrangement volume f x - c := by
  ext x
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff]
  have hlt : ∀ u : ℝ≥0∞, t < u - c ↔ t + c < u := fun u ↦ by
    constructor
    · intro h
      have hcu : c < u := tsub_pos_iff_lt.mp (zero_le.trans_lt h)
      have hadd := (ENNReal.add_lt_add_iff_right hc).mpr h
      rwa [tsub_add_cancel_of_le hcu.le] at hadd
    · intro h
      have hcu : c ≤ u := le_add_self.trans h.le
      have hadd : t + c < (u - c) + c := by rwa [tsub_add_cancel_of_le hcu]
      exact (ENNReal.add_lt_add_iff_right hc).mp hadd
  simp_rw [hlt, ← TauCeti.lt_schwarzRearrangement_iff]

/-- Pointwise gradient formula for level-set truncation `y ↦ max (g y - ε) 0` of a continuous
function `g` on `\mathbb{R}^n`. -/
theorem gradient_max_sub_eq_ite {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ max (g y - ε) 0) x = if ε < g x then ∇ g x else 0 := by
  split_ifs with hgt
  · have hev : (fun y ↦ max (g y - ε) 0) =ᶠ[𝓝 x] fun y ↦ g y - ε := by
      filter_upwards [(isOpen_lt continuous_const hg_cont).mem_nhds hgt] with y hy
      exact max_eq_left (sub_nonneg.mpr hy.le)
    rw [gradient, gradient, hev.fderiv_eq, fderiv_sub_const]
  · have hmin : IsLocalMin (fun y ↦ max (g y - ε) 0) x := by
      have hx0 : max (g x - ε) 0 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))
      exact Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hx0]; exact le_max_right _ _
    rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma tendsto_integral_rpow_norm_of_bdd_compact {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    {K : ℝ} (hS_cpt : IsCompact S) (hG_meas : AEStronglyMeasurable G volume)
    (hG_le : ∀ x, ‖G x‖ ≤ K) (hG_zero : ∀ x, x ∉ S → G x = 0) :
    Tendsto (fun k : ℕ ↦ ∫ x, ‖G x‖ ^ (1 + 1 / ((k : ℝ) + 1))) atTop (𝓝 (∫ x, ‖G x‖)) := by
  let p_seq : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hp_tend : Tendsto p_seq atTop (𝓝 1) := by
    simpa [p_seq, one_div] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let B : ℝ := (max 1 K) ^ 2
  refine tendsto_integral_of_dominated_convergence (fun x ↦ S.indicator (fun _ ↦ B) x)
    (fun k ↦ (hG_meas.norm.aemeasurable.pow_const (p_seq k)).aestronglyMeasurable)
    ((integrableOn_const hS_cpt.measure_lt_top.ne).integrable_indicator
      hS_cpt.isClosed.measurableSet)
    (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · have hp1 : 1 ≤ p_seq k := by
      dsimp [p_seq]
      linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
    have hp2 : p_seq k ≤ 2 := by
      dsimp [p_seq]
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hle_max : ‖G x‖ ≤ max 1 K := (hG_le x).trans (le_max_right 1 K)
      calc ‖G x‖ ^ p_seq k
          ≤ (max 1 K) ^ p_seq k := Real.rpow_le_rpow (norm_nonneg _) hle_max (by linarith)
        _ ≤ (max 1 K) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 K) hp2
        _ = B := by rw [Real.rpow_two]
    · rw [indicator_of_notMem hx, hG_zero x hx, norm_zero, Real.zero_rpow (by linarith)]
  · rcases eq_or_lt_of_le (norm_nonneg (G x)) with hx0 | hx_pos
    · simp only [← hx0]
      exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ by
        dsimp [p_seq]
        rw [Real.zero_rpow (by positivity)])
    · simpa only [p_seq, Function.comp_def, Real.rpow_one] using
        ((Real.continuousAt_const_rpow hx_pos.ne').tendsto.comp hp_tend)

/-- Pólya–Szegő `L^p` gradient seminorm inequality for all `1 \le p < \infty` (including `p = 1`)
on nonnegative compactly supported Lipschitz functions on `\mathbb{R}^n`. -/
theorem schwarzSymmetrization_grad_eLpNorm_le_of_one_le {n : ℕ}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_lip : LipschitzWith K F) (hF_cpt : HasCompactSupport F) :
    eLpNorm (∇ (fun z ↦ (TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (F y)) z).toReal)) p volume ≤
      eLpNorm (∇ F) p volume := by
  rcases eq_or_lt_of_le hp1 with rfl | hgt1
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : ∀ g : EuclideanSpace ℝ (Fin 0) → ℝ, ∇ g = 0 := fun g ↦
        funext fun _ ↦ Subsingleton.elim _ _
      simp_rw [h0, eLpNorm_zero, le_rfl]
    have hn_nt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn_pos
      exact Module.nontrivial_of_finrank_pos hfin
    set Fstar :=
      fun z ↦ (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) z).toReal
    have hFstar_lip : LipschitzWith K Fstar := schwarzSymmetrization_lipschitzWith hF_lip
    have hF_meas : AEStronglyMeasurable (∇ F) volume :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ F)).aestronglyMeasurable
    have hFstar_meas : AEStronglyMeasurable (∇ Fstar) volume :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ Fstar)).aestronglyMeasurable
    have hF_bd : ∀ x, ‖∇ F x‖ ≤ K := fun x ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hF_lip
    have hFstar_bd : ∀ x, ‖∇ Fstar x‖ ≤ K := fun x ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hFstar_lip
    have hF_zero : ∀ x, x ∉ tsupport F → ∇ F x = 0 := fun x hx ↦ by
      have hev : F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      rw [gradient, hev.fderiv_eq, fderiv_zero]; simp
    let R_s : ℝ := TauCeti.symmetrizedRadius volume (tsupport F)
    have hFstar_zero : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_s → ∇ Fstar x = 0 := by
      intro x hx
      have hgt : R_s < ‖x‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hx
      have hev : Fstar =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        have hind_eq : (fun w ↦ ENNReal.ofReal (F w)) =
            (tsupport F).indicator (fun w ↦ ENNReal.ofReal (F w)) := by
          ext z; by_cases hz : z ∈ tsupport F <;> simp [hz, image_eq_zero_of_notMem_tsupport]
        have heq0 : TauCeti.schwarzRearrangementProfile volume
            (fun w ↦ ENNReal.ofReal (F w)) ‖y‖ = 0 := by
          rw [hind_eq]
          exact TauCeti.schwarzRearrangementProfile_eq_zero_of_symmetrizedRadius_le
            volume hF_cpt.isCompact.measure_lt_top.ne _ hy.le
        simpa only [Fstar, ← TauCeti.schwarzRearrangementProfile_norm, Pi.zero_apply] using heq0
      rw [gradient, hev.fderiv_eq, fderiv_zero]; simp
    have ht1 := tendsto_integral_rpow_norm_of_bdd_compact (isCompact_closedBall 0 R_s) hFstar_meas
      hFstar_bd hFstar_zero
    have ht2 := tendsto_integral_rpow_norm_of_bdd_compact hF_cpt.isCompact hF_meas hF_bd hF_zero
    have hint_le : ∫ x, ‖∇ Fstar x‖ ≤ ∫ x, ‖∇ F x‖ :=
      le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun k ↦
        schwarzSymmetrization_grad_integral_rpow_le
          (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
          hF_nn hF_lip hF_cpt)
    have hF_int : Integrable (fun x ↦ ‖∇ F x‖) volume := by
      refine Integrable.mono' (g := fun x ↦ (tsupport F).indicator (fun _ ↦ (K : ℝ)) x)
        ((integrableOn_const hF_cpt.isCompact.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport F).measurableSet) hF_meas.norm (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hx : x ∈ tsupport F
      · rw [indicator_of_mem hx]; exact hF_bd x
      · rw [indicator_of_notMem hx, hF_zero x hx, norm_zero]
    have hFstar_int : Integrable (fun x ↦ ‖∇ Fstar x‖) volume := by
      refine Integrable.mono' (g := fun x ↦ (closedBall 0 R_s).indicator (fun _ ↦ (K : ℝ)) x)
        ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
          isClosed_closedBall.measurableSet) hFstar_meas.norm (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_s
      · rw [indicator_of_mem hx]; exact hFstar_bd x
      · rw [indicator_of_notMem hx, hFstar_zero x hx, norm_zero]
    rw [eLpNorm_one_eq_lintegral_eNorm hFstar_meas, eLpNorm_one_eq_lintegral_eNorm hF_meas]
    have h1 : (∫⁻ x, ‖∇ Fstar x‖ₑ) = ENNReal.ofReal (∫ x, ‖∇ Fstar x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFstar_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [← ofReal_norm])
    have h2 : (∫⁻ x, ‖∇ F x‖ₑ) = ENNReal.ofReal (∫ x, ‖∇ F x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [← ofReal_norm])
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hint_le
  · have hq_gt1 : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono hptop hgt1
    rw [← ENNReal.ofReal_toReal hptop]
    exact schwarzSymmetrization_grad_eLpNorm_le hq_gt1 hF_nn hF_lip hF_cpt

/-! ### Lemma 2.2: Hardy–Littlewood Moment Bound and Radial Integration by Parts -/

/-- Hardy–Littlewood second-moment inequality
`\int_{\mathbb{R}^n} \|\xi\|^2 F^*(\xi)\,d\xi \le \int_{\mathbb{R}^n} \|\xi\|^2 F(\xi)\,d\xi`
via radial truncation `w_k(\xi) = \max(0, k^2 - \|\xi\|^2)`. -/
private lemma integrable_and_integral_norm_sq_mul_schwarzRearrangement_le {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_nn : ∀ x, 0 ≤ F x)
    (hF_int : Integrable F volume)
    (hF_sq_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * F ξ) volume) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ 2 *
        (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) ξ).toReal) volume ∧
      ∫ ξ, ‖ξ‖ ^ 2 *
          (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) ξ).toReal ≤
        ∫ ξ, ‖ξ‖ ^ 2 * F ξ := by
  have := nontrivial_euclideanSpace_of_two_le hn
  set fENN : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (F y)
  set Fstar : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ ↦ (TauCeti.schwarzRearrangement volume fENN ξ).toReal
  have hFstar_int : Integrable Fstar volume := hF_int.toReal_schwarzRearrangement
  have hFstar_nn : ∀ ξ, 0 ≤ Fstar ξ := fun _ ↦ ENNReal.toReal_nonneg
  have hFstar_ae_eq : ∀ᵐ ξ ∂volume, TauCeti.schwarzRearrangement volume fENN ξ =
      ENNReal.ofReal (Fstar ξ) := by
    filter_upwards [hF_int.ae_schwarzRearrangement_ofReal_ne_top] with ξ hne
    exact (ENNReal.ofReal_toReal hne).symm
  have hmass_eq : ∫ ξ, Fstar ξ = ∫ ξ, F ξ := by
    have hl : (∫⁻ ξ, TauCeti.schwarzRearrangement volume fENN ξ) = ∫⁻ ξ, fENN ξ :=
      TauCeti.lintegral_schwarzRearrangement (μ := volume) hF_int.aemeasurable.ennreal_ofReal
    have h1 : (∫⁻ ξ, TauCeti.schwarzRearrangement volume fENN ξ) =
        ENNReal.ofReal (∫ ξ, Fstar ξ) := by
      rw [lintegral_congr_ae hFstar_ae_eq,
        ← ofReal_integral_eq_lintegral_ofReal hFstar_int (ae_of_all _ hFstar_nn)]
    have h2 : (∫⁻ ξ, fENN ξ) = ENNReal.ofReal (∫ ξ, F ξ) :=
      (ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)).symm
    rw [h1, h2] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hFstar_nn) (integral_nonneg hF_nn)).1 hl
  have htrunc_le : ∀ k : ℕ,
      ∫ ξ, min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ ≤ ∫ ξ, ‖ξ‖ ^ 2 * F ξ := by
    intro k
    set w : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ max 0 ((k : ℝ) ^ 2 - ‖ξ‖ ^ 2)
    have hw_cont : Continuous w :=
      continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
    have hw_nn : ∀ ξ, 0 ≤ w ξ := fun _ ↦ le_max_left _ _
    have hw_le_k : ∀ ξ, w ξ ≤ (k : ℝ) ^ 2 := fun ξ ↦
      max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
    have hw_anti : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → w y ≤ w x := by
      intro x y hxy
      exact max_le_max_left 0 (sub_le_sub_left (sq_le_sq.2 (by
        rw [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]
        exact hxy)) _)
    have hw_rearr : TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (w z)) =
        fun z ↦ ENNReal.ofReal (w z) := by
      ext z
      exact MeasureTheory.schwarzRearrangement_eq_of_radial_antitone hw_cont hw_anti z
    have hhl := TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul
      (μ := volume) hw_cont.aemeasurable.ennreal_ofReal hF_int.aemeasurable.ennreal_ofReal
    rw [hw_rearr] at hhl
    have hwF_int : Integrable (fun ξ ↦ w ξ * F ξ) volume := by
      refine hF_int.bdd_mul (c := (k : ℝ) ^ 2) hw_cont.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (hw_nn ξ)]
      exact hw_le_k ξ
    have hwFstar_int : Integrable (fun ξ ↦ w ξ * Fstar ξ) volume := by
      refine hFstar_int.bdd_mul (c := (k : ℝ) ^ 2) hw_cont.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (hw_nn ξ)]
      exact hw_le_k ξ
    have hhl_real : ∫ ξ, w ξ * F ξ ≤ ∫ ξ, w ξ * Fstar ξ := by
      have hc1 : (∫⁻ ξ, ENNReal.ofReal (w ξ) * fENN ξ) = ∫⁻ ξ, ENNReal.ofReal (w ξ * F ξ) :=
        lintegral_congr_ae (ae_of_all _ fun ξ ↦ (ENNReal.ofReal_mul (hw_nn ξ)).symm)
      have hl1 : (∫⁻ ξ, ENNReal.ofReal (w ξ) * fENN ξ) = ENNReal.ofReal (∫ ξ, w ξ * F ξ) := by
        rw [hc1, ← ofReal_integral_eq_lintegral_ofReal hwF_int
          (ae_of_all _ fun ξ ↦ mul_nonneg (hw_nn ξ) (hF_nn ξ))]
      have hc2 : (∫⁻ ξ, ENNReal.ofReal (w ξ) * TauCeti.schwarzRearrangement volume fENN ξ) =
          ∫⁻ ξ, ENNReal.ofReal (w ξ * Fstar ξ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFstar_ae_eq] with ξ hξ
        rw [hξ, ENNReal.ofReal_mul (hw_nn ξ)]
      have hl2 : (∫⁻ ξ, ENNReal.ofReal (w ξ) * TauCeti.schwarzRearrangement volume fENN ξ) =
          ENNReal.ofReal (∫ ξ, w ξ * Fstar ξ) := by
        rw [hc2, ← ofReal_integral_eq_lintegral_ofReal hwFstar_int
          (ae_of_all _ fun ξ ↦ mul_nonneg (hw_nn ξ) (hFstar_nn ξ))]
      rw [hl1, hl2] at hhl
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ ↦
        mul_nonneg (hw_nn ξ) (hFstar_nn ξ))).1 hhl
    have hsum_id : ∀ ξ, w ξ + min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
      intro ξ
      dsimp only [w]
      rcases le_total (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) with h | h
      · rw [max_eq_right (sub_nonneg.2 h), min_eq_left h, sub_add_cancel]
      · rw [max_eq_left (sub_nonpos.2 h), min_eq_right h, zero_add]
    have hmin_F_int : Integrable (fun ξ ↦ min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * F ξ) volume := by
      refine hF_sq_int.mono'
        (((continuous_norm.pow 2).min continuous_const).aestronglyMeasurable.mul
          hF_int.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (hF_nn ξ))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hF_nn ξ)
    have hmin_Fstar_int : Integrable (fun ξ ↦ min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ) volume := by
      refine hFstar_int.bdd_mul (c := (k : ℝ) ^ 2)
        ((continuous_norm.pow 2).min continuous_const).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
    have hsplit_F : (∫ ξ, w ξ * F ξ) + (∫ ξ, min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * F ξ) =
        (k : ℝ) ^ 2 * ∫ ξ, F ξ := by
      rw [← integral_add hwF_int hmin_F_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [← add_mul, hsum_id]
    have hsplit_Fstar : (∫ ξ, w ξ * Fstar ξ) + (∫ ξ, min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ) =
        (k : ℝ) ^ 2 * ∫ ξ, Fstar ξ := by
      rw [← integral_add hwFstar_int hmin_Fstar_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [← add_mul, hsum_id]
    have hmin_le_full : ∫ ξ, min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * F ξ ≤ ∫ ξ, ‖ξ‖ ^ 2 * F ξ :=
      integral_mono hmin_F_int hF_sq_int fun ξ ↦
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hF_nn ξ)
    have hkmass : (k : ℝ) ^ 2 * ∫ ξ, Fstar ξ = (k : ℝ) ^ 2 * ∫ ξ, F ξ := by rw [hmass_eq]
    linarith
  have hmeas_sq : AEStronglyMeasurable (fun ξ ↦ ‖ξ‖ ^ 2 * Fstar ξ) volume :=
    (continuous_norm.pow 2).aestronglyMeasurable.mul hFstar_int.aestronglyMeasurable
  have hmono_seq : Monotone (fun k : ℕ ↦ fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ)) := by
    intro a b hab ξ
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_min_left _ ?_)
      (hFstar_nn ξ))
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (Nat.cast_nonneg a), abs_of_nonneg (Nat.cast_nonneg b)]
      exact Nat.cast_le.2 hab)
  have hsup_pt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (⨆ k : ℕ, ENNReal.ofReal (min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ)) =
        ENNReal.ofReal (‖ξ‖ ^ 2 * Fstar ξ) := by
    intro ξ
    refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hFstar_nn ξ))) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖ξ‖
    refine le_iSup_of_le k (ENNReal.ofReal_le_ofReal ?_)
    have hsq : ‖ξ‖ ^ 2 ≤ (k : ℝ) ^ 2 := sq_le_sq.2 (by
      rw [abs_of_nonneg (norm_nonneg ξ), abs_of_nonneg (Nat.cast_nonneg k)]
      exact hk)
    rw [min_eq_left hsq]
  have hlint_le : (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * Fstar ξ)) ≤
      ENNReal.ofReal (∫ ξ, ‖ξ‖ ^ 2 * F ξ) := by
    simp_rw [← hsup_pt]
    rw [lintegral_iSup
      (f := fun k : ℕ ↦ fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ))
      (fun k ↦ ((continuous_norm.pow 2).min continuous_const).measurable.mul
        (TauCeti.measurable_schwarzRearrangement volume fENN).ennreal_toReal |>.ennreal_ofReal)
      hmono_seq]
    refine iSup_le fun k ↦ ?_
    have hmin_int : Integrable (fun ξ ↦ min (‖ξ‖ ^ 2) ((k : ℝ) ^ 2) * Fstar ξ) volume := by
      refine hFstar_int.bdd_mul (c := (k : ℝ) ^ 2)
        ((continuous_norm.pow 2).min continuous_const).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int (ae_of_all _ fun ξ ↦
      mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (hFstar_nn ξ))]
    exact ENNReal.ofReal_le_ofReal (htrunc_le k)
  have hsq_Fstar_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * Fstar ξ) volume := by
    refine ⟨hmeas_sq, ?_⟩
    have hcongr : (∫⁻ ξ, ‖‖ξ‖ ^ 2 * Fstar ξ‖ₑ) = ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * Fstar ξ) := by
      refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hFstar_nn ξ))]
    rw [HasFiniteIntegral, hcongr]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hsq_Fstar_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_Fstar_int
    (ae_of_all _ fun ξ ↦ mul_nonneg (sq_nonneg _) (hFstar_nn ξ))] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ ↦
    mul_nonneg (sq_nonneg _) (hF_nn ξ))).1 hlint_le

/-- Spherical surface measure `\sigma(S^{n-1}) = n\,\omega(n)` in `\mathbb{R}^n` (`n \ge 2`). -/
private lemma toSphere_real_univ_eq {n : ℕ} (hn : 2 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      (n : ℝ) * unitBallVolume n := by
  have := nontrivial_euclideanSpace_of_two_le hn
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R := 1)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [hfinrank] at h
  have hint_pow : (∫ s in Ioo (0 : ℝ) 1, s ^ (n - 1)) = 1 / (n : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hn1, one_pow, zero_pow (by omega : n ≠ 0), sub_zero, Nat.cast_sub (by omega),
      Nat.cast_one, sub_add_cancel]
  rw [hint_pow, ← unitBallVolume_def] at h
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp at h ⊢
  linarith

/-- Polar coordinate formula for radial integrable functions on `\mathbb{R}^n` (`n \ge 2`). -/
private lemma integral_radial_eq_integral_Ioi {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), g ‖ξ‖ =
      ∫ r in Ioi (0 : ℝ), (n : ℝ) * unitBallVolume n * r ^ (n - 1) * g r := by
  have := nontrivial_euclideanSpace_of_two_le hn
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [hfinrank]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hsphere : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = g r := by
    intro u
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
  simp_rw [hsphere]
  rw [integral_const, toSphere_real_univ_eq hn, smul_eq_mul, smul_eq_mul]
  ring

/-- Integrability of the radial profile weight `r^{n-1} g(r)` on `(0, \infty)` from radial
integrability on `\mathbb{R}^n`. -/
private lemma integrableOn_radial_of_integrable {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) volume) :
    IntegrableOn (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * g r) (Ioi (0 : ℝ)) := by
  have := nontrivial_euclideanSpace_of_two_le hn
  have h1 : IntegrableOn (fun r ↦ r ^ (n - 1) * g r) (Ioi (0 : ℝ)) := by
    have h := (MeasureTheory.integrable_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := g)).1 hg
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [hfinrank] at h
    simpa only [smul_eq_mul] using h
  have h2 : IntegrableOn (fun r ↦ ((n : ℝ) * unitBallVolume n) * (r ^ (n - 1) * g r))
      (Ioi (0 : ℝ)) := h1.const_mul ((n : ℝ) * unitBallVolume n)
  exact h2.congr_fun (fun r _ ↦ by ring) measurableSet_Ioi

/-- Tail decay `\lim_{r \to \infty} \psi(r)\,r^{n+2} = 0` for an antitone nonnegative profile
with `\int_0^\infty r^{n+1} \psi(r)\,dr < \infty`. -/
private lemma tendsto_profile_mul_pow_atTop {n : ℕ} (_hn : 2 ≤ n)
    {ψ : ℝ → ℝ} (hψ_nn : ∀ r, 0 ≤ ψ r) (hψ_anti : Antitone ψ)
    (hint : IntegrableOn (fun r ↦ r ^ (n + 1) * ψ r) (Ioi (0 : ℝ))) :
    Tendsto (fun r ↦ ψ r * r ^ (n + 2)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, r ^ (n + 1) * ψ r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (n + 1) * ψ r)) := by
    simpa only [zero_add, id_eq] using intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have ht2 : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..(R / 2), r ^ (n + 1) * ψ r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (n + 1) * ψ r)) :=
    ht1.comp (tendsto_id.atTop_div_const zero_lt_two)
  have hdiff : Tendsto (fun R : ℝ ↦ (2 : ℝ) ^ (n + 2) *
      ((∫ r in (0 : ℝ)..R, r ^ (n + 1) * ψ r) -
        (∫ r in (0 : ℝ)..(R / 2), r ^ (n + 1) * ψ r))) atTop (𝓝 0) := by
    simpa using (ht1.sub ht2).const_mul ((2 : ℝ) ^ (n + 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (hψ_nn R) (pow_nonneg hR.le _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR2_pos : 0 < R / 2 := half_pos hR
    have hR2_le : R / 2 ≤ R := half_le_self hR.le
    have hsub1 : Ioc (0 : ℝ) (R / 2) ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
    have hsub2 : Ioc (R / 2) R ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hR2_pos.trans hr.1
    have hsub_int : (∫ r in (0 : ℝ)..R, r ^ (n + 1) * ψ r) -
        (∫ r in (0 : ℝ)..(R / 2), r ^ (n + 1) * ψ r) =
        ∫ r in (R / 2)..R, r ^ (n + 1) * ψ r := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR2_pos.le).2 (hint.mono_set hsub1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR2_le).2 (hint.mono_set hsub2)),
        add_sub_cancel_left]
    rw [hsub_int, intervalIntegral.integral_of_le hR2_le]
    have hlower : (∫ r in Ioc (R / 2) R, (R / 2) ^ (n + 1) * ψ R) ≤
        ∫ r in Ioc (R / 2) R, r ^ (n + 1) * ψ r := by
      refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hint.mono_set hsub2) measurableSet_Ioc fun r hr ↦ ?_
      exact mul_le_mul (pow_le_pow_left₀ hR2_pos.le hr.1.le _) (hψ_anti hr.2)
        (hψ_nn R) (pow_nonneg (hR2_pos.trans hr.1).le _)
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hR2_le), smul_eq_mul] at hlower
    have hident : ψ R * R ^ (n + 2) =
        (2 : ℝ) ^ (n + 2) * ((R - R / 2) * ((R / 2) ^ (n + 1) * ψ R)) := by
      have hhalf : R - R / 2 = R / 2 := by ring
      rw [hhalf]
      calc ψ R * R ^ (n + 2) = ψ R * ((2 : ℝ) * (R / 2)) ^ (n + 2) := by ring
        _ = (2 : ℝ) ^ (n + 2) * (R / 2 * ((R / 2) ^ (n + 1) * ψ R)) := by
          rw [mul_pow, pow_succ' (R / 2) (n + 1)]
          ring
    rw [hident]
    exact mul_le_mul_of_nonneg_left hlower (pow_nonneg zero_le_two _)

private lemma radial_integration_by_parts_aux {n : ℕ} (hn : 2 ≤ n)
    {lam M : ℝ} (hlam : 0 < lam) {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) (hF_lip : LipschitzWith K F)
    (hF_int : Integrable F volume)
    (hF_sq_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * F ξ) volume) :
    IntegrableOn (fun r ↦
      (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) *
        (-deriv (radialRearrangementProfile n F) r)) (Ioi (0 : ℝ)) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n), (lam - ‖ξ‖ ^ 2) * F ξ ≤
        ∫ r in Ioi (0 : ℝ),
          (n : ℝ) * unitBallVolume n *
            (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) *
            (-deriv (radialRearrangementProfile n F) r) := by
  set ψ := radialRearrangementProfile n F
  set Fstar : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ ↦ (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) ξ).toReal
  have hFstar_eq_ψ : ∀ ξ, Fstar ξ = ψ ‖ξ‖ := fun ξ ↦
    (TauCeti.schwarzRearrangementProfile_norm volume (fun y ↦ ENNReal.ofReal (F y)) ξ).symm
  have hFstar_int : Integrable Fstar volume := hF_int.toReal_schwarzRearrangement
  obtain ⟨hFstar_sq_int, hsq_le⟩ :=
    integrable_and_integral_norm_sq_mul_schwarzRearrangement_le hn hF_nn hF_int hF_sq_int
  have hFstar_ae_eq : ∀ᵐ ξ ∂volume, TauCeti.schwarzRearrangement volume
      (fun y ↦ ENNReal.ofReal (F y)) ξ = ENNReal.ofReal (Fstar ξ) := by
    filter_upwards [hF_int.ae_schwarzRearrangement_ofReal_ne_top] with ξ hne
    exact (ENNReal.ofReal_toReal hne).symm
  have hmass_eq : ∫ ξ, Fstar ξ = ∫ ξ, F ξ := by
    have hl := TauCeti.lintegral_schwarzRearrangement
      (μ := volume) hF_int.aemeasurable.ennreal_ofReal
    rw [lintegral_congr_ae hFstar_ae_eq,
      ← ofReal_integral_eq_lintegral_ofReal hFstar_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (integral_nonneg hF_nn)).1 hl
  -- Step 1: Compare `∫ (lam - ‖ξ‖^2) * F ξ` with `∫ (lam - ‖ξ‖^2) * Fstar ξ`.
  have hstep1 : (∫ ξ, (lam - ‖ξ‖ ^ 2) * F ξ) ≤ ∫ ξ, (lam - ‖ξ‖ ^ 2) * Fstar ξ := by
    have hsplit_F : (∫ ξ, (lam - ‖ξ‖ ^ 2) * F ξ) =
        lam * (∫ ξ, F ξ) - ∫ ξ, ‖ξ‖ ^ 2 * F ξ := by
      simp_rw [sub_mul]
      rw [integral_sub (hF_int.const_mul lam) hF_sq_int, integral_const_mul]
    have hsplit_Fstar : (∫ ξ, (lam - ‖ξ‖ ^ 2) * Fstar ξ) =
        lam * (∫ ξ, Fstar ξ) - ∫ ξ, ‖ξ‖ ^ 2 * Fstar ξ := by
      simp_rw [sub_mul]
      rw [integral_sub (hFstar_int.const_mul lam) hFstar_sq_int, integral_const_mul]
    rw [hsplit_F, hsplit_Fstar, hmass_eq]
    exact sub_le_sub_left hsq_le _
  -- Step 2: Express `∫ (lam - ‖ξ‖^2) * Fstar ξ` in polar coordinates.
  set c : ℝ := (n : ℝ) * unitBallVolume n
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.2 (by omega)) (unitBallVolume_pos n)
  have hψ_int0 : IntegrableOn (fun r ↦ c * r ^ (n - 1) * ψ r) (Ioi (0 : ℝ)) := by
    have hrad : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ψ ‖ξ‖) volume :=
      hFstar_int.congr (ae_of_all _ hFstar_eq_ψ)
    exact integrableOn_radial_of_integrable hn hrad
  have hψ_int2 : IntegrableOn (fun r ↦ c * r ^ (n + 1) * ψ r) (Ioi (0 : ℝ)) := by
    have hrad : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (fun r ↦ r ^ 2 * ψ r) ‖ξ‖) volume :=
      hFstar_sq_int.congr (ae_of_all _ fun ξ ↦ by
        change ‖ξ‖ ^ 2 * Fstar ξ = ‖ξ‖ ^ 2 * ψ ‖ξ‖
        rw [hFstar_eq_ψ])
    have h1 := integrableOn_radial_of_integrable hn (g := fun r ↦ r ^ 2 * ψ r) hrad
    refine h1.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    have hn1 : n - 1 + 2 = n + 1 := by omega
    calc c * r ^ (n - 1) * (r ^ 2 * ψ r) = c * (r ^ (n - 1) * r ^ 2) * ψ r := by ring
      _ = c * r ^ (n - 1 + 2) * ψ r := by rw [pow_add]
      _ = c * r ^ (n + 1) * ψ r := by rw [hn1]
  have hpolar_int :
      IntegrableOn (fun r ↦ (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) (Ioi (0 : ℝ)) := by
    have hrad : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (fun r ↦ (lam - r ^ 2) * ψ r) ‖ξ‖) volume :=
      ((hFstar_int.const_mul lam).sub hFstar_sq_int).congr (ae_of_all _ fun ξ ↦ by
        change lam * Fstar ξ - _ = _
        dsimp only [Fstar]
        rw [← hFstar_eq_ψ]
        change lam * Fstar ξ - ‖ξ‖ ^ 2 * Fstar ξ = (lam - ‖ξ‖ ^ 2) * Fstar ξ
        ring)
    refine (integrableOn_radial_of_integrable hn (g := fun r ↦ (lam - r ^ 2) * ψ r) hrad).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    ring
  have hstep2 : (∫ ξ, (lam - ‖ξ‖ ^ 2) * Fstar ξ) =
      ∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1)) := by
    have hrad : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (fun r ↦ (lam - r ^ 2) * ψ r) ‖ξ‖) volume :=
      ((hFstar_int.const_mul lam).sub hFstar_sq_int).congr (ae_of_all _ fun ξ ↦ by
        change lam * Fstar ξ - _ = _
        dsimp only [Fstar]
        rw [← hFstar_eq_ψ]
        change lam * Fstar ξ - ‖ξ‖ ^ 2 * Fstar ξ = (lam - ‖ξ‖ ^ 2) * Fstar ξ
        ring)
    have hcongr : (∫ ξ, (lam - ‖ξ‖ ^ 2) * Fstar ξ) =
        ∫ ξ : EuclideanSpace ℝ (Fin n), (fun r ↦ (lam - r ^ 2) * ψ r) ‖ξ‖ :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [hFstar_eq_ψ])
    rw [hcongr, integral_radial_eq_integral_Ioi hn (g := fun r ↦ (lam - r ^ 2) * ψ r) hrad]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    ring
  -- Step 3: Integration by parts on `0..T` and monotone limit `T → ∞`.
  set θ : ℝ → ℝ := fun r ↦ lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)
  have hθ_deriv : ∀ r : ℝ, HasDerivAt θ ((lam - r ^ 2) * r ^ (n - 1)) r := by
    intro r
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ n / (n : ℝ)) (lam * r ^ (n - 1)) r := by
      convert ((hasDerivAt_pow n r).const_mul lam).div_const (n : ℝ) using 1
      field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / ((n : ℝ) + 2)) (r ^ (n + 1)) r := by
      convert (hasDerivAt_pow (n + 2) r).div_const ((n : ℝ) + 2) using 1
      have hn1 : n + 2 - 1 = n + 1 := by omega
      rw [hn1]
      push_cast
      field_simp
    convert h1.sub h2 using 1
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have hn3 : n - 1 + 3 = n + 2 := by omega
    calc (lam - r ^ 2) * r ^ (n - 1) = lam * r ^ (n - 1) - r ^ (n - 1) * r ^ 2 := by ring
      _ = lam * r ^ (n - 1) - r ^ (n - 1 + 2) := by rw [pow_add]
      _ = lam * r ^ (n - 1) - r ^ (n + 1) := by congr 2; omega
  have hθ0 : θ 0 = 0 := by
    simp [θ, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n + 2 ≠ 0)]
  have hψ_anti := radialRearrangementProfile_antitone hF_le
  have hψ_lip := radialRearrangementProfile_lipschitzOnWith hn hF_lip
  have hψ_nn : ∀ r, 0 ≤ ψ r := radialRearrangementProfile_nonneg n F
  have hψ_int2_unit : IntegrableOn (fun r ↦ r ^ (n + 1) * ψ r) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (hψ_int2.const_mul c⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
    change c⁻¹ * (c * r ^ (n + 1) * ψ r) = r ^ (n + 1) * ψ r
    field_simp [hc_pos.ne']
  have hlim_n2 : Tendsto (fun r ↦ ψ r * r ^ (n + 2)) atTop (𝓝 0) :=
    tendsto_profile_mul_pow_atTop hn hψ_nn hψ_anti hψ_int2_unit
  have hlim_n : Tendsto (fun r ↦ ψ r * r ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_n2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact mul_nonneg (hψ_nn r) (pow_nonneg hr _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (hψ_nn r)
  have hboundary_lim : Tendsto (fun T ↦ c * θ T * ψ T) atTop (𝓝 0) := by
    have hrew : (fun T ↦ c * θ T * ψ T) = fun T ↦
        (c * lam / (n : ℝ)) * (ψ T * T ^ n) - (c / ((n : ℝ) + 2)) * (ψ T * T ^ (n + 2)) := by
      ext T; dsimp only [θ]; ring
    rw [hrew]
    simpa using (hlim_n.const_mul (c * lam / (n : ℝ))).sub
      (hlim_n2.const_mul (c / ((n : ℝ) + 2)))
  have hibp_T : ∀ T : ℝ, 0 ≤ T →
      (∫ r in (0 : ℝ)..T, c * θ r * (-deriv ψ r)) =
        (∫ r in (0 : ℝ)..T, (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) - c * θ T * ψ T := by
    intro T hT
    have hsub : uIcc 0 T ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le hT]
      exact Icc_subset_Ici_self
    have hac_ψ : AbsolutelyContinuousOnInterval ψ 0 T :=
      (hψ_lip.mono hsub).absolutelyContinuousOnInterval
    have hθ_cd : ContDiff ℝ ⊤ θ :=
      ((contDiff_const.mul (contDiff_id.pow n)).div_const _).sub
        ((contDiff_id.pow (n + 2)).div_const _)
    have hac_θ : AbsolutelyContinuousOnInterval (fun r ↦ c * θ r) 0 T :=
      ((contDiff_const.mul hθ_cd).contDiffOn.of_le le_top).absolutelyContinuousOnInterval
    have hparts := hac_θ.integral_mul_deriv_eq_deriv_mul hac_ψ
    have hderiv_cθ : ∀ r, deriv (fun x ↦ c * θ x) r = c * ((lam - r ^ 2) * r ^ (n - 1)) := by
      intro r
      exact ((hθ_deriv r).const_mul c).deriv
    simp_rw [hderiv_cθ, hθ0, mul_zero, zero_mul, sub_zero] at hparts
    have hneg_int : (∫ r in (0 : ℝ)..T, c * θ r * (-deriv ψ r)) =
        -(∫ r in (0 : ℝ)..T, c * θ r * deriv ψ r) := by
      simp_rw [mul_neg]
      exact intervalIntegral.integral_neg
    rw [hneg_int, hparts]
    have hcongr2 : (∫ r in (0 : ℝ)..T, c * ((lam - r ^ 2) * r ^ (n - 1)) * ψ r) =
        ∫ r in (0 : ℝ)..T, (lam - r ^ 2) * ψ r * (c * r ^ (n - 1)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      ring
    rw [hcongr2]
    ring
  -- Pass `T → ∞` via monotone convergence on the nonnegative tail `(R_max, ∞)`.
  set R_max : ℝ := Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam)
  have hRmax_pos : 0 < R_max := Real.sqrt_pos.2 (by positivity)
  have hθ_nonpos : ∀ r : ℝ, R_max ≤ r → θ r ≤ 0 := by
    intro r hr
    have hsq : ((n : ℝ) + 2) * lam / (n : ℝ) ≤ r ^ 2 := by
      rw [← div_mul_eq_mul_div,
        ← Real.sq_sqrt (by positivity : 0 ≤ ((n : ℝ) + 2) / (n : ℝ) * lam)]
      exact sq_le_sq.2 (by
        rw [abs_of_nonneg hRmax_pos.le, abs_of_nonneg (hRmax_pos.le.trans hr)]
        exact hr)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmul : lam * ((n : ℝ) + 2) ≤ (n : ℝ) * r ^ 2 := by
      have := (div_le_iff₀ hn_pos).1 hsq
      linarith
    have hrn_nn : 0 ≤ r ^ n := pow_nonneg (hRmax_pos.le.trans hr) n
    dsimp only [θ]
    rw [sub_nonpos, div_le_div_iff₀ hn_pos hn2_pos]
    calc lam * r ^ n * ((n : ℝ) + 2) = (lam * ((n : ℝ) + 2)) * r ^ n := by ring
      _ ≤ ((n : ℝ) * r ^ 2) * r ^ n := mul_le_mul_of_nonneg_right hmul hrn_nn
      _ = (r ^ n * r ^ 2) * (n : ℝ) := by ring
      _ = r ^ (n + 2) * (n : ℝ) := by rw [← pow_add]
  have hθ_cont : Continuous θ :=
    ((continuous_const.mul (continuous_pow n)).div_const _).sub
      ((continuous_pow (n + 2)).div_const _)
  have hdψ_int_Ioi := integrableOn_neg_deriv_radialRearrangementProfile hn hF_le hF_lip
  have hint_cθ_Ioc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntegrableOn (fun r ↦ c * θ r * (-deriv ψ r)) (Ioc a b) := by
    intro a b ha _
    obtain ⟨Mθ, hMθ⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (continuous_const.mul hθ_cont).continuousOn
    refine (hdψ_int_Ioi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))).bdd_mul
      (c := Mθ) (continuous_const.mul hθ_cont).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hMθ r (Ioc_subset_Icc_self hr)
  have hhead_int' : IntegrableOn (fun r ↦ c * θ r * (-deriv ψ r)) (Ioc 0 R_max) :=
    hint_cθ_Ioc le_rfl hRmax_pos.le
  set g_tail : ℝ → ℝ := fun r ↦ c * (-θ r) * (-deriv ψ r)
  have hgtail_Ioc : ∀ k : ℕ, IntegrableOn g_tail (Ioc R_max (R_max + (k : ℝ))) := by
    intro k
    have hk_ge : R_max ≤ R_max + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hfun : g_tail = fun r ↦ -(c * θ r * (-deriv ψ r)) := by
      ext r; dsimp only [g_tail]; ring
    rw [hfun]
    exact (hint_cθ_Ioc hRmax_pos.le hk_ge).neg
  have hgtail_nn : ∀ r ∈ Ioi R_max, 0 ≤ g_tail r := by
    intro r hr
    have h1 : 0 ≤ -θ r := neg_nonneg.2 (hθ_nonpos r hr.le)
    have h2 : 0 ≤ -deriv ψ r := neg_nonneg.2 hψ_anti.deriv_nonpos
    exact mul_nonneg (mul_nonneg hc_pos.le h1) h2
  have hgtail_meas : Measurable g_tail :=
    (continuous_const.mul hθ_cont.neg).measurable.mul (measurable_deriv ψ).neg
  set L : ℝ := (∫ r in (0 : ℝ)..R_max, c * θ r * (-deriv ψ r)) -
    (∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1)))
  have hgtail_tend :
      Tendsto (fun k : ℕ ↦ ∫ r in R_max..(R_max + (k : ℝ)), g_tail r) atTop (𝓝 L) := by
    have hT_tend : Tendsto (fun k : ℕ ↦ R_max + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop R_max tendsto_natCast_atTop_atTop
    have h1_base : Tendsto (fun T : ℝ ↦ ∫ r in (0 : ℝ)..T,
        (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1)))) := by
      simpa only [zero_add, id_eq] using
        intervalIntegral_tendsto_integral_Ioi 0 hpolar_int tendsto_id
    have h1 : Tendsto (fun k : ℕ ↦ ∫ r in (0 : ℝ)..(R_max + (k : ℝ)),
        (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1)))) :=
      h1_base.comp hT_tend
    have h2 : Tendsto (fun k : ℕ ↦ c * θ (R_max + (k : ℝ)) * ψ (R_max + (k : ℝ))) atTop (𝓝 0) :=
      hboundary_lim.comp hT_tend
    have h3 : Tendsto (fun k : ℕ ↦ (∫ r in (0 : ℝ)..R_max, c * θ r * (-deriv ψ r)) -
        ((∫ r in (0 : ℝ)..(R_max + (k : ℝ)), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) -
          c * θ (R_max + (k : ℝ)) * ψ (R_max + (k : ℝ)))) atTop (𝓝 L) := by
      simpa [L] using tendsto_const_nhds.sub (h1.sub h2)
    refine h3.congr fun k ↦ ?_
    have hk_ge : R_max ≤ R_max + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hT_nn : 0 ≤ R_max + (k : ℝ) := hRmax_pos.le.trans hk_ge
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRmax_pos.le).2 hhead_int')
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk_ge).2 (hint_cθ_Ioc hRmax_pos.le hk_ge))
    rw [hibp_T (R_max + (k : ℝ)) hT_nn] at hadj
    have hneg_tail : (∫ r in R_max..(R_max + (k : ℝ)), g_tail r) =
        -(∫ r in R_max..(R_max + (k : ℝ)), c * θ r * (-deriv ψ r)) := by
      have hfun : g_tail = fun r ↦ -(c * θ r * (-deriv ψ r)) := by
        ext r; dsimp only [g_tail]; ring
      rw [hfun, intervalIntegral.integral_neg]
    linarith
  have hgtail_int : IntegrableOn g_tail (Ioi R_max) := by
    refine ⟨hgtail_meas.aestronglyMeasurable, ?_⟩
    have hind_eq : (Ioi R_max).indicator (fun r ↦ ‖g_tail r‖ₑ) =
        ⨆ k : ℕ, (Ioc R_max (R_max + (k : ℝ))).indicator (fun r ↦ ‖g_tail r‖ₑ) := by
      ext r
      rw [iSup_apply]
      by_cases hr : R_max < r
      · rw [indicator_of_mem hr]
        refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ r)
        obtain ⟨k, hk⟩ := exists_nat_ge (r - R_max)
        have hmem : r ∈ Ioc R_max (R_max + (k : ℝ)) := ⟨hr, by linarith⟩
        exact le_iSup_of_le k (le_of_eq (indicator_of_mem hmem (fun r ↦ ‖g_tail r‖ₑ)).symm)
      · rw [indicator_of_notMem hr]
        symm
        have h0 : ∀ k : ℕ,
            (Ioc R_max (R_max + (k : ℝ))).indicator (fun r ↦ ‖g_tail r‖ₑ) r = 0 :=
          fun k ↦ indicator_of_notMem (fun (h : r ∈ Ioc R_max (R_max + (k : ℝ))) ↦ hr h.1) _
        simp_rw [h0]
        exact iSup_const
    have hsup : (∫⁻ r in Ioi R_max, ‖g_tail r‖ₑ) =
        ⨆ k : ℕ, ∫⁻ r in Ioc R_max (R_max + (k : ℝ)), ‖g_tail r‖ₑ := by
      rw [← lintegral_indicator measurableSet_Ioi, hind_eq]
      simp_rw [iSup_apply]
      rw [lintegral_iSup
          (f := fun k : ℕ ↦ (Ioc R_max (R_max + (k : ℝ))).indicator fun r ↦ ‖g_tail r‖ₑ)
          (fun _ ↦ hgtail_meas.eNorm.indicator measurableSet_Ioc)
          (fun _ _ hkl _ ↦ indicator_le_indicator_of_subset
            (Ioc_subset_Ioc_right (add_le_add_right (Nat.cast_le.2 hkl) R_max))
            (fun _ ↦ bot_le) _)]
      simp_rw [lintegral_indicator measurableSet_Ioc]
    rw [HasFiniteIntegral, hsup]
    calc ⨆ k : ℕ, ∫⁻ r in Ioc R_max (R_max + (k : ℝ)), ‖g_tail r‖ₑ
        ≤ ENNReal.ofReal L := iSup_le fun k ↦ by
          have hk_ge : R_max ≤ R_max + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
          have hcongr_en : (∫⁻ r in Ioc R_max (R_max + (k : ℝ)), ‖g_tail r‖ₑ) =
              ∫⁻ r in Ioc R_max (R_max + (k : ℝ)), ENNReal.ofReal (g_tail r) :=
            setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgtail_nn r hr.1)]
          rw [hcongr_en, ← ofReal_integral_eq_lintegral_ofReal (hgtail_Ioc k)
            ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hgtail_nn r hr.1)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← intervalIntegral.integral_of_le hk_ge]
          refine Monotone.ge_of_tendsto (fun a b hab ↦ ?_) hgtail_tend k
          have ha_ge : R_max ≤ R_max + (a : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg a)
          have hb_ge : R_max ≤ R_max + (b : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg b)
          have hab_le : R_max + (a : ℝ) ≤ R_max + (b : ℝ) :=
            add_le_add_right (Nat.cast_le.2 hab) R_max
          rw [intervalIntegral.integral_of_le ha_ge, intervalIntegral.integral_of_le hb_ge]
          exact setIntegral_mono_set (hgtail_Ioc b)
            ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hgtail_nn r hr.1)
            (Ioc_subset_Ioc_right hab_le).eventuallySubset
      _ < ∞ := ENNReal.ofReal_lt_top
  have hgtail_val : (∫ r in Ioi R_max, g_tail r) = L := by
    have ht : Tendsto (fun k : ℕ ↦ ∫ r in R_max..(R_max + (k : ℝ)), g_tail r) atTop
        (𝓝 (∫ r in Ioi R_max, g_tail r)) :=
      intervalIntegral_tendsto_integral_Ioi R_max hgtail_int
        (tendsto_atTop_add_const_left atTop R_max tendsto_natCast_atTop_atTop)
    exact tendsto_nhds_unique ht hgtail_tend
  have htail_neg_int : IntegrableOn (fun r ↦ c * θ r * (-deriv ψ r)) (Ioi R_max) := by
    have hfun : (fun r ↦ c * θ r * (-deriv ψ r)) = fun r ↦ -g_tail r := by
      ext r; dsimp only [g_tail]; ring
    rw [hfun]
    exact hgtail_int.neg
  have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 R_max ∪ Ioi R_max :=
    (Ioc_union_Ioi_eq_Ioi hRmax_pos.le).symm
  have hdisj_Ioi : Disjoint (Ioc (0 : ℝ) R_max) (Ioi R_max) := Ioc_disjoint_Ioi_same
  have hstep3 : (∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) =
      ∫ r in Ioi (0 : ℝ), c * θ r * (-deriv ψ r) := by
    have hsplit_rhs : (∫ r in Ioi (0 : ℝ), c * θ r * (-deriv ψ r)) =
        (∫ r in (0 : ℝ)..R_max, c * θ r * (-deriv ψ r)) - L := by
      rw [hsplit_Ioi, setIntegral_union hdisj_Ioi measurableSet_Ioi hhead_int' htail_neg_int,
        ← intervalIntegral.integral_of_le hRmax_pos.le]
      have htail_eq : (∫ r in Ioi R_max, c * θ r * (-deriv ψ r)) = -L := by
        have hfun : (fun r ↦ c * θ r * (-deriv ψ r)) = fun r ↦ -g_tail r := by
          ext r; dsimp only [g_tail]; ring
        rw [hfun, integral_neg, hgtail_val]
      rw [htail_eq]
      ring
    rw [hsplit_rhs]
    change (∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))) =
      (∫ r in (0 : ℝ)..R_max, c * θ r * (-deriv ψ r)) -
        ((∫ r in (0 : ℝ)..R_max, c * θ r * (-deriv ψ r)) -
          (∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1))))
    ring
  have hfull_c : IntegrableOn (fun r ↦ c * θ r * (-deriv ψ r)) (Ioi (0 : ℝ)) := by
    rw [hsplit_Ioi]
    exact hhead_int'.union htail_neg_int
  have hfull_θ : IntegrableOn (fun r ↦ θ r * (-deriv ψ r)) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (hfull_c.const_mul c⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
    calc c⁻¹ * (c * θ r * (-deriv ψ r)) = (c⁻¹ * c) * (θ r * (-deriv ψ r)) := by ring
      _ = θ r * (-deriv ψ r) := by rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
  refine ⟨hfull_θ, ?_⟩
  calc ∫ ξ : EuclideanSpace ℝ (Fin n), (lam - ‖ξ‖ ^ 2) * F ξ
      ≤ ∫ ξ, (lam - ‖ξ‖ ^ 2) * Fstar ξ := hstep1
    _ = ∫ r in Ioi (0 : ℝ), (lam - r ^ 2) * ψ r * (c * r ^ (n - 1)) := hstep2
    _ = ∫ r in Ioi (0 : ℝ), c * θ r * (-deriv ψ r) := hstep3

/-- **Lemma 2.2 (`BLYK_2025_.tex`)**: Radial integration-by-parts upper bound
comparing `\int_{\mathbb{R}^n} (\lambda - \|\xi\|^2) F(\xi)\,d\xi` with the radial derivative
integral `\int_0^\infty n\,\omega(n)\left(\frac{\lambda r^n}{n} - \frac{r^{n+2}}{n+2}\right)
(-\psi'(r))\,dr`. -/
theorem radial_integration_by_parts_bound {n : ℕ} (hn : 2 ≤ n)
    {lam M : ℝ} (hlam : 0 < lam) {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) (hF_lip : LipschitzWith K F)
    (hF_int : Integrable F volume)
    (hF_sq_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * F ξ) volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), (lam - ‖ξ‖ ^ 2) * F ξ ≤
      ∫ r in Ioi (0 : ℝ),
        (n : ℝ) * unitBallVolume n *
          (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) *
          (-deriv (radialRearrangementProfile n F) r) :=
  (radial_integration_by_parts_aux hn hlam hF_nn hF_le hF_lip hF_int hF_sq_int).2

/-- Integrability of the radial derivative integrand in `radial_integration_by_parts_bound`. -/
theorem integrableOn_radial_integration_by_parts {n : ℕ} (hn : 2 ≤ n)
    {lam M : ℝ} (hlam : 0 < lam) {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) (hF_lip : LipschitzWith K F)
    (hF_int : Integrable F volume)
    (hF_sq_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * F ξ) volume) :
    IntegrableOn (fun r ↦
      (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) *
        (-deriv (radialRearrangementProfile n F) r)) (Ioi (0 : ℝ)) :=
  (radial_integration_by_parts_aux hn hlam hF_nn hF_le hF_lip hF_int hF_sq_int).1

/-! ### Lemma 2.3: Bathtub Extremal Shift and Upper Bound -/

/-- Auxiliary kernel `\theta(r) = \frac{\lambda r^n}{n} - \frac{r^{n+2}}{n+2}` in Lemma 2.3. -/
private def bathtubKernel (n : ℕ) (lam r : ℝ) : ℝ :=
  lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)

private lemma bathtubKernel_zero {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    bathtubKernel n lam 0 = 0 := by
  simp [bathtubKernel, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n + 2 ≠ 0)]

private lemma hasDerivAt_bathtubKernel {n : ℕ} (hn : 2 ≤ n) (lam r : ℝ) :
    HasDerivAt (bathtubKernel n lam) (r ^ (n - 1) * (lam - r ^ 2)) r := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ n / (n : ℝ)) (lam * r ^ (n - 1)) r := by
    convert ((hasDerivAt_pow n r).const_mul lam).div_const (n : ℝ) using 1
    field_simp
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / ((n : ℝ) + 2)) (r ^ (n + 1)) r := by
    convert (hasDerivAt_pow (n + 2) r).div_const ((n : ℝ) + 2) using 1
    have hn1 : n + 2 - 1 = n + 1 := by omega
    rw [hn1]
    push_cast
    field_simp
  have hsub : HasDerivAt (bathtubKernel n lam) (lam * r ^ (n - 1) - r ^ (n + 1)) r :=
    h1.sub h2
  refine hsub.congr_deriv ?_
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  calc lam * r ^ (n - 1) - r ^ (n + 1)
      = lam * r ^ (n - 1) - r ^ (n - 1 + 2) := by congr 2; omega
    _ = lam * r ^ (n - 1) - r ^ (n - 1) * r ^ 2 := by rw [pow_add]
    _ = r ^ (n - 1) * (lam - r ^ 2) := by ring

private lemma continuous_bathtubKernel (n : ℕ) (lam : ℝ) :
    Continuous (bathtubKernel n lam) :=
  ((continuous_const.mul (continuous_pow n)).div_const _).sub
    ((continuous_pow (n + 2)).div_const _)

private lemma strictMonoOn_bathtubKernel {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (bathtubKernel n lam) (Icc 0 (Real.sqrt lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.sqrt lam))
    (continuous_bathtubKernel n lam).continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_bathtubKernel hn lam r).deriv]
  refine mul_pos (pow_pos hr.1 _) (sub_pos.2 ?_)
  calc r ^ 2 < (Real.sqrt lam) ^ 2 := sq_lt_sq.2 (by
        rw [abs_of_pos hr.1, abs_of_pos (Real.sqrt_pos.2 hlam)]
        exact hr.2)
    _ = lam := Real.sq_sqrt hlam.le

private lemma strictAntiOn_bathtubKernel {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (bathtubKernel n lam) (Ici (Real.sqrt lam)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (Real.sqrt lam))
    (continuous_bathtubKernel n lam).continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr
  have hr_pos : 0 < r := (Real.sqrt_pos.2 hlam).trans hr
  rw [(hasDerivAt_bathtubKernel hn lam r).deriv]
  refine mul_neg_of_pos_of_neg (pow_pos hr_pos _) (sub_neg.2 ?_)
  calc lam = (Real.sqrt lam) ^ 2 := (Real.sq_sqrt hlam.le).symm
    _ < r ^ 2 := sq_lt_sq.2 (by
      rw [abs_of_pos (Real.sqrt_pos.2 hlam), abs_of_pos hr_pos]
      exact hr)

private lemma bathtubKernel_pos_iff {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 < bathtubKernel n lam r ↔ r < Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hrn_pos : 0 < r ^ n := pow_pos hr n
  have hfact : bathtubKernel n lam r = r ^ n * (lam / (n : ℝ) - r ^ 2 / ((n : ℝ) + 2)) := by
    dsimp only [bathtubKernel]
    rw [pow_add]
    ring
  rw [hfact, mul_pos_iff_of_pos_left hrn_pos, sub_pos, div_lt_div_iff₀ hn2_pos hn_pos,
    ← lt_div_iff₀ hn_pos]
  have hdiv : lam * ((n : ℝ) + 2) / (n : ℝ) = ((n : ℝ) + 2) / (n : ℝ) * lam := by ring
  rw [hdiv]
  constructor
  · intro hsq
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
      _ < Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) := Real.sqrt_lt_sqrt (sq_nonneg r) hsq
  · intro hlt
    calc r ^ 2 < (Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam)) ^ 2 := sq_lt_sq.2 (by
          rw [abs_of_pos hr, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
          exact hlt)
      _ = ((n : ℝ) + 2) / (n : ℝ) * lam := Real.sq_sqrt (by positivity)

private lemma bathtubKernel_nonpos_of_sqrt_le {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) ≤ r) :
    bathtubKernel n lam r ≤ 0 := by
  have hr_pos : 0 < r := (Real.sqrt_pos.2 (by positivity)).trans_le hr
  rw [← not_lt, bathtubKernel_pos_iff hn hlam hr_pos, not_lt]
  exact hr

/-- **Lemma 2.3 (`BLYK_2025_.tex`), Part I**: Existence and uniqueness of the
symmetric level shift `t_0 \in (0, \sqrt{\lambda})` with `t_0 + A/B > \sqrt{\lambda}` and
`\theta(t_0 + A/B) = \theta(t_0)`. -/
theorem exists_unique_bathtub_shift {n : ℕ} (hn : 2 ≤ n)
    {lam A B : ℝ} (hlam : 0 < lam) (hA : 0 < A) (hB : 0 < B)
    (hAB : A / B < Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam)) :
    ∃! t₀ : ℝ, 0 < t₀ ∧ t₀ < Real.sqrt lam ∧ Real.sqrt lam < t₀ + A / B ∧
      lam * ((t₀ + A / B) ^ n - t₀ ^ n) / (n : ℝ) =
        ((t₀ + A / B) ^ (n + 2) - t₀ ^ (n + 2)) / ((n : ℝ) + 2) := by
  set δ : ℝ := A / B
  have hδ_pos : 0 < δ := div_pos hA hB
  have heq_iff : ∀ t : ℝ,
      (lam * ((t + δ) ^ n - t ^ n) / (n : ℝ) =
        ((t + δ) ^ (n + 2) - t ^ (n + 2)) / ((n : ℝ) + 2)) ↔
      bathtubKernel n lam (t + δ) = bathtubKernel n lam t := by
    intro t
    dsimp only [bathtubKernel]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  set h : ℝ → ℝ := fun t ↦ bathtubKernel n lam (t + δ) - bathtubKernel n lam t
  have hh_cont : Continuous h :=
    ((continuous_bathtubKernel n lam).comp (continuous_id.add continuous_const)).sub
      (continuous_bathtubKernel n lam)
  have hh0 : 0 < h 0 := by
    dsimp only [h]
    rw [zero_add, bathtubKernel_zero hn, sub_zero]
    exact (bathtubKernel_pos_iff hn hlam hδ_pos).2 hAB
  have hh_sqrt : h (Real.sqrt lam) < 0 := by
    dsimp only [h]
    rw [sub_neg]
    exact strictAntiOn_bathtubKernel hn hlam self_mem_Ici
      (le_add_of_nonneg_right hδ_pos.le) (lt_add_of_pos_right _ hδ_pos)
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' (Real.sqrt_nonneg lam)
    hh_cont.continuousOn ⟨hh_sqrt.le, hh0.le⟩
  have ht₀_eq_k : bathtubKernel n lam (t₀ + δ) = bathtubKernel n lam t₀ :=
    sub_eq_zero.1 ht₀_zero
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1 ?_
    rintro rfl
    linarith
  have ht₀_lt : t₀ < Real.sqrt lam := by
    refine lt_of_le_of_ne ht₀_mem.2 ?_
    rintro rfl
    linarith
  have ht₀_gt : Real.sqrt lam < t₀ + δ := by
    by_contra hle
    push Not at hle
    have hlt := strictMonoOn_bathtubKernel hn hlam ⟨ht₀_pos.le, ht₀_lt.le⟩
      ⟨(ht₀_pos.trans (lt_add_of_pos_right t₀ hδ_pos)).le, hle⟩ (lt_add_of_pos_right t₀ hδ_pos)
    linarith
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt, ht₀_gt, (heq_iff t₀).2 ht₀_eq_k⟩, ?_⟩
  rintro t₁ ⟨ht₁_pos, ht₁_lt, ht₁_gt, ht₁_eq⟩
  have ht₁_eq_k := (heq_iff t₁).1 ht₁_eq
  rcases lt_trichotomy t₁ t₀ with hlt | rfl | hgt
  · have hleft := strictMonoOn_bathtubKernel hn hlam ⟨ht₁_pos.le, ht₁_lt.le⟩
      ⟨ht₀_pos.le, ht₀_lt.le⟩ hlt
    have hright := strictAntiOn_bathtubKernel hn hlam ht₁_gt.le ht₀_gt.le
      (add_lt_add_left hlt δ)
    linarith
  · rfl
  · have hleft := strictMonoOn_bathtubKernel hn hlam ⟨ht₀_pos.le, ht₀_lt.le⟩
      ⟨ht₁_pos.le, ht₁_lt.le⟩ hgt
    have hright := strictAntiOn_bathtubKernel hn hlam ht₀_gt.le ht₁_gt.le
      (add_lt_add_left hgt δ)
    linarith

/-- **Lemma 2.3 (`BLYK_2025_.tex`), Part II**: Sharp bathtub upper bound
for any measurable `0 \le g \le B` on `(0, \infty)` with `\int_0^\infty g(r)\,dr \le A`. -/
theorem bathtub_integral_le {n : ℕ} (hn : 2 ≤ n)
    {lam A B t₀ : ℝ} (hlam : 0 < lam) (hA : 0 < A) (hB : 0 < B)
    (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < Real.sqrt lam) (ht₀_gt : Real.sqrt lam < t₀ + A / B)
    (ht₀_eq : lam * ((t₀ + A / B) ^ n - t₀ ^ n) / (n : ℝ) =
      ((t₀ + A / B) ^ (n + 2) - t₀ ^ (n + 2)) / ((n : ℝ) + 2))
    {g : ℝ → ℝ}
    (hg_bounds : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r ∧ g r ≤ B)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)))
    (hfull_int : IntegrableOn (fun r ↦
      (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) * g r) (Ioi (0 : ℝ)))
    (hg_le : ∫ r in Ioi (0 : ℝ), g r ≤ A) :
    ∫ r in Ioi (0 : ℝ),
        (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) * g r ≤
      B * (lam * ((t₀ + A / B) ^ (n + 1) - t₀ ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) -
        ((t₀ + A / B) ^ (n + 3) - t₀ ^ (n + 3)) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  set δ : ℝ := A / B
  have hδ_pos : 0 < δ := div_pos hA hB
  set R_max : ℝ := Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam)
  have hRmax_pos : 0 < R_max := Real.sqrt_pos.2 (by positivity)
  have hsqrt_lt_Rmax : Real.sqrt lam < R_max := by
    refine Real.sqrt_lt_sqrt hlam.le ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hgt1 : 1 < ((n : ℝ) + 2) / (n : ℝ) := by
      rw [one_lt_div hn_pos]
      linarith
    nlinarith
  set c₀ : ℝ := bathtubKernel n lam t₀
  have hc₀_pos : 0 < c₀ :=
    (bathtubKernel_pos_iff hn hlam ht₀_pos).2 (ht₀_lt.trans hsqrt_lt_Rmax)
  have ht₀_eq_k : bathtubKernel n lam (t₀ + δ) = c₀ := by
    dsimp only [c₀, bathtubKernel] at ht₀_eq ⊢
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp at ht₀_eq ⊢
    linarith
  have ht₀_δ_lt_Rmax : t₀ + δ < R_max :=
    (bathtubKernel_pos_iff hn hlam (ht₀_pos.trans (lt_add_of_pos_right t₀ hδ_pos))).1
      (ht₀_eq_k.symm ▸ hc₀_pos)
  -- Evaluate the integral of `\theta(r)` on `[t₀, t₀ + δ]`.
  set Θ : ℝ → ℝ := fun r ↦
    lam * r ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) -
      r ^ (n + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hΘ_deriv : ∀ r : ℝ, HasDerivAt Θ (bathtubKernel n lam r) r := by
    intro r
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3_ne : (n : ℝ) + 3 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)))
        (lam * r ^ n / (n : ℝ)) r := by
      convert ((hasDerivAt_pow (n + 1) r).const_mul lam).div_const ((n : ℝ) * ((n : ℝ) + 1)) using 1
      push_cast
      field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 3)))
        (r ^ (n + 2) / ((n : ℝ) + 2)) r := by
      convert (hasDerivAt_pow (n + 3) r).div_const (((n : ℝ) + 2) * ((n : ℝ) + 3)) using 1
      push_cast
      field_simp
    exact h1.sub h2
  have hint_t₀ : (∫ r in t₀..(t₀ + δ), bathtubKernel n lam r) =
      lam * ((t₀ + δ) ^ (n + 1) - t₀ ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) -
        ((t₀ + δ) ^ (n + 3) - t₀ ^ (n + 3)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hΘ_deriv r)
      ((continuous_bathtubKernel n lam).intervalIntegrable t₀ (t₀ + δ))]
    dsimp only [Θ]
    ring
  change ∫ r in Ioi (0 : ℝ), bathtubKernel n lam r * g r ≤ _
  change IntegrableOn (fun r ↦ bathtubKernel n lam r * g r) (Ioi (0 : ℝ)) at hfull_int
  -- Split `(0, ∞) = (0, R_max] ∪ (R_max, ∞)` and discard the nonpositive tail.
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R_max ∪ Ioi R_max := (Ioc_union_Ioi_eq_Ioi hRmax_pos.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) R_max) (Ioi R_max) := Ioc_disjoint_Ioi_same
  have htail_nonpos : (∫ r in Ioi R_max, bathtubKernel n lam r * g r) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun r hr ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (bathtubKernel_nonpos_of_sqrt_le hn hlam hr.le)
      (hg_bounds r (Ioi_subset_Ioi hRmax_pos.le hr)).1
  have hhead_le_full : (∫ r in Ioi (0 : ℝ), bathtubKernel n lam r * g r) ≤
      ∫ r in Ioc 0 R_max, bathtubKernel n lam r * g r := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hfull_int.mono_set Ioc_subset_Ioi_self) (hfull_int.mono_set (Ioi_subset_Ioi hRmax_pos.le))]
    linarith
  -- Bathtub comparison on `Ioc 0 R_max`.
  set g₀ : ℝ → ℝ := (Icc t₀ (t₀ + δ)).indicator (fun _ ↦ B)
  have hg₀_int : IntegrableOn g₀ (Ioc 0 R_max) :=
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Icc
  have hθg₀_int : IntegrableOn (fun r ↦ bathtubKernel n lam r * g₀ r) (Ioc 0 R_max) := by
    obtain ⟨Mθ, hMθ⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (continuous_bathtubKernel n lam).continuousOn
    refine hg₀_int.bdd_mul (c := Mθ) (continuous_bathtubKernel n lam).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hMθ r (Ioc_subset_Icc_self hr)
  have hg_int_head : IntegrableOn g (Ioc 0 R_max) := hg_int.mono_set Ioc_subset_Ioi_self
  have hg₀_int_val : (∫ r in Ioc 0 R_max, g₀ r) = A := by
    have hsub : Icc t₀ (t₀ + δ) ⊆ Ioc 0 R_max := fun r hr ↦
      ⟨ht₀_pos.trans_le hr.1, hr.2.trans ht₀_δ_lt_Rmax.le⟩
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub, setIntegral_const,
      measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      add_sub_cancel_left, smul_eq_mul]
    dsimp only [δ]
    field_simp
  have hθg₀_int_val : (∫ r in Ioc 0 R_max, bathtubKernel n lam r * g₀ r) =
      B * (∫ r in t₀..(t₀ + δ), bathtubKernel n lam r) := by
    have hsub : Icc t₀ (t₀ + δ) ⊆ Ioc 0 R_max := fun r hr ↦
      ⟨ht₀_pos.trans_le hr.1, hr.2.trans ht₀_δ_lt_Rmax.le⟩
    have hind : (fun r ↦ bathtubKernel n lam r * g₀ r) =
        (Icc t₀ (t₀ + δ)).indicator (fun r ↦ B * bathtubKernel n lam r) := by
      ext r; dsimp only [g₀]; by_cases hr : r ∈ Icc t₀ (t₀ + δ) <;> simp [hr, mul_comm]
    rw [hind, setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hδ_pos.le),
      intervalIntegral.integral_const_mul]
  have hpointwise : ∀ r ∈ Ioc 0 R_max,
      bathtubKernel n lam r * g r ≤ bathtubKernel n lam r * g₀ r - c₀ * (g₀ r - g r) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hg_r := hg_bounds r hr_pos
    by_cases hmem : r ∈ Icc t₀ (t₀ + δ)
    · have hg₀_r : g₀ r = B := indicator_of_mem hmem _
      have hc₀_le : c₀ ≤ bathtubKernel n lam r := by
        rcases le_total r (Real.sqrt lam) with hle | hge
        · rcases hmem.1.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (strictMonoOn_bathtubKernel hn hlam ⟨ht₀_pos.le, ht₀_lt.le⟩
              ⟨hr_pos.le, hle⟩ hlt).le
        · rw [← ht₀_eq_k]
          rcases hmem.2.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (strictAntiOn_bathtubKernel hn hlam hge ht₀_gt.le hlt).le
      have hprod : 0 ≤ (bathtubKernel n lam r - c₀) * (g₀ r - g r) :=
        mul_nonneg (sub_nonneg.2 hc₀_le) (sub_nonneg.2 (hg₀_r ▸ hg_r.2))
      linarith
    · have hg₀_r : g₀ r = 0 := indicator_of_notMem hmem _
      have hle_c₀ : bathtubKernel n lam r ≤ c₀ := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt
        · exact (strictMonoOn_bathtubKernel hn hlam ⟨hr_pos.le, (hlt.trans ht₀_lt).le⟩
            ⟨ht₀_pos.le, ht₀_lt.le⟩ hlt).le
        · rw [← ht₀_eq_k]
          exact (strictAntiOn_bathtubKernel hn hlam ht₀_gt.le
            (ht₀_gt.trans hgt).le hgt).le
      have hprod : 0 ≤ (bathtubKernel n lam r - c₀) * (g₀ r - g r) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle_c₀) (by rw [hg₀_r]; linarith [hg_r.1])
      linarith
  have hint_comp := setIntegral_mono_on (hfull_int.mono_set Ioc_subset_Ioi_self)
    (hθg₀_int.sub ((hg₀_int.sub hg_int_head).const_mul c₀)) measurableSet_Ioc hpointwise
  have hsub_eq : (∫ x in Ioc 0 R_max,
      (bathtubKernel n lam x * g₀ x - c₀ * (g₀ x - g x))) =
      (∫ r in Ioc 0 R_max, bathtubKernel n lam r * g₀ r) -
        c₀ * ((∫ r in Ioc 0 R_max, g₀ r) - ∫ r in Ioc 0 R_max, g r) := by
    change (∫ x in Ioc 0 R_max, (bathtubKernel n lam x * g₀ x - c₀ * (g₀ - g) x)) = _
    rw [integral_sub hθg₀_int ((hg₀_int.sub hg_int_head).const_mul c₀), integral_const_mul]
    simp only [Pi.sub_apply]
    rw [integral_sub hg₀_int hg_int_head]
  have hint_comp' : (∫ x in Ioc 0 R_max, bathtubKernel n lam x * g x) ≤
      (∫ x in Ioc 0 R_max, (bathtubKernel n lam x * g₀ x - c₀ * (g₀ x - g x))) := hint_comp
  rw [hsub_eq, hg₀_int_val, hθg₀_int_val, hint_t₀] at hint_comp'
  have hg_head_le_A : (∫ r in Ioc 0 R_max, g r) ≤ A := by
    refine (setIntegral_mono_set hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ (hg_bounds r hr).1)
      Ioc_subset_Ioi_self.eventuallySubset).trans hg_le
  have hrem_nn : 0 ≤ c₀ * (A - ∫ r in Ioc 0 R_max, g r) :=
    mul_nonneg hc₀_pos.le (sub_nonneg.2 hg_head_le_A)
  dsimp only [bathtubKernel] at hhead_le_full hint_comp' ⊢
  linarith

end Papers.arxiv_2507_20330
