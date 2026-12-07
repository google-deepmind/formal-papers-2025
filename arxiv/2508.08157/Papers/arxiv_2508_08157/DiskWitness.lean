/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.MeanFieldConsensus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Non-Atomic 2D Lebesgue Disk Curves and Mean-Field Atomlessness Witnesses

Constructs non-atomic, `W_∞`-continuous probability-measure histories supported on moving disks in
`EuclideanSpace ℝ (Fin 2)` and proves global-in-time preservation of atomlessness
(`NullSingletonClass`) along Lipschitz characteristic flows together with exponential consensus
decay for the time-delayed leader-follower mean-field models of `arXiv:2508.08157v1` (Section 1,
Theorem `\ref{1.7}` / `\eqref{pushf}`; Section 3; Section 4.2).

## Main declarations

* `uniformDisk2D`, `uniformDisk2D_compl_closedBall_eq_zero`, `noAtoms_uniformDisk2D`,
  `ball_subset_support_uniformDisk2D`, `one_le_supportPairDiam_uniformDisk2D`.
* `translatedDiskCurve`, `noAtoms_translatedDiskCurve`,
  `translatedDiskCurve_compl_closedBall_eq_zero`, `wassersteinEDist_top_translatedDiskCurve_le`,
  `isWInftyContinuousOn_translatedDiskCurve`, `one_le_supportPairDiam_translatedDiskCurve`.
* `injOn_closedBall_of_isCharacteristicFlow`, `noAtoms_map_of_injOn_closedBall`.
* `cuckerSmaleKernel`, `isLipWeightKernel_cuckerSmaleKernel`,
  `exists_nontrivial_caseOne_diskWitness_base`, `exists_nontrivial_caseTwo_diskWitness_base`,
  `exists_nontrivial_caseOne_consensus_diskWitness`,
  `exists_nontrivial_caseTwo_consensus_diskWitness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)

/-! ### 1. Normalized 2D Lebesgue Unit-Disk Probability Measure -/

private lemma volume_unitBall_fin_two_ne_zero : volume (ball (0 : Vec 2) 1) ≠ 0 := by
  rw [EuclideanSpace.volume_ball_fin_two 0 1, ENNReal.ofReal_one, one_pow, one_mul]
  exact (ENNReal.ofReal_pos.2 Real.pi_pos).ne'

private lemma volume_unitBall_fin_two_ne_top : volume (ball (0 : Vec 2) 1) ≠ ∞ := by
  rw [EuclideanSpace.volume_ball_fin_two 0 1]
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top

/-- Normalized 2D Lebesgue probability measure on `ball 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
def uniformDisk2D : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(volume (ball (0 : Vec 2) 1))⁻¹ • volume.restrict (ball (0 : Vec 2) 1),
    ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
        exact ENNReal.inv_mul_cancel volume_unitBall_fin_two_ne_zero
          volume_unitBall_fin_two_ne_top⟩⟩

/-- Coercion formula for `uniformDisk2D` as a normalized restricted Lebesgue measure. -/
theorem uniformDisk2D_def :
    (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2))) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ •
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by rfl

/-- `uniformDisk2D` vanishes outside `closedBall 0 1`. -/
theorem uniformDisk2D_compl_closedBall_eq_zero :
    (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2)))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
  rw [uniformDisk2D_def, smul_apply,
    Measure.restrict_apply isClosed_closedBall.measurableSet.compl, smul_eq_mul]
  have hempty : (closedBall (0 : Vec 2) 1)ᶜ ∩ ball 0 1 = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨hxc, hxb⟩ ↦ hxc (ball_subset_closedBall hxb)
  rw [hempty, measure_empty, mul_zero]

/-- `uniformDisk2D` is atomless (`NullSingletonClass`). -/
theorem noAtoms_uniformDisk2D :
    NullSingletonClass (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨fun x ↦ ?_⟩
  rw [uniformDisk2D_def, smul_apply, Measure.restrict_apply (measurableSet_singleton x),
    smul_eq_mul]
  have hsing : volume ({x} ∩ ball (0 : Vec 2) 1) = 0 :=
    measure_mono_null (t := closedBall x 0)
      (inter_subset_left.trans fun y hy ↦ by rw [mem_singleton_iff] at hy; simp [hy]) (by simp)
  rw [hsing, mul_zero]

/-- Every point of `ball 0 1` lies in the topological support of `uniformDisk2D`. -/
theorem ball_subset_support_uniformDisk2D :
    ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2))).support := by
  intro z hz; by_contra hz_not
  let μ : Measure (Vec 2) := (uniformDisk2D : Measure (Vec 2))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1
    (Measure.isClosed_support.isOpen_compl.inter isOpen_ball) z ⟨hz_not, hz⟩
  have hzero : μ (ball z r) = 0 :=
    measure_mono_null (fun y hy ↦ (hr_sub hy).1) Measure.measure_compl_support
  have hpos : 0 < μ (ball z r) := by
    rw [show μ = (uniformDisk2D : Measure (Vec 2)) from rfl, uniformDisk2D_def, smul_apply,
      Measure.restrict_apply isOpen_ball.measurableSet,
      inter_eq_left.2 fun y hy ↦ (hr_sub hy).2, smul_eq_mul, EuclideanSpace.volume_ball_fin_two z r]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 volume_unitBall_fin_two_ne_top)
      (ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hr_pos).ne')
        (ENNReal.ofReal_pos.2 Real.pi_pos).ne').ne'
  exact hpos.ne' hzero

private lemma half_single_pair_in_unitBall :
    ∃ x y : Vec 2, x ∈ ball (0 : Vec 2) 1 ∧ y ∈ ball (0 : Vec 2) 1 ∧ ‖x - y‖ = 1 := by
  let e₀ : Vec 2 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let xp : Vec 2 := (1 / 2 : ℝ) • e₀
  have hxp : xp ∈ ball (0 : Vec 2) 1 := by rw [mem_ball_zero_iff, norm_smul, he₀]; norm_num
  have hxm : -xp ∈ ball (0 : Vec 2) 1 := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hxp
  have hsub : xp - -xp = e₀ := by
    dsimp only [xp]; rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  exact ⟨xp, -xp, hxp, hxm, by rw [hsub, he₀]⟩

/-- The topological support of `uniformDisk2D` has diameter at least `1`. -/
theorem one_le_supportPairDiam_uniformDisk2D :
    1 ≤ supportPairDiam (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2)))
      (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨xp, xm, hxp, hxm, hdiff⟩ := half_single_pair_in_unitBall
  have hbdd : IsBoundedSupport (uniformDisk2D : Measure (Vec 2)) :=
    ⟨1, zero_le_one, uniformDisk2D_compl_closedBall_eq_zero⟩
  simpa only [hdiff] using norm_sub_le_supportPairDiam hbdd hbdd
    (ball_subset_support_uniformDisk2D hxp) (ball_subset_support_uniformDisk2D hxm)

/-! ### 2. Time-Varying Translated 2D Disk Curve -/

/-- Probability measure curve pushing `uniformDisk2D` forward along `x ↦ x + c s`. -/
def translatedDiskCurve (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(uniformDisk2D : Measure (Vec 2)).map (fun x ↦ x + c s),
    (Measure.isProbabilityMeasure_map_iff
      (continuous_id.add continuous_const).aemeasurable).2 inferInstance⟩

/-- Coercion formula for `translatedDiskCurve` as a translated pushforward of `uniformDisk2D`. -/
theorem translatedDiskCurve_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (translatedDiskCurve c s : Measure (EuclideanSpace ℝ (Fin 2))) =
      (uniformDisk2D : Measure (EuclideanSpace ℝ (Fin 2))).map (fun x ↦ x + c s) := by rfl

/-- Every slice of `translatedDiskCurve` is atomless (`NullSingletonClass`). -/
theorem noAtoms_translatedDiskCurve (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    NullSingletonClass (translatedDiskCurve c s : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have := noAtoms_uniformDisk2D
  have hf : Measurable fun x : Vec 2 ↦ x + c s := measurable_id.add_const (c s)
  refine ⟨fun y ↦ ?_⟩
  rw [translatedDiskCurve_def, Measure.map_apply hf (measurableSet_singleton y),
    show (fun x : Vec 2 ↦ x + c s) ⁻¹' {y} = {y - c s} from
      Set.ext fun x ↦ ⟨eq_sub_of_add_eq, fun h ↦ h.symm ▸ sub_add_cancel y (c s)⟩,
    measure_singleton]

/-- `translatedDiskCurve c s` vanishes outside `closedBall 0 (1 + ‖c s‖)`. -/
theorem translatedDiskCurve_compl_closedBall_eq_zero (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (translatedDiskCurve c s : Measure (EuclideanSpace ℝ (Fin 2)))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + ‖c s‖))ᶜ = 0 := by
  have hf : Measurable fun x : Vec 2 ↦ x + c s := measurable_id.add_const (c s)
  rw [translatedDiskCurve_def]
  exact map_compl_closedBall_eq_zero_of_bound uniformDisk2D_compl_closedBall_eq_zero hf fun x hx ↦
    (norm_add_le x (c s)).trans (add_le_add (mem_closedBall_zero_iff.1 hx) le_rfl)

/-- Explicit `W_∞` distance bound between two translated disk slices along `c`. -/
theorem wassersteinEDist_top_translatedDiskCurve_le
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    TauCeti.wassersteinEDist ∞ (translatedDiskCurve c s : Measure (EuclideanSpace ℝ (Fin 2)))
      (translatedDiskCurve c t : Measure (EuclideanSpace ℝ (Fin 2))) ≤
        ENNReal.ofReal ‖c s - c t‖ := by
  let f : Vec 2 → Vec 2 := fun x ↦ x + c s; let g : Vec 2 → Vec 2 := fun x ↦ x + c t
  have hf : Measurable f := measurable_id.add_const (c s)
  have hg : Measurable g := measurable_id.add_const (c t)
  let μ₀ : Measure (Vec 2) := (uniformDisk2D : Measure (Vec 2))
  have hπ : TauCeti.IsCoupling (μ₀.map fun x ↦ (f x, g x)) (μ₀.map f) (μ₀.map g) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMk hg)]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMk hg)]; rfl⟩
  rw [translatedDiskCurve_def, translatedDiskCurve_def]
  refine (TauCeti.wassersteinEDist_le hπ ∞).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hf.prodMk hg).aemeasurable,
    eLpNorm_exponent_top (measurable_edist.comp (hf.prodMk hg)).aestronglyMeasurable,
    eLpNormEssSup]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply, eNorm_eq_self, edist_dist, dist_eq_norm, f, g,
    add_sub_add_left_eq_sub, le_rfl]

/-- Continuity of `c` on `S` implies `W_∞`-continuity of `translatedDiskCurve c` on `S`. -/
theorem isWInftyContinuousOn_translatedDiskCurve {c : ℝ → EuclideanSpace ℝ (Fin 2)} {S : Set ℝ}
    (hc : ContinuousOn c S) : IsWInftyContinuousOn (translatedDiskCurve c) S := by
  rw [isWInftyContinuousOn_iff]
  refine ⟨fun t _ ↦ ⟨1 + ‖c t‖, by positivity, translatedDiskCurve_compl_closedBall_eq_zero c t⟩,
    fun t ht ↦ ?_⟩
  have hsub : ContinuousWithinAt (fun s ↦ ‖c s - c t‖) S t :=
    ((hc t ht).sub continuousWithinAt_const).norm
  have hlim : Tendsto (fun s ↦ ENNReal.ofReal ‖c s - c t‖) (𝓝[S] t) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) (fun s ↦ wassersteinEDist_top_translatedDiskCurve_le c s t)

/-- Every slice of `translatedDiskCurve` has support diameter at least `1`. -/
theorem one_le_supportPairDiam_translatedDiskCurve (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    1 ≤ supportPairDiam (translatedDiskCurve c s : Measure (EuclideanSpace ℝ (Fin 2)))
      (translatedDiskCurve c s : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let μ : Measure (Vec 2) := (translatedDiskCurve c s : Measure (Vec 2))
  have hf : Measurable fun x : Vec 2 ↦ x + c s := measurable_id.add_const (c s)
  have hsupp_map : ∀ z ∈ (uniformDisk2D : Measure (Vec 2)).support, z + c s ∈ μ.support := by
    have hcl : IsClosed ((fun x : Vec 2 ↦ x + c s) ⁻¹' μ.support) :=
      Measure.isClosed_support.preimage (continuous_id.add continuous_const)
    have hnull : (uniformDisk2D : Measure (Vec 2))
        ((fun x : Vec 2 ↦ x + c s) ⁻¹' μ.support)ᶜ = 0 := by
      change (uniformDisk2D : Measure (Vec 2)) ((fun x : Vec 2 ↦ x + c s) ⁻¹' μ.supportᶜ) = 0
      rw [← Measure.map_apply hf Measure.isClosed_support.measurableSet.compl,
        ← translatedDiskCurve_def]
      exact Measure.measure_compl_support
    exact fun z hz ↦ Measure.support_subset_of_isClosed hcl hnull hz
  obtain ⟨xp, xm, hxp, hxm, hdiff⟩ := half_single_pair_in_unitBall
  have hbdd : IsBoundedSupport μ :=
    ⟨1 + ‖c s‖, by positivity, translatedDiskCurve_compl_closedBall_eq_zero c s⟩
  simpa only [add_sub_add_right_eq_sub, hdiff] using norm_sub_le_supportPairDiam hbdd hbdd
    (hsupp_map xp (ball_subset_support_uniformDisk2D hxp))
    (hsupp_map xm (ball_subset_support_uniformDisk2D hxm))

/-! ### 3. Preservation of Atomlessness Along Lipschitz Characteristic Flows -/

private lemma mem_closedBall_of_isCharacteristicFlow {d : ℕ} {v : ℝ → Vec d → Vec d} {T R : ℝ}
    {X : ℝ → Vec d → Vec d} (hX : IsCharacteristicFlow v T X) (hR : 0 ≤ R)
    (hv_inward : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, R < ‖x‖ → inner ℝ (v t x) x ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closedBall (0 : Vec d) R, X t x ∈ closedBall (0 : Vec d) R := by
  obtain ⟨hX0, hXc, hXd, _⟩ := (isCharacteristicFlow_iff ..).1 hX
  intro t ht x hx; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simpa only [hX0 x] using hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  let f : ℝ → Vec d := fun s ↦ X s x
  have hfc : ContinuousOn f (Icc 0 t) := (hXc x).mono (Icc_subset_Ico_right ht.2)
  by_contra! h_gt; let g : ℝ → Vec d := fun s ↦ f (projIcc 0 t ht.1 s)
  have hgc : Continuous g := hfc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projIcc 0 t ht.1 s).2
  let B : Set ℝ := Icc 0 t ∩ (fun r ↦ ‖g r‖) ⁻¹' Iic R
  have hB_bdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1.2⟩
  have h0B : (0 : ℝ) ∈ B := ⟨left_mem_Icc.2 ht.1, by
    simpa only [mem_preimage, mem_Iic, g, projIcc_of_mem ht.1 (left_mem_Icc.2 ht.1), f, hX0 x]
      using hx⟩
  set s₀ : ℝ := sSup B
  have hs₀ : s₀ ∈ B := (isClosed_Icc.inter (isClosed_Iic.preimage hgc.norm)).csSup_mem
    ⟨0, h0B⟩ hB_bdd
  have hs₀_norm : ‖f s₀‖ ≤ R := by
    simpa only [mem_preimage, mem_Iic, g, projIcc_of_mem ht.1 hs₀.1] using hs₀.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun heq ↦ by rw [heq] at hs₀_norm; linarith
  have hf_deriv : ∀ s ∈ Ioo s₀ t, HasDerivAt f (v s (f s)) s := fun s hs ↦
    (hXd x s ⟨(hs₀.1.1.trans_lt hs.1).le, hs.2.trans ht.2⟩).hasDerivAt
      (Ici_mem_nhds (hs₀.1.1.trans_lt hs.1))
  have hsq : ‖f t‖ ^ 2 ≤ ‖f s₀‖ ^ 2 := antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
    ((hfc.norm.pow 2).mono (Icc_subset_Icc hs₀.1.1 le_rfl))
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hf_deriv s hs).norm_sq.differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have hs0 : 0 < s := hs₀.1.1.trans_lt hs.1
      have hgt_s : R < ‖f s‖ := by
        by_contra! hle
        exact (le_csSup hB_bdd ⟨⟨hs0.le, hs.2.le⟩, by
          simpa only [mem_preimage, mem_Iic, g, projIcc_of_mem ht.1 ⟨hs0.le, hs.2.le⟩]
            using hle⟩).not_gt hs.1
      rw [show ((fun r ↦ ‖f r‖) ^ 2) = fun r ↦ ‖f r‖ ^ 2 from rfl,
        (hf_deriv s hs).norm_sq.deriv, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (hv_inward s ⟨hs0, hs.2.trans ht.2⟩ (f s) hgt_s))
    ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  nlinarith [norm_nonneg (f s₀)]

private lemma inner_sub_self_nonpos {d : ℕ} {R : ℝ} {x z : Vec d} (hR : 0 ≤ R) (hx : R < ‖x‖)
    (hz : ‖z‖ ≤ R) : inner ℝ (z - x) x ≤ 0 := by
  have hcs := (real_inner_le_norm z x).trans (mul_le_mul_of_nonneg_right hz (hR.trans_lt hx).le)
  rw [inner_sub_left, real_inner_self_eq_norm_sq]; nlinarith [hR.trans_lt hx]

private lemma inner_kernelIntegral_nonpos {d : ℕ} {w : Vec d → Vec d → ℝ}
    (hw : IsWeightKernel w) {R : ℝ} (hR : 0 ≤ R) {α : Measure (Vec d)} [IsProbabilityMeasure α]
    (hα : α (closedBall (0 : Vec d) R)ᶜ = 0) {x : Vec d} (hx : R < ‖x‖) :
    inner ℝ (∫ z, w x z • (z - x) ∂α) x ≤ 0 := by
  have hint : Integrable (fun z ↦ w x z • (z - x)) α :=
    IsBoundedSupport.integrable_of_continuous ⟨R, hR, hα⟩
      ((hw.continuous.comp (continuous_const.prodMk continuous_id)).smul
        (continuous_id.sub continuous_const))
  rw [real_inner_comm]; change innerSL ℝ x (∫ z, w x z • (z - x) ∂α) ≤ 0
  rw [← (innerSL ℝ x).integral_comp_comm hint]; refine integral_nonpos_of_ae ?_
  filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero hα] with z hz
  change inner ℝ x (w x z • (z - x)) ≤ 0; rw [real_inner_comm, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (hw.pos x z).le (inner_sub_self_nonpos hR hx hz)

/-- **Characteristic-flow injectivity on an invariant closed ball**: if `X` is a characteristic
flow of a jointly continuous velocity field `v` on `[0, T)` that is spatially `K`-Lipschitz on
`closedBall 0 R` and maps `closedBall 0 R` into itself, then `X t` is injective on `closedBall 0 R`
for every `t ∈ [0, T)`. -/
theorem injOn_closedBall_of_isCharacteristicFlow {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T R K : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsCharacteristicFlow v T X) (hK : 0 ≤ K)
    (hv_cont : ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ))
    (hv_lip : ∀ t ∈ Ico 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖v t x - v t y‖ ≤ K * ‖x - y‖)
    (hX_ball : ∀ t ∈ Ico 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      X t x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∀ t ∈ Ico 0 T, Set.InjOn (X t) (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  obtain ⟨hX0, hXc, hXd, _⟩ := (isCharacteristicFlow_iff ..).1 hX
  intro t ht x hx y hy hxy
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simpa only [hX0] using hxy
  let u : ℝ → ℝ := fun s ↦ ‖X (t - s) x - X (t - s) y‖
  have hsub_mem : ∀ s ∈ Icc 0 t, t - s ∈ Ico 0 T := fun s hs ↦
    ⟨sub_nonneg.2 hs.2, (sub_le_self t hs.1).trans_lt ht.2⟩
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (((hXc x).comp (continuous_const.sub continuous_id).continuousOn hsub_mem).sub
      ((hXc y).comp (continuous_const.sub continuous_id).continuousOn hsub_mem)).norm
  have hineq : ∀ r ∈ Icc 0 t, u r ≤ 0 + ∫ s in (0 : ℝ)..r, (K * u s + 0) := fun r hr ↦ by
    let g : ℝ → Vec d := fun τ ↦ X τ x - X τ y
    let g' : ℝ → Vec d := fun τ ↦ v τ (X τ x) - v τ (X τ y)
    have htr_sub : Icc (t - r) t ⊆ Ico 0 T := fun τ hτ ↦
      ⟨(sub_nonneg.2 hr.2).trans hτ.1, hτ.2.trans_lt ht.2⟩
    have hg'_cont : ContinuousOn g' (Icc (t - r) t) :=
      ((hv_cont.comp (continuousOn_id.prodMk (hXc x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).sub
        (hv_cont.comp (continuousOn_id.prodMk (hXc y)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)).mono htr_sub
    have htr_le : t - r ≤ t := sub_le_self t hr.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htr_le
      (((hXc x).sub (hXc y)).mono htr_sub)
      (fun τ hτ ↦ by
        have hτ0 : 0 < τ := (sub_nonneg.2 hr.2).trans_lt hτ.1
        have hτ_m : τ ∈ Ico 0 T := ⟨hτ0.le, hτ.2.trans ht.2⟩
        exact ((hXd x τ hτ_m).hasDerivAt (Ici_mem_nhds hτ0)).sub
          ((hXd y τ hτ_m).hasDerivAt (Ici_mem_nhds hτ0)))
      ((hg'_cont.mono (by rw [uIcc_of_le htr_le])).intervalIntegrable)
    have hg_eq : g (t - r) = -∫ τ in (t - r)..t, g' τ := by
      change ∫ τ in (t - r)..t, g' τ = g t - g (t - r) at hftc
      rw [show g t = 0 from sub_eq_zero.2 hxy, zero_sub] at hftc
      exact neg_eq_iff_eq_neg.1 hftc.symm
    have hnorm_int : u r ≤ ∫ τ in (t - r)..t, ‖g' τ‖ := by
      change ‖g (t - r)‖ ≤ _; rw [hg_eq, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm htr_le
    have hcomp : (∫ s in (0 : ℝ)..r, ‖g' (t - s)‖) = ∫ τ in (t - r)..t, ‖g' τ‖ := by
      simpa only [sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun τ ↦ ‖g' τ‖) t (a := 0) (b := r)
    have hgl_int : IntervalIntegrable (fun s ↦ ‖g' (t - s)‖) volume 0 r :=
      (((hg'_cont.comp (continuous_const.sub continuous_id).continuousOn fun s (hs : s ∈ Icc 0 r) ↦
        ⟨sub_le_sub_left hs.2 t, sub_le_self t hs.1⟩).norm).mono
        (by rw [uIcc_of_le hr.1])).intervalIntegrable
    have hKu_int : IntervalIntegrable (fun s ↦ K * u s + 0) volume 0 r :=
      (((continuousOn_const.mul hu_cont).add continuousOn_const).mono
        (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
    rw [zero_add]; rw [← hcomp] at hnorm_int
    exact hnorm_int.trans <| intervalIntegral.integral_mono_on hr.1 hgl_int hKu_int fun s hs ↦ by
      have hts : t - s ∈ Ico 0 T := hsub_mem s ⟨hs.1, hs.2.trans hr.2⟩
      simpa only [g', u, add_zero] using
        hv_lip (t - s) hts _ (hX_ball (t - s) hts x hx) _ (hX_ball (t - s) hts y hy)
  have hgr := integral_gronwall_le hK ht.1 hu_cont continuousOn_const hineq t ⟨ht.1, le_rfl⟩
  simp only [zero_mul, mul_zero, intervalIntegral.integral_zero, add_zero, u, sub_self, hX0] at hgr
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hgr)

/-- Pushing forward an atomless measure supported on `closedBall 0 R` along a continuous map that
is injective on `closedBall 0 R` preserves `NullSingletonClass`. -/
theorem noAtoms_map_of_injOn_closedBall {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hR : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) (hμ : NullSingletonClass μ)
    (hf : Continuous f) (hinj : Set.InjOn f (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :
    NullSingletonClass (μ.map f) := by
  have : NullSingletonClass μ := hμ
  refine ⟨fun z ↦ ?_⟩; rw [Measure.map_apply hf.measurable (measurableSet_singleton z)]
  have hsub : f ⁻¹' {z} ⊆ (f ⁻¹' {z} ∩ closedBall (0 : Vec d) R) ∪ (closedBall 0 R)ᶜ :=
    fun x hx ↦ by by_cases hxB : x ∈ closedBall (0 : Vec d) R; exacts [Or.inl ⟨hx, hxB⟩, Or.inr hxB]
  have hss : (f ⁻¹' {z} ∩ closedBall (0 : Vec d) R).Subsingleton := fun x hx y hy ↦
    hinj hx.2 hy.2 (hx.1.trans hy.1.symm)
  exact measure_mono_null hsub (measure_union_null (hss.measure_zero μ) hR)

private lemma noAtoms_map_of_isCharacteristicFlow {d : ℕ} {μ₀ : Measure (Vec d)}
    {v : ℝ → Vec d → Vec d} {T R K t : ℝ} {X : ℝ → Vec d → Vec d}
    (hX : IsCharacteristicFlow v T X) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hμ₀_R : μ₀ (closedBall (0 : Vec d) R)ᶜ = 0) (hμ₀ : NullSingletonClass μ₀)
    (hv_cont : ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ))
    (hv_lip : ∀ s ∈ Ico 0 T, ∀ x ∈ closedBall (0 : Vec d) R, ∀ y ∈ closedBall (0 : Vec d) R,
      ‖v s x - v s y‖ ≤ K * ‖x - y‖)
    (hv_inward : ∀ s ∈ Ioo 0 T, ∀ x : Vec d, R < ‖x‖ → inner ℝ (v s x) x ≤ 0)
    (ht : t ∈ Ico 0 T) : NullSingletonClass (μ₀.map (X t)) :=
  noAtoms_map_of_injOn_closedBall hμ₀_R hμ₀ (hX.2.2.2 t ht)
    (injOn_closedBall_of_isCharacteristicFlow hX hK hv_cont hv_lip
      (mem_closedBall_of_isCharacteristicFlow hX hR hv_inward) t ht)

/-! ### 4. Concrete Cucker--Smale Kernels and Non-Atomic Global Mean-Field Witnesses -/

/-- Non-constant Cucker--Smale interaction weight kernel `(a + ‖x - y‖ ^ 2)⁻¹` on `ℝ^d`. -/
def cuckerSmaleKernel {d : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ := (a + ‖x - y‖ ^ 2)⁻¹

/-- Definitional unfolding of `cuckerSmaleKernel`. -/
theorem cuckerSmaleKernel_def {d : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel a x y = (a + ‖x - y‖ ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `cuckerSmaleKernel`. -/
@[simp, grind =]
theorem cuckerSmaleKernel_apply {d : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel a x y = (a + ‖x - y‖ ^ 2)⁻¹ := by rfl

/-- For `a ≥ 1`, `cuckerSmaleKernel a` is a `2`-Lipschitz bounded weight kernel on `ℝ^d`. -/
theorem isLipWeightKernel_cuckerSmaleKernel {d : ℕ} {a : ℝ} (ha : 1 ≤ a) :
    IsLipWeightKernel (cuckerSmaleKernel (d := d) a) 2 := by
  rw [isLipWeightKernel_iff]
  refine ⟨LipschitzWith.of_dist_le_mul fun p q ↦ ?_,
    fun x y ↦ inv_pos.2 (by linarith [sq_nonneg ‖x - y‖]),
    1, fun x y ↦ inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x - y‖])⟩
  rw [Real.dist_eq, uncurry_apply_pair, uncurry_apply_pair, cuckerSmaleKernel_apply,
    cuckerSmaleKernel_apply]
  set r₁ : ℝ := ‖p.1 - p.2‖; set r₂ : ℝ := ‖q.1 - q.2‖
  have hr₁ : 0 ≤ r₁ := norm_nonneg _; have hr₂ : 0 ≤ r₂ := norm_nonneg _
  have hd₁ : 0 < a + r₁ ^ 2 := by linarith [sq_nonneg r₁]
  have hd₂ : 0 < a + r₂ ^ 2 := by linarith [sq_nonneg r₂]
  have hid : (a + r₁ ^ 2)⁻¹ - (a + r₂ ^ 2)⁻¹ =
      (r₂ - r₁) * ((r₁ + r₂) / ((a + r₁ ^ 2) * (a + r₂ ^ 2))) := by field_simp; ring
  have hfrac : |(r₁ + r₂) / ((a + r₁ ^ 2) * (a + r₂ ^ 2))| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (add_nonneg hr₁ hr₂) (mul_pos hd₁ hd₂).le),
      div_le_one (mul_pos hd₁ hd₂)]
    have hprod : (1 + r₁ ^ 2) * (1 + r₂ ^ 2) ≤ (a + r₁ ^ 2) * (a + r₂ ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith [sq_nonneg (r₁ - 1), sq_nonneg (r₂ - 1), sq_nonneg r₁, sq_nonneg r₂]
  have hdiff : |r₂ - r₁| ≤ 2 * dist p q := by
    rw [abs_sub_comm]
    have h1 : |r₁ - r₂| ≤ ‖(p.1 - p.2) - (q.1 - q.2)‖ := abs_norm_sub_norm_le _ _
    have h2 : ‖(p.1 - p.2) - (q.1 - q.2)‖ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
      rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel]; exact norm_sub_le _ _
    have h3 : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_left _ _
    have h4 : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_right _ _
    linarith
  rw [hid, abs_mul]
  exact (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)).trans <| by simpa using hdiff

private lemma shifted_isNarrowBoundedContOn {γ g : ℝ → Prob 2} {τ T T' R : ℝ}
    (hτ : 0 ≤ τ) (hT' : 0 < T') (hTT' : T ≤ T') (hR : 0 ≤ R)
    (hg_c : ContinuousOn g (Icc (-τ) 0)) (hγ_init : ∀ s ∈ Icc (-τ) 0, γ s = g s)
    (hγ_c : ContinuousOn γ (Ico 0 T'))
    (hγ_b : ∀ s ≥ -τ, (γ s : Measure (Vec 2)) (closedBall (0 : Vec 2) R)ᶜ = 0) :
    IsNarrowBoundedContOn (fun s ↦ γ (s - τ)) (Ico 0 T) :=
  ⟨(continuousOn_glue_Icc_Ico hτ hT' (hg_c.congr hγ_init) hγ_c).comp
      (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hτ, hTT']⟩,
    R, hR, fun s hs ↦ hγ_b (s - τ) (by linarith [hs.1])⟩

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)` for the hybrid mean-field
system with `m = 2` leaders, distinct positive delays `τ₁ = 1` and `τ₂ = 2`, distinct non-constant
Cucker--Smale kernels, and a moving non-atomic Lebesgue disk history `g`, producing a global
atomless follower solution with initial diameter at least `1`. -/
theorem exists_nontrivial_caseOne_diskWitness_base :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ψ := cuckerSmaleKernel (d := 2) 1; let φ := cuckerSmaleKernel (d := 2) 2
    let ρ := cuckerSmaleKernel (d := 2) 3
    let y₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s ↦ ((i : ℝ) + s) • e₀
    let g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      translatedDiskCurve fun s ↦ (-s) • e₁
    IsLipWeightKernel ψ 2 ∧ IsLipWeightKernel φ 2 ∧ IsLipWeightKernel ρ 2 ∧
    (∀ i, ContinuousOn (y₀ i) (Icc (-1) 0)) ∧ IsWInftyContinuousOn g (Icc (-2) 0) ∧
    ∃ (y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))),
      (∀ T > 0, IsCaseOneSol ψ φ ρ 1 2 y₀ g T y ν ∧ (∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T)) ∧
        IsWInftyContinuousOn ν (Ico 0 T) ∧ IsUniformCompactSupport ν (Ico (-2) T)) ∧
      (∀ t ≥ 0, NullSingletonClass (ν t : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      1 ≤ caseOneDiam y ν 0 := by
  intro e₀ e₁ ψ φ ρ y₀ g
  have hψ := isLipWeightKernel_cuckerSmaleKernel (d := 2) (a := 1) le_rfl
  have hφ := isLipWeightKernel_cuckerSmaleKernel (d := 2) (a := 2) (by norm_num)
  have hρ := isLipWeightKernel_cuckerSmaleKernel (d := 2) (a := 3) (by norm_num)
  have hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-1) 0) := fun _ ↦
    ((continuous_const.add continuous_id).smul continuous_const).continuousOn
  have hg : IsWInftyContinuousOn g (Icc (-2) 0) :=
    isWInftyContinuousOn_translatedDiskCurve (continuous_id.neg.smul continuous_const).continuousOn
  have hg_nb := hg.isNarrowBoundedContOn_of_isCompact isCompact_Icc
  let R₀ : ℝ := max (supportWindowRadius (fun s ↦ (g s : Measure (Vec 2))) (Icc (-2) 0))
    (leaderInitRadius 1 y₀)
  have hR₀ : 0 ≤ R₀ := le_max_of_le_left (supportWindowRadius_nonneg _ _)
  obtain ⟨y, ν, X, hν_ball0, hall⟩ := exists_global_caseOneSol hψ hφ hρ
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) hy₀ hg_nb
  have hν_ball : ∀ s ≥ -2, (ν s : Measure (Vec 2)) (closedBall (0 : Vec 2) R₀)ᶜ = 0 := fun s hs ↦
    (lt_or_ge s 0).elim (fun hs0 ↦ by
      rw [(hall 1 one_pos).1.2.2 s ⟨hs, hs0.le⟩]
      exact measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
        (le_max_left _ _))) (compl_closedBall_supportWindowRadius hg_nb.isUniformCompactSupport
          ⟨hs, hs0.le⟩)) (hν_ball0 s)
  refine ⟨hψ, hφ, hρ, hy₀, hg, y, ν,
    fun T hT ↦ ⟨(hall T hT).1, (hall T hT).2.1, (hall T hT).2.2.1, (hall T hT).2.2.2.1⟩,
    fun t ht ↦ ?_, ?_⟩
  · let T : ℝ := t + 1; let T' : ℝ := t + 2
    have hT : 0 < T := by dsimp only [T]; linarith
    have hT' : 0 < T' := by dsimp only [T']; linarith
    have hTT' : T ≤ T' := by dsimp only [T, T']; linarith
    obtain ⟨hsol, _, _, _, hchar, hpush⟩ := hall T hT; obtain ⟨hsol', _, _, _, _, _⟩ := hall T' hT'
    have hy_bd : ∀ j, ∀ s ∈ Icc (-1) T, ‖y j s‖ ≤ R₀ := fun j s hs ↦
      (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel zero_le_one hy₀ hsol'.1 j s
        ⟨hs.1, by dsimp only [T, T'] at hs ⊢; linarith [hs.2]⟩).trans (le_max_right _ _)
    have hlip := (caseOneVel_lipschitz_and_bounded (T := T) hφ hρ zero_le_one zero_le_two hR₀
      (fun s hs ↦ hν_ball s hs.1) hy_bd).1
    have hv_cont : ContinuousOn
        (uncurry (caseOneVel φ ρ 1 2 y fun s ↦ (ν s : Measure (Vec 2)))) (Ico 0 T ×ˢ univ) := by
      have hc1 := continuousOn_kernelIntegral hφ (shifted_isNarrowBoundedContOn zero_le_two
        hT' hTT' hR₀ hg_nb.continuousOn hsol'.2.2 hsol'.2.1.1 hν_ball)
      have hc2 := continuousOn_avg_kernel hρ.isWeightKernel.continuous (τ := 1) (y := y)
        (S := Ico 0 T) fun j ↦ (hsol'.1.1 j).comp
          (continuous_fst.sub continuous_const).continuousOn
          fun q hq ↦ ⟨by linarith [hq.1.1], by dsimp only [T, T'] at hq ⊢; linarith [hq.1.2]⟩
      refine (hc1.add hc2).congr ?_; rintro ⟨s, z⟩ _
      rw [Pi.add_apply, uncurry_apply_pair, uncurry_apply_pair, uncurry_apply_pair, caseOneVel_def]
    have ht_mem : t ∈ Ico 0 T := ⟨ht, by dsimp only [T]; linarith⟩
    rw [hpush t ht_mem]
    refine noAtoms_map_of_isCharacteristicFlow hchar hR₀
      (by have := kernelInfNorm_nonneg φ; positivity) (hν_ball 0 (by norm_num))
      (hsol.2.2 0 ⟨by norm_num, le_rfl⟩ ▸ noAtoms_translatedDiskCurve _ 0) hv_cont
      (fun s hs x hx x' hx' ↦ hlip s ⟨hs.1, hs.2.le⟩ x hx x' hx') (fun s hs x hx ↦ ?_) ht_mem
    rw [caseOneVel_def, inner_add_left]
    refine add_nonpos (inner_kernelIntegral_nonpos hφ.isWeightKernel hR₀
      (hν_ball (s - 2) (by linarith [hs.1])) hx) ?_
    rw [real_inner_smul_left, sum_inner]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonpos fun j _ ↦ by
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (hρ.isWeightKernel.pos _ _).le
          (inner_sub_self_nonpos hR₀ hx (hy_bd j (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩)))
  · rw [caseOneDiam_def, (hall 1 one_pos).1.2.2 0 ⟨by norm_num, le_rfl⟩]
    exact (one_le_supportPairDiam_translatedDiskCurve _ 0).trans (le_max_left _ _)

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)` for the macroscopic mean-field
system with distinct positive delays `τ₁ = 1` and `τ₂ = 2`, distinct non-constant Cucker--Smale
kernels, and two moving non-atomic Lebesgue disk histories `f` and `g`, producing global atomless
leader and follower solutions with initial diameter at least `1`. -/
theorem exists_nontrivial_caseTwo_diskWitness_base :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ψ := cuckerSmaleKernel (d := 2) 1; let φ := cuckerSmaleKernel (d := 2) 2
    let ρ := cuckerSmaleKernel (d := 2) 3
    let f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      translatedDiskCurve fun s ↦ (s + 2) • e₀
    let g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      translatedDiskCurve fun s ↦ (-s) • e₁
    IsLipWeightKernel ψ 2 ∧ IsLipWeightKernel φ 2 ∧ IsLipWeightKernel ρ 2 ∧
    IsWInftyContinuousOn f (Icc (-1) 0) ∧ IsWInftyContinuousOn g (Icc (-2) 0) ∧
    ∃ (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))),
      (∀ T > 0, IsCaseTwoSol ψ φ ρ 1 2 f g T μ ν ∧
        IsWInftyContinuousOn μ (Ico 0 T) ∧ IsWInftyContinuousOn ν (Ico 0 T) ∧
        IsUniformCompactSupport μ (Ico (-1) T) ∧ IsUniformCompactSupport ν (Ico (-2) T)) ∧
      (∀ t ≥ 0, NullSingletonClass (μ t : Measure (EuclideanSpace ℝ (Fin 2))) ∧
        NullSingletonClass (ν t : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      1 ≤ caseTwoDiam μ ν 0 := by
  intro e₀ e₁ ψ φ ρ f g
  have hψ := isLipWeightKernel_cuckerSmaleKernel (d := 2) (a := 1) le_rfl
  have hφ := isLipWeightKernel_cuckerSmaleKernel (d := 2) (a := 2) (by norm_num)
  have hρ := isLipWeightKernel_cuckerSmaleKernel (d := 2) (a := 3) (by norm_num)
  have hf : IsWInftyContinuousOn f (Icc (-1) 0) := isWInftyContinuousOn_translatedDiskCurve
    ((continuous_id.add continuous_const).smul continuous_const).continuousOn
  have hg : IsWInftyContinuousOn g (Icc (-2) 0) :=
    isWInftyContinuousOn_translatedDiskCurve (continuous_id.neg.smul continuous_const).continuousOn
  have hf_nb := hf.isNarrowBoundedContOn_of_isCompact isCompact_Icc
  have hg_nb := hg.isNarrowBoundedContOn_of_isCompact isCompact_Icc
  let R₁ : ℝ := supportWindowRadius (fun s ↦ (f s : Measure (Vec 2))) (Icc (-1) 0)
  let R₂ : ℝ := max R₁ (supportWindowRadius (fun s ↦ (g s : Measure (Vec 2))) (Icc (-2) 0))
  have hR₁ : 0 ≤ R₁ := supportWindowRadius_nonneg _ _
  have hR₂ : 0 ≤ R₂ := hR₁.trans (le_max_left _ _)
  obtain ⟨μ, ν, X, Z, hμ_ball, hν_ball, hall⟩ := exists_global_caseTwoSol hψ hφ hρ
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) hf_nb hg_nb
  refine ⟨hψ, hφ, hρ, hf, hg, μ, ν,
    fun T hT ↦ ⟨(hall T hT).1, (hall T hT).2.1, (hall T hT).2.2.1,
      (hall T hT).2.2.2.1, (hall T hT).2.2.2.2.1⟩,
    fun t ht ↦ ?_, ?_⟩
  · let T : ℝ := t + 1; let T' : ℝ := t + 2
    have hT : 0 < T := by dsimp only [T]; linarith
    have hT' : 0 < T' := by dsimp only [T']; linarith
    have hTT' : T ≤ T' := by dsimp only [T, T']; linarith
    obtain ⟨hsol, _, _, _, _, hcharX, hcharZ, hpushX, hpushZ⟩ := hall T hT
    obtain ⟨hsol', _, _, _, _, _, _, _, _⟩ := hall T' hT'
    have hvel := caseTwoVel_lipschitz_and_bounded (T := T) hψ hφ hρ zero_le_one zero_le_two
      (fun s hs ↦ hμ_ball s hs.1) (fun s hs ↦ hν_ball s hs.1)
    have hμ_sh := shifted_isNarrowBoundedContOn zero_le_one hT' hTT' hR₁ hf_nb.continuousOn
      hsol'.2.2.1 hsol'.1.1 hμ_ball
    have hν_sh := shifted_isNarrowBoundedContOn zero_le_two hT' hTT' hR₂ hg_nb.continuousOn
      hsol'.2.2.2 hsol'.2.1.1 hν_ball
    have hu_cont : ContinuousOn
        (uncurry (caseTwoLeaderVel ψ 1 fun s ↦ (μ s : Measure (Vec 2)))) (Ico 0 T ×ˢ univ) := by
      refine (continuousOn_kernelIntegral hψ hμ_sh).congr ?_; rintro ⟨s, x⟩ _
      rw [uncurry_apply_pair, uncurry_apply_pair, caseTwoLeaderVel_def]
    have hv_cont : ContinuousOn
        (uncurry (caseTwoFollowerVel φ ρ 1 2 (fun s ↦ (μ s : Measure (Vec 2)))
          fun s ↦ (ν s : Measure (Vec 2)))) (Ico 0 T ×ˢ univ) := by
      refine ((continuousOn_kernelIntegral hφ hν_sh).add
        (continuousOn_kernelIntegral hρ hμ_sh)).congr ?_; rintro ⟨s, z⟩ _
      rw [Pi.add_apply, uncurry_apply_pair, uncurry_apply_pair, uncurry_apply_pair,
        caseTwoFollowerVel_def]
    have ht_mem : t ∈ Ico 0 T := ⟨ht, by dsimp only [T]; linarith⟩
    have hKb := kernelBound_nonneg ψ φ ρ
    refine ⟨?_, ?_⟩
    · rw [hpushX t ht_mem]
      exact noAtoms_map_of_isCharacteristicFlow hcharX hR₁ (by positivity)
        (hμ_ball 0 (by norm_num)) (hsol.2.2.1 0 ⟨by norm_num, le_rfl⟩ ▸ noAtoms_translatedDiskCurve
          _ 0) hu_cont (fun s hs x hx x' hx' ↦ hvel.1 s ⟨hs.1, hs.2.le⟩ x hx x' hx')
        (fun s hs x hx ↦ by
          rw [caseTwoLeaderVel_def]
          exact inner_kernelIntegral_nonpos hψ.isWeightKernel hR₁
            (hμ_ball (s - 1) (by linarith [hs.1])) hx) ht_mem
    · rw [hpushZ t ht_mem]
      exact noAtoms_map_of_isCharacteristicFlow hcharZ hR₂ (by positivity)
        (hν_ball 0 (by norm_num)) (hsol.2.2.2 0 ⟨by norm_num, le_rfl⟩ ▸ noAtoms_translatedDiskCurve
          _ 0) hv_cont (fun s hs z hz z' hz' ↦ hvel.2.1 s ⟨hs.1, hs.2.le⟩ z hz z' hz')
        (fun s hs z hz ↦ by
          rw [caseTwoFollowerVel_def, inner_add_left]
          exact add_nonpos
            (inner_kernelIntegral_nonpos hφ.isWeightKernel hR₂
              (hν_ball (s - 2) (by linarith [hs.1])) hz)
            (inner_kernelIntegral_nonpos hρ.isWeightKernel hR₂
              (measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall
                (le_max_left _ _))) (hμ_ball (s - 1) (by linarith [hs.1]))) hz)) ht_mem
  · rw [caseTwoDiam_def, (hall 1 one_pos).1.2.2.2 0 ⟨by norm_num, le_rfl⟩]
    exact (one_le_supportPairDiam_translatedDiskCurve _ 0).trans (le_max_left _ _)

/-- Full non-atomic intended-domain witness in `EuclideanSpace ℝ (Fin 2)` for the hybrid mean-field
well-posedness and exponential consensus theorem (`m = 2`, distinct positive delays `τ₁ = 1` and
`τ₂ = 2`, distinct non-constant Cucker--Smale kernels, moving non-atomic Lebesgue disk history `g`,
global atomlessness `NullSingletonClass` for all `t ≥ 0`, initial diameter `≥ 1`, and global
exponential consensus decay). -/
theorem exists_nontrivial_caseOne_consensus_diskWitness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ψ := cuckerSmaleKernel (d := 2) 1; let φ := cuckerSmaleKernel (d := 2) 2
    let ρ := cuckerSmaleKernel (d := 2) 3
    let y₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s ↦ ((i : ℝ) + s) • e₀
    let g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      translatedDiskCurve fun s ↦ (-s) • e₁
    ∃ (y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) (γ : ℝ),
      0 < γ ∧
      (∀ T > 0, IsCaseOneSol ψ φ ρ 1 2 y₀ g T y ν ∧ (∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T)) ∧
        IsWInftyContinuousOn ν (Ico 0 T) ∧ IsUniformCompactSupport ν (Ico (-2) T)) ∧
      (∀ t ≥ 0, NullSingletonClass (ν t : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      1 ≤ caseOneDiam y ν 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        caseOneDiam y ν t ≤
          Real.exp (-γ * (t - 2 * max (1 : ℝ) 2)) * caseOneNativeInitDiam 1 2 y₀ g := by
  intro e₀ e₁ ψ φ ρ y₀ g
  obtain ⟨hψ, hφ, hρ, hy₀, hg, y, ν, hall, hatom, hd0⟩ := exists_nontrivial_caseOne_diskWitness_base
  let R₀ : ℝ := max (supportWindowRadius (fun s ↦ (g s : Measure (Vec 2))) (Icc (-2) 0))
    (leaderInitRadius 1 y₀)
  refine ⟨y, ν, particleConsensusRate ψ φ ρ 1 2 R₀,
    particleConsensusRate_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel
      (by norm_num) (le_max_of_le_left (supportWindowRadius_nonneg _ _)),
    hall, hatom, hd0, fun t ht ↦ ?_⟩
  obtain ⟨hsol, _, _, hsupp⟩ := hall (t + 1) (by linarith)
  exact (caseOne_consensus_decay_of_isCaseOneSol hψ hφ hρ zero_le_one zero_le_two (by linarith)
    hy₀ hg hsol hsupp).2 t ⟨ht, by linarith⟩

/-- Full non-atomic intended-domain witness in `EuclideanSpace ℝ (Fin 2)` for the macroscopic
coupled mean-field well-posedness and exponential consensus theorem (distinct positive delays
`τ₁ = 1` and `τ₂ = 2`, distinct non-constant Cucker--Smale kernels, moving non-atomic Lebesgue disk
histories `f` and `g`, global atomlessness `NullSingletonClass` of both `μ t` and `ν t` for all
`t ≥ 0`, initial diameter `≥ 1`, and global exponential consensus decay). -/
theorem exists_nontrivial_caseTwo_consensus_diskWitness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ψ := cuckerSmaleKernel (d := 2) 1; let φ := cuckerSmaleKernel (d := 2) 2
    let ρ := cuckerSmaleKernel (d := 2) 3
    let f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      translatedDiskCurve fun s ↦ (s + 2) • e₀
    let g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      translatedDiskCurve fun s ↦ (-s) • e₁
    ∃ (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) (γ : ℝ),
      0 < γ ∧
      (∀ T > 0, IsCaseTwoSol ψ φ ρ 1 2 f g T μ ν ∧
        IsWInftyContinuousOn μ (Ico 0 T) ∧ IsWInftyContinuousOn ν (Ico 0 T) ∧
        IsUniformCompactSupport μ (Ico (-1) T) ∧ IsUniformCompactSupport ν (Ico (-2) T)) ∧
      (∀ t ≥ 0, NullSingletonClass (μ t : Measure (EuclideanSpace ℝ (Fin 2))) ∧
        NullSingletonClass (ν t : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      1 ≤ caseTwoDiam μ ν 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        caseTwoDiam μ ν t ≤
          Real.exp (-γ * (t - 2 * max (1 : ℝ) 2)) * caseTwoNativeInitDiam 1 2 f g := by
  intro e₀ e₁ ψ φ ρ f g
  obtain ⟨hψ, hφ, hρ, hf, hg, μ, ν, hall, hatom, hd0⟩ := exists_nontrivial_caseTwo_diskWitness_base
  let R₀ : ℝ := max (supportWindowRadius (fun s ↦ (f s : Measure (Vec 2))) (Icc (-1) 0))
    (supportWindowRadius (fun s ↦ (g s : Measure (Vec 2))) (Icc (-2) 0))
  refine ⟨μ, ν, particleConsensusRate ψ φ ρ 1 2 R₀,
    particleConsensusRate_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel
      (by norm_num) (le_max_of_le_left (supportWindowRadius_nonneg _ _)),
    hall, hatom, hd0, fun t ht ↦ ?_⟩
  obtain ⟨hsol, _, _, hsμ, hsν⟩ := hall (t + 1) (by linarith)
  exact (caseTwo_consensus_decay_of_isCaseTwoSol hψ hφ hρ zero_le_one zero_le_two (by linarith)
    hf hg hsol hsμ hsν).2 t ⟨ht, by linarith⟩

end Papers.arxiv_2508_08157
