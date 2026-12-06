module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09992.Defs

import Papers.arxiv_2504_09992.Sufficiency
import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Auxiliary Weak-Type Testing and Angular-Median Split for Necessity

Internal helpers supporting `Papers.arxiv_2504_09992.Necessity`:

1. Weak-type $(p, p)$ estimate (`weakType_weightedHardyKernelOp`) and generic Carleson-region
   weak-type testing lemma (`weakType_box_testing`).
2. Angular-median splitting (`exists_angular_median_split`) and sector phase-rotation kernel lower
   bound (`hardyKernel_sector_lowerBound`, `sameBox_le_of_lt_two_alpha`) proving the same-box
   Carleson condition for $0 < \alpha < 2$ without any doubling hypothesis.
-/

public section

namespace Papers.arxiv_2504_09992

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

lemma norm_mul_argProj_eq' (z : ℂ) : (‖z‖ : ℂ) * argProj z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [argProj_of_ne_zero hz,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

lemma norm_one_sub_mul_star_sq_eq' (z w : ℂ) :
    ‖1 - z * star w‖ ^ 2 =
      (1 - ‖z‖ * ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ‖argProj z - argProj w‖ ^ 2 := by
  set r : ℝ := ‖z‖ * ‖w‖; set u : ℂ := argProj z; set v : ℂ := argProj w
  have hzw : z * star w = (r : ℂ) * (u * conj v) := by
    change z * conj w = (r : ℂ) * (u * conj v); dsimp [r, u, v]
    nth_rw 1 [← norm_mul_argProj_eq' z, ← norm_mul_argProj_eq' w]
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have hu : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, u]
  have hv : Complex.normSq v = 1 := by simp [Complex.normSq_eq_norm_sq, v]
  have huv_sq : ‖u - v‖ ^ 2 = 2 - 2 * (u * conj v).re := by
    have hs := Complex.normSq_sub u v; rw [Complex.normSq_eq_norm_sq, hu, hv] at hs; linarith
  have hre_term : (1 * conj ((r : ℂ) * (u * conj v))).re = r * (u * conj v).re := by
    rw [one_mul, map_mul, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
  rw [← Complex.normSq_eq_norm_sq, hzw, Complex.normSq_sub, Complex.normSq_one,
    map_mul, Complex.normSq_ofReal, map_mul, Complex.normSq_conj, hu, hv, mul_one, mul_one,
    hre_term, huv_sq]
  ring

lemma weakType_weightedHardyKernelOp {α p A : ℝ} (hp : 0 < p) {ω σ : ℂ → ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
      MemLp (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
        eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
          ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ))
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ))
    {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (γ ^ p) *
        weightedDiskMeasure ω {z | γ < ‖weightedHardyKernelOp α σ f z‖} ≤
      ENNReal.ofReal (A ^ p) * (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p := by
  obtain ⟨hTf_lp, hTf_norm⟩ := hA f hf
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  let g₀ : ℂ → ℂ := hTf_lp.aestronglyMeasurable.mk (weightedHardyKernelOp α σ f)
  have hg₀_meas : Measurable g₀ := hTf_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : weightedHardyKernelOp α σ f =ᵐ[weightedDiskMeasure ω] g₀ :=
    hTf_lp.aestronglyMeasurable.ae_eq_mk
  have hmeas_eq : weightedDiskMeasure ω {z | γ < ‖weightedHardyKernelOp α σ f z‖} =
      weightedDiskMeasure ω {z | γ < ‖g₀ z‖} :=
    measure_congr (hae.mono fun _ hz ↦ iff_of_eq (congrArg (fun x ↦ γ < ‖x‖) hz))
  have hsub : {z | γ < ‖g₀ z‖} ⊆ {z | ENNReal.ofReal (γ ^ p) ≤ ‖g₀ z‖ₑ ^ p} := fun z hz ↦ by
    have hγ_le : ENNReal.ofReal γ ≤ ‖g₀ z‖ₑ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
    rw [← ENNReal.ofReal_rpow_of_pos hγ]
    exact ENNReal.rpow_le_rpow hγ_le hp.le
  have hcheb : ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω {z | γ < ‖g₀ z‖} ≤
      ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskMeasure ω :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral (hg₀_meas.eNorm.pow_const p) (ENNReal.ofReal (γ ^ p)))
  have hlint_eq : ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskMeasure ω =
      (eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω)) ^ p := by
    rw [eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
        hg₀_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [hmeas_eq]
  calc ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω {z | γ < ‖g₀ z‖}
      ≤ ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskMeasure ω := hcheb
    _ = (eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p)
          (weightedDiskMeasure ω)) ^ p := hlint_eq
    _ ≤ (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p :=
        ENNReal.rpow_le_rpow hTf_norm hp.le
    _ = ENNReal.ofReal (A ^ p) * (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg hA0 hp.le]

lemma weakType_box_testing {α p p' A : ℝ} (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (hσ_wt : IsDiskWeight (dualDiskWeight p' ω))
    (hA0 : 0 ≤ A)
    (hA_spec : ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure (dualDiskWeight p' ω)) →
        MemLp (weightedHardyKernelOp α (dualDiskWeight p' ω) f) (ENNReal.ofReal p)
          (weightedDiskMeasure ω) ∧
        eLpNorm (weightedHardyKernelOp α (dualDiskWeight p' ω) f) (ENNReal.ofReal p)
          (weightedDiskMeasure ω) ≤
          ENNReal.ofReal A *
            eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure (dualDiskWeight p' ω)))
    {Q_src Q_dst : Set ℂ} (hsrc_meas : MeasurableSet Q_src) (hsrc_sub : Q_src ⊆ ball (0 : ℂ) 1)
    {C_box D : ℝ} (hC_pos : 0 < C_box) (hD_pos : 0 < D)
    (hbox : ∀ {g : ℂ → ℝ}, Integrable g diskArea → (∀ w ∈ Q_src, 0 ≤ g w) →
      (∀ᵐ w ∂diskArea, w ∉ Q_src → g w = 0) →
      ∀ z ∈ Q_dst, C_box * (D ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea ≤
        ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖) :
    weightedDiskMeasure ω Q_dst * (weightedDiskMeasure (dualDiskWeight p' ω) Q_src) ^ (p - 1) ≤
      ENNReal.ofReal ((2 * A / C_box) ^ p) * (ENNReal.ofReal D) ^ (p * α / 2) := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set σ : ℂ → ℝ := dualDiskWeight p' ω
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have _ : IsFiniteMeasure (weightedDiskMeasure σ) := isFiniteMeasure_weightedDiskMeasure hσ_wt
  by_cases hS0 : (weightedDiskMeasure σ Q_src).toReal = 0
  · have hzero : weightedDiskMeasure σ Q_src = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hS0 |>.resolve_right (measure_ne_top _ _)
    rw [hzero, ENNReal.zero_rpow_of_pos hp1, mul_zero]; exact zero_le
  · have hS_pos : 0 < (weightedDiskMeasure σ Q_src).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hS0)
    let f : ℂ → ℂ := Q_src.indicator 1
    let g : ℂ → ℝ := Q_src.indicator σ
    have hg_int : Integrable g diskArea := hσ_wt.integrable.indicator hsrc_meas
    have hg_nn : ∀ w ∈ Q_src, 0 ≤ g w := fun w hw ↦ by
      simp only [g, Set.indicator_of_mem hw]; exact (hσ_wt.pos (hsrc_sub hw)).le
    have hg_supp : ∀ᵐ w ∂diskArea, w ∉ Q_src → g w = 0 :=
      Filter.Eventually.of_forall fun w hw ↦ Set.indicator_of_notMem hw _
    have hg_int_eq : ∫ w, g w ∂diskArea = (weightedDiskMeasure σ Q_src).toReal := by
      rw [toReal_weightedDiskMeasure_apply hσ_wt hsrc_meas, ← integral_indicator hsrc_meas]
    have hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) :=
      MemLp.of_bound (measurable_const.indicator hsrc_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w ↦ by dsimp [f]; by_cases hw : w ∈ Q_src <;> simp [hw])
    have heLp_f : (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p =
        weightedDiskMeasure σ Q_src := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
        hf_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← lintegral_indicator_one hsrc_meas]
      refine lintegral_congr fun w ↦ ?_
      dsimp [f]; by_cases hw : w ∈ Q_src
      · simp [hw]
      · simp [hw, ENNReal.zero_rpow_of_pos hp0]
    let γ : ℝ := (C_box / 2) * (D ^ (α / 2))⁻¹ * (weightedDiskMeasure σ Q_src).toReal
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hweak := weakType_weightedHardyKernelOp hp0 hA0 hA_spec hf_lp hγ_pos
    have hdst_sub : Q_dst ⊆ {z | γ < ‖weightedHardyKernelOp α σ f z‖} := fun z hz ↦ by
      have hop_eq : weightedHardyKernelOp α σ f z = hardyKernelOp α (fun w ↦ (g w : ℂ)) z := by
        rw [weightedHardyKernelOp_eq_hardyKernelOp_mul]
        refine hardyKernelOp_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_) z
        dsimp [f, g]; by_cases hw : w ∈ Q_src <;> simp [hw]
      change γ < ‖weightedHardyKernelOp α σ f z‖; rw [hop_eq]
      have hlo := hbox hg_int hg_nn hg_supp z hz
      rw [hg_int_eq] at hlo
      dsimp [γ]; nlinarith [mul_pos hC_pos (inv_pos.mpr (Real.rpow_pos_of_pos hD_pos (α / 2)))]
    have hreal_le : γ ^ p * (weightedDiskMeasure ω Q_dst).toReal ≤
        A ^ p * (weightedDiskMeasure σ Q_src).toReal := by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _))
        (((mul_le_mul_right (measure_mono hdst_sub) _).trans hweak).trans
          (mul_le_mul_right heLp_f.le _))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at htr
    set S : ℝ := (weightedDiskMeasure σ Q_src).toReal
    set W : ℝ := (weightedDiskMeasure ω Q_dst).toReal
    set K₀ : ℝ := (C_box / 2) * (D ^ (α / 2))⁻¹
    have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
    have hcancel : (K₀ ^ p * W) * (S ^ (p - 1) * S) ≤ (A ^ p) * S := by
      have hp_split : S ^ (p - 1) * S = S ^ p := by
        rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
      calc (K₀ ^ p * W) * (S ^ (p - 1) * S)
          = (K₀ * S) ^ p * W := by rw [hp_split, Real.mul_rpow hK₀_pos.le hS_pos.le]; ring
        _ ≤ A ^ p * S := hreal_le
    have hW_S : W * S ^ (p - 1) ≤ (2 * A / C_box) ^ p * D ^ (p * α / 2) := by
      have h1 : (K₀ ^ p * W) * S ^ (p - 1) ≤ A ^ p := le_of_mul_le_mul_right (by linarith) hS_pos
      calc W * S ^ (p - 1)
          = (K₀ ^ p)⁻¹ * ((K₀ ^ p * W) * S ^ (p - 1)) := by
              field_simp [(Real.rpow_pos_of_pos hK₀_pos p).ne']
        _ ≤ (K₀ ^ p)⁻¹ * A ^ p := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * A / C_box) ^ p * D ^ (p * α / 2) := by
              dsimp [K₀]
              rw [Real.mul_rpow (by positivity) (by positivity), mul_inv,
                ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity), inv_inv,
                ← Real.rpow_mul hD_pos.le, show (α / 2) * p = p * α / 2 by ring]
              calc (C_box / 2)⁻¹ ^ p * D ^ (p * α / 2) * A ^ p
                  = ((C_box / 2)⁻¹ * A) ^ p * D ^ (p * α / 2) := by
                      rw [Real.mul_rpow (by positivity) hA0]; ring
                _ = (2 * A / C_box) ^ p * D ^ (p * α / 2) := by congr 1; field_simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top (weightedDiskMeasure ω) Q_dst),
      ← ENNReal.ofReal_toReal (measure_ne_top (weightedDiskMeasure σ) Q_src)]
    change ENNReal.ofReal W * ENNReal.ofReal S ^ (p - 1) ≤
      ENNReal.ofReal ((2 * A / C_box) ^ p) * ENNReal.ofReal D ^ (p * α / 2)
    rw [ENNReal.ofReal_rpow_of_pos hS_pos, ENNReal.ofReal_rpow_of_pos hD_pos,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hW_S

private lemma diskArea_ray_eq_zero (t₀ : ℝ) :
    diskArea {z : ℂ | argProj z = Complex.exp (2 * Real.pi * I * t₀)} = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * I * t₀)
  let L : Submodule ℝ ℂ := Submodule.span ℝ {ζ}
  have hsub : {z : ℂ | argProj z = ζ} ⊆ (L : Set ℂ) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact L.zero_mem
    · have hsmul : (‖z‖ : ℝ) • ζ = z := by rw [Complex.real_smul, ← hz, norm_mul_argProj_eq']
      rw [← hsmul]; exact L.smul_mem ‖z‖ (Submodule.subset_span (Set.mem_singleton ζ))
  have hlt : L ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℝ L = 1 := finrank_span_singleton (Complex.exp_ne_zero _)
    have h2 : Module.finrank ℝ (⊤ : Submodule ℝ ℂ) = 2 := by
      rw [finrank_top, Complex.finrank_real_complex]
    rw [htop, h2] at h1; omega
  have hvol : volume (L : Set ℂ) = 0 := Measure.addHaar_submodule volume L hlt
  have hda : diskArea (L : Set ℂ) = 0 := by
    rw [diskArea_def, smul_apply, smul_eq_mul,
      le_antisymm ((Measure.restrict_apply_le (ball 0 1) (L : Set ℂ)).trans_eq hvol) zero_le,
      mul_zero]
  exact measure_mono_null hsub hda

private noncomputable def angularSubSquare (len t_start t_end : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc t_start (t_end - t_start) ∧ 1 - ‖z‖ ≤ len}

private lemma measurableSet_angularSubSquare {len t_start t_end : ℝ} :
    MeasurableSet (angularSubSquare len t_start t_end) :=
  isOpen_ball.measurableSet.inter ((measurable_argProj measurableSet_circleArc).inter
    (measurableSet_le (measurable_const.sub measurable_norm) measurable_const))

private lemma angularSubSquare_subset_carlesonSquare {a len t_start t_end : ℝ}
    (hlo : a ≤ t_start) (hhi : t_end ≤ a + len) :
    angularSubSquare len t_start t_end ⊆ carlesonSquare a len := fun _ hz ↦ by
  refine ⟨hz.1, ?_, hz.2.2⟩
  obtain ⟨s, hs, hexp⟩ := mem_circleArc_iff.mp hz.2.1
  exact mem_circleArc_iff.mpr ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hexp⟩

private lemma angularSubSquare_union_eq {a len t : ℝ} (ht_lo : a ≤ t) (ht_hi : t ≤ a + len) :
    angularSubSquare len a t ∪ angularSubSquare len t (a + len) = carlesonSquare a len := by
  ext z
  simp only [Set.mem_union, angularSubSquare, mem_carlesonSquare_iff, Set.mem_ofPred_eq,
    mem_circleArc_iff]
  constructor
  · rintro (⟨hzb, ⟨s, hs, hexp⟩, hzr⟩ | ⟨hzb, ⟨s, hs, hexp⟩, hzr⟩)
    · exact ⟨hzb, ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hexp⟩, hzr⟩
    · exact ⟨hzb, ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hexp⟩, hzr⟩
  · rintro ⟨hzb, ⟨s, hs, hexp⟩, hzr⟩
    rcases lt_or_ge s t with hlt | hge
    · exact Or.inl ⟨hzb, ⟨s, ⟨hs.1, by linarith⟩, hexp⟩, hzr⟩
    · exact Or.inr ⟨hzb, ⟨s, ⟨hge, by linarith [hs.2]⟩, hexp⟩, hzr⟩

private lemma disjoint_angularSubSquare {a len t : ℝ} (hlen : len < 1) :
    Disjoint (angularSubSquare len a t) (angularSubSquare len t (a + len)) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨s₁, hs₁, he₁⟩ := mem_circleArc_iff.mp hz₁.2.1
  obtain ⟨s₂, hs₂, he₂⟩ := mem_circleArc_iff.mp hz₂.2.1
  obtain ⟨m, hm⟩ := exp_two_pi_I_eq_iff.mp (he₁.symm.trans he₂)
  have hm_lt0 : m < 0 := by exact_mod_cast (by linarith [hs₁.1, hs₁.2, hs₂.1] : (m : ℝ) < 0)
  have hm_gt_m1 : (-1 : ℤ) < m := by
    exact_mod_cast (by linarith [hs₁.1, hs₂.1, hs₂.2] : (-1 : ℝ) < (m : ℝ))
  omega

private lemma tendsto_nhdsWithin_Iio_of_monotone {F : ℝ → ℝ} (hF : Monotone F) {t₀ : ℝ}
    {u : ℕ → ℝ} (hu_lt : ∀ n, u n < t₀) (hlim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F t₀))) :
    Tendsto F (𝓝[<] t₀) (𝓝 (F t₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hN_dist : |F (u N) - F t₀| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  refine ⟨t₀ - u N, sub_pos.mpr (hu_lt N), fun t ht_lt ht_dist ↦ ?_⟩
  have htu : u N ≤ t := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at ht_dist; linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hF ht_lt.le))]
  rw [abs_of_nonpos (sub_nonpos.mpr (hF (hu_lt N).le))] at hN_dist
  linarith [hF htu]

private lemma tendsto_nhdsWithin_Ioi_of_monotone {F : ℝ → ℝ} (hF : Monotone F) {t₀ : ℝ}
    {v : ℕ → ℝ} (hv_gt : ∀ n, t₀ < v n) (hlim : Tendsto (fun n ↦ F (v n)) atTop (𝓝 (F t₀))) :
    Tendsto F (𝓝[>] t₀) (𝓝 (F t₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hN_dist : |F (v N) - F t₀| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  refine ⟨v N - t₀, sub_pos.mpr (hv_gt N), fun t ht_gt ht_dist ↦ ?_⟩
  have htv : t ≤ v N := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)] at ht_dist; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF ht_gt.le))]
  rw [abs_of_nonneg (sub_nonneg.mpr (hF (hv_gt N).le))] at hN_dist
  linarith [hF htv]

private lemma tendsto_const_div_nat_add_one (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hc)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    calc c / ((n : ℝ) + 1) ≤ c / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left hc.le (by positivity) hn1
      _ = c * (1 / ((N : ℝ) + 1)) := by rw [one_div, div_eq_mul_inv]
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hN hc
      _ = ε := mul_div_cancel₀ ε hc.ne'

private lemma exists_angular_median_split {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len < 1) :
    ∃ t_med ∈ Icc a (a + len),
      weightedDiskMeasure ω (angularSubSquare len a t_med) =
        ENNReal.ofReal (1 / 2) * weightedDiskMeasure ω (carlesonSquare a len) ∧
      weightedDiskMeasure ω (angularSubSquare len t_med (a + len)) =
        ENNReal.ofReal (1 / 2) * weightedDiskMeasure ω (carlesonSquare a len) := by
  set μ := weightedDiskMeasure ω
  have _ : IsFiniteMeasure μ := isFiniteMeasure_weightedDiskMeasure hω
  let S : ℝ → Set ℂ := fun t ↦ angularSubSquare len a t
  let F : ℝ → ℝ := fun t ↦ (μ (S t)).toReal
  have hS_mono : Monotone S := fun t₁ t₂ ht z hz ↦ by
    refine ⟨hz.1, ?_, hz.2.2⟩
    obtain ⟨s, hs, hexp⟩ := mem_circleArc_iff.mp hz.2.1
    exact mem_circleArc_iff.mpr ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hexp⟩
  have hF_mono : Monotone F := fun _ _ ht ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hS_mono ht))
  have hF_left : ∀ t₀ ∈ Ioc a (a + len), Tendsto F (𝓝[<] t₀) (𝓝 (F t₀)) := fun t₀ ht₀ ↦ by
    have ht₀_gt : 0 < t₀ - a := sub_pos.mpr ht₀.1
    let u : ℕ → ℝ := fun n ↦ t₀ - (t₀ - a) / ((n : ℝ) + 1)
    have hu_lt : ∀ n : ℕ, u n < t₀ := fun n ↦ by
      have : 0 < (t₀ - a) / ((n : ℝ) + 1) := by positivity
      dsimp [u]; linarith
    have hu_mono : Monotone u := fun m n hmn ↦ by
      dsimp [u]
      have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have := div_le_div_of_nonneg_left ht₀_gt.le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hmn1
      linarith
    have hUnion : (⋃ n : ℕ, S (u n)) = S t₀ := by
      refine Subset.antisymm (iUnion_subset fun n ↦ hS_mono (hu_lt n).le) fun z hz ↦ ?_
      obtain ⟨s, hs, hexp⟩ := mem_circleArc_iff.mp hz.2.1
      have hs_lt : s < t₀ := by linarith [hs.2]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hs_lt) ht₀_gt)
      have hdiv : (t₀ - a) / ((n : ℝ) + 1) < t₀ - s := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 := (lt_div_iff₀ ht₀_gt).mp hn
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h1; linarith
      exact mem_iUnion.mpr ⟨n, hz.1, mem_circleArc_iff.mpr
        ⟨s, ⟨hs.1, by dsimp [u]; linarith⟩, hexp⟩, hz.2.2⟩
    refine tendsto_nhdsWithin_Iio_of_monotone hF_mono hu_lt
      ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ?_)
    rw [← hUnion]; exact tendsto_measure_iUnion_atTop (fun _ _ hmn ↦ hS_mono (hu_mono hmn))
  have hF_right : ∀ t₀ ∈ Ico a (a + len), Tendsto F (𝓝[>] t₀) (𝓝 (F t₀)) := fun t₀ ht₀ ↦ by
    have ht₀_lt : 0 < a + len - t₀ := sub_pos.mpr ht₀.2
    let v : ℕ → ℝ := fun n ↦ t₀ + (a + len - t₀) / ((n : ℝ) + 1)
    have hv_gt : ∀ n : ℕ, t₀ < v n ∧ v n ≤ a + len := fun n ↦ by
      have hdiv_le : (a + len - t₀) / ((n : ℝ) + 1) ≤ a + len - t₀ :=
        div_le_self ht₀_lt.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hdiv_pos : 0 < (a + len - t₀) / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    have hv_anti : Antitone v := fun m n hmn ↦ by
      dsimp [v]
      have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have := div_le_div_of_nonneg_left ht₀_lt.le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hmn1
      linarith
    have hv_tend : Tendsto v atTop (𝓝 t₀) := by
      simpa [v] using tendsto_const_nhds.add (tendsto_const_div_nat_add_one _ ht₀_lt)
    let R : Set ℂ := {z : ℂ | argProj z = Complex.exp (2 * Real.pi * I * t₀)}
    have hInter : (⋂ n : ℕ, S (v n)) ⊆ S t₀ ∪ R := fun z hz ↦ by
      obtain ⟨s, hs, hexp⟩ := mem_circleArc_iff.mp (mem_iInter.mp hz 0).2.1
      have hs_hi : s < a + len := by linarith [hs.2, (hv_gt 0).2]
      have hs_le_t₀ : s ≤ t₀ := le_of_tendsto_of_tendsto' tendsto_const_nhds hv_tend fun n ↦ by
        obtain ⟨sn, hsn, hexpn⟩ := mem_circleArc_iff.mp (mem_iInter.mp hz n).2.1
        obtain ⟨m, hm⟩ := exp_two_pi_I_eq_iff.mp (hexp.symm.trans hexpn)
        have hm0 : m = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hm_neg | hm_pos
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
            linarith [hs.1, hsn.2, (hv_gt n).2]
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm_pos
            linarith [hs_hi, hsn.1]
        rw [hm0, Int.cast_zero, add_zero] at hm
        rw [hm]; exact by linarith [hsn.2]
      rcases lt_or_eq_of_le hs_le_t₀ with hlt | rfl
      · exact Or.inl ⟨(mem_iInter.mp hz 0).1, mem_circleArc_iff.mpr
          ⟨s, ⟨hs.1, by linarith⟩, hexp⟩, (mem_iInter.mp hz 0).2.2⟩
      · exact Or.inr (by simpa [R] using hexp)
    have hR_zero : μ R = 0 := by
      rw [show μ = weightedDiskMeasure ω from rfl, weightedDiskMeasure_def]
      exact (withDensity_absolutelyContinuous _ _) (diskArea_ray_eq_zero t₀)
    have hμ_inter_eq : μ (⋂ n : ℕ, S (v n)) = μ (S t₀) := le_antisymm
      ((measure_mono hInter).trans ((measure_union_le _ _).trans_eq (by rw [hR_zero, add_zero])))
      (measure_mono (subset_iInter fun n ↦ hS_mono (hv_gt n).1.le))
    refine tendsto_nhdsWithin_Ioi_of_monotone hF_mono (fun n ↦ (hv_gt n).1)
      ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ?_)
    rw [← hμ_inter_eq]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_angularSubSquare.nullMeasurableSet)
      (fun _ _ hmn ↦ hS_mono (hv_anti hmn)) ⟨0, measure_ne_top μ _⟩
  have hF_cont : ContinuousOn F (Icc a (a + len)) :=
    Metric.continuousOn_iff.mpr fun t₀ ht₀ ε hε ↦ by
      have hR : ∀ hlt : t₀ < a + len,
          ∃ δ > 0, ∀ t, t₀ < t → |t - t₀| < δ → |F t - F t₀| < ε := fun hlt ↦ by
        obtain ⟨δ, hδ, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF_right t₀ ⟨ht₀.1, hlt⟩) ε hε
        exact ⟨δ, hδ, fun t hgt hd ↦ by
          simpa [Real.dist_eq] using hbd hgt (by simpa [Real.dist_eq])⟩
      have hL : ∀ hgt : a < t₀,
          ∃ δ > 0, ∀ t, t < t₀ → |t - t₀| < δ → |F t - F t₀| < ε := fun hgt ↦ by
        obtain ⟨δ, hδ, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF_left t₀ ⟨hgt, ht₀.2⟩) ε hε
        exact ⟨δ, hδ, fun t hlt hd ↦ by
          simpa [Real.dist_eq] using hbd hlt (by simpa [Real.dist_eq])⟩
      rcases eq_or_lt_of_le ht₀.1 with rfl | hgt
      · obtain ⟨δ, hδ, hbd⟩ := hR (by linarith)
        refine ⟨δ, hδ, fun t ht hd ↦ ?_⟩
        rcases eq_or_lt_of_le ht.1 with rfl | hgt'
        · simpa using hε
        · exact hbd t hgt' (by simpa [Real.dist_eq] using hd)
      · rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
        · obtain ⟨δ, hδ, hbd⟩ := hL hgt
          refine ⟨δ, hδ, fun t ht hd ↦ ?_⟩
          rcases eq_or_lt_of_le ht.2 with rfl | hlt'
          · simpa using hε
          · exact hbd t hlt' (by simpa [Real.dist_eq] using hd)
        · obtain ⟨δ₁, hδ₁, hbd₁⟩ := hL hgt
          obtain ⟨δ₂, hδ₂, hbd₂⟩ := hR hlt
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t _ hd ↦ ?_⟩
          rw [Real.dist_eq] at hd
          rcases lt_trichotomy t t₀ with h1 | rfl | h2
          · exact hbd₁ t h1 (hd.trans_le (min_le_left _ _))
          · simpa using hε
          · exact hbd₂ t h2 (hd.trans_le (min_le_right _ _))
  have hS_a : S a = ∅ := by ext z; simp [S, angularSubSquare]
  have hS_full : S (a + len) = carlesonSquare a len := by
    ext z; simp [S, angularSubSquare, carlesonSquare]
  have hmid : (1 / 2 : ℝ) * (μ (carlesonSquare a len)).toReal ∈ Icc (F a) (F (a + len)) := by
    simp only [F, hS_a, hS_full, measure_empty, ENNReal.toReal_zero]
    exact ⟨by positivity, by linarith [ENNReal.toReal_nonneg (a := μ (carlesonSquare a len))]⟩
  obtain ⟨t_med, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith : a ≤ a + len) hF_cont hmid
  have hμ_left : μ (angularSubSquare len a t_med) =
      ENNReal.ofReal (1 / 2) * μ (carlesonSquare a len) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (carlesonSquare a len)),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact congrArg ENNReal.ofReal ht_eq
  have hμ_union : μ (carlesonSquare a len) =
      μ (angularSubSquare len a t_med) + μ (angularSubSquare len t_med (a + len)) := by
    rw [← measure_union (disjoint_angularSubSquare hlen1) measurableSet_angularSubSquare,
      angularSubSquare_union_eq ht_mem.1 ht_mem.2]
  have htr_right : (μ (angularSubSquare len t_med (a + len))).toReal =
      (1 / 2) * (μ (carlesonSquare a len)).toReal := by
    have htr_sum : (μ (carlesonSquare a len)).toReal = F t_med +
        (μ (angularSubSquare len t_med (a + len))).toReal := by
      rw [hμ_union, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    linarith
  refine ⟨t_med, ht_mem, hμ_left, ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (carlesonSquare a len)),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact congrArg ENNReal.ofReal htr_right

private lemma hardyKernel_sector_lowerBound {α a len : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / 4) {z w : ℂ}
    (hz : z ∈ carlesonSquare a len) (hw : w ∈ carlesonSquare a len)
    {z_t w_t : ℝ} (hz_t : z_t ∈ Ico a (a + len)) (hw_t : w_t ∈ Ico a (a + len))
    (hz_exp : argProj z = Complex.exp (2 * Real.pi * I * (z_t : ℂ)))
    (hw_exp : argProj w = Complex.exp (2 * Real.pi * I * (w_t : ℂ)))
    (θ : ℝ) (hθ : (w_t ≤ z_t ∧ θ = -(α * Real.pi / 4)) ∨ (z_t ≤ w_t ∧ θ = α * Real.pi / 4)) :
    Real.cos (α * Real.pi / 4) * (10 : ℝ) ^ (-α) *
        ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ ≤
      (Complex.exp ((θ : ℂ) * I) * hardyKernel α z w).re := by
  have hlen1 : len ≤ 1 := hlen_hi.trans (by norm_num)
  have hzn_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  set u : ℂ := 1 - z * star w
  have hu_re : 0 < u.re := re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall hw.1)
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hu_re)
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_arg_abs : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
  have hzw_prod : z * star w =
      ((‖z‖ * ‖w‖ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (z_t - w_t) : ℝ) : ℂ) * I) := by
    have hz0 : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * z_t : ℝ) : ℂ) * I) := by
      nth_rw 1 [← norm_mul_argProj_eq' z, hz_exp]; congr 2; push_cast; ring
    have hstar_w : star w =
        ((‖w‖ : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * w_t : ℝ) : ℂ) * I) := by
      have hw0 : w = ((‖w‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (w_t : ℂ)) := by
        nth_rw 1 [← norm_mul_argProj_eq' w, hw_exp]
      nth_rw 1 [hw0]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm]
      congr 2; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast; ring
    nth_rw 1 [hz0, hstar_w]
    calc (((‖z‖ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * z_t : ℝ) : ℂ) * I)) *
          (((‖w‖ : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * w_t : ℝ) : ℂ) * I))
        = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
            (Complex.exp (((2 * Real.pi * z_t : ℝ) : ℂ) * I) *
              Complex.exp (((-2 * Real.pi * w_t : ℝ) : ℂ) * I)) := by push_cast; ring
      _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (z_t - w_t) : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hu_im : u.im = -(‖z‖ * ‖w‖) * Real.sin (2 * Real.pi * (z_t - w_t)) := by
    have hu_eq : u = 1 - ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (z_t - w_t) : ℝ) : ℂ) * I) := by
      dsimp [u]; change 1 - z * star w = _; rw [hzw_prod]
    rw [hu_eq]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    ring
  have hcos_ge : Real.cos (α * Real.pi / 4) ≤ Real.cos (θ - α * u.arg) := by
    have hangle_le : |θ - α * u.arg| ≤ α * Real.pi / 4 := by
      rcases hθ with ⟨hwz, rfl⟩ | ⟨hzw, rfl⟩
      · have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * (z_t - w_t)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hwz])
            (by have : z_t - w_t ≤ len := by linarith [hz_t.2, hw_t.1]
                nlinarith [Real.pi_pos, hlen_hi])
        have him_le : u.im ≤ 0 := by
          have : 0 ≤ ‖z‖ * ‖w‖ * Real.sin (2 * Real.pi * (z_t - w_t)) :=
            mul_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg w)) hsin_nn
          linarith [hu_im]
        have harg_le0 : u.arg ≤ 0 := by
          by_contra hgt; push Not at hgt
          have him0 : u.im = 0 := le_antisymm him_le (Complex.arg_nonneg_iff.mp hgt.le)
          linarith [Complex.arg_eq_zero_iff.mpr ⟨hu_re.le, him0⟩]
        have harg_gt : -(Real.pi / 2) < u.arg := (abs_lt.mp hu_arg_abs).1
        rw [abs_le]; constructor <;> nlinarith
      · have hsin_le : Real.sin (2 * Real.pi * (z_t - w_t)) ≤ 0 := by
          rw [show 2 * Real.pi * (z_t - w_t) = -(2 * Real.pi * (w_t - z_t)) by ring, Real.sin_neg]
          have hle_pi : 2 * Real.pi * (w_t - z_t) ≤ Real.pi := by
            have hwz_le : w_t - z_t ≤ 1 / 4 := by linarith [hw_t.2, hz_t.1]
            linarith [mul_le_mul_of_nonneg_left hwz_le (by positivity : 0 ≤ 2 * Real.pi),
              Real.pi_pos]
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg (by positivity) (sub_nonneg.mpr hzw)) hle_pi]
        have him_nn : 0 ≤ u.im := by
          have : ‖z‖ * ‖w‖ * Real.sin (2 * Real.pi * (z_t - w_t)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg z) (norm_nonneg w)) hsin_le
          linarith [hu_im]
        have harg_nn : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr him_nn
        have harg_lt : u.arg < Real.pi / 2 := (abs_lt.mp hu_arg_abs).2
        rw [abs_le]; constructor <;> nlinarith
    rw [← Real.cos_abs (θ - α * u.arg)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hangle_le.trans (by nlinarith [Real.pi_pos])⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hangle_le
  have hcos_pos : 0 < Real.cos (α * Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hexp_re : (Complex.exp ((θ : ℂ) * I) * hardyKernel α z w).re =
      ‖u‖ ^ (-α) * Real.cos (θ - α * u.arg) := by
    rw [hardyKernel_eq_cpow_neg, Complex.cpow_def_of_ne_zero hu_ne, ← Complex.exp_add,
      Complex.exp_re]
    have hW_re : ((θ : ℂ) * I + Complex.log u * (-(α : ℂ))).re = Real.log ‖u‖ * (-α) := by
      simp [Complex.log_re]
    have hW_im : ((θ : ℂ) * I + Complex.log u * (-(α : ℂ))).im = θ - α * u.arg := by
      simp [Complex.log_im]; ring
    rw [hW_re, hW_im, ← Real.rpow_def_of_pos hu_norm_pos]
  have hu_le : ‖u‖ ≤ 10 * len := by
    have h1mr : 1 - ‖z‖ * ‖w‖ ≤ 2 * len := by nlinarith [hz.2.2, hw.2.2, norm_nonneg z]
    have hzw_le1 : ‖z‖ * ‖w‖ ≤ 1 :=
      (mul_le_mul hzn_lt.le hwn_lt.le (norm_nonneg w) zero_le_one).trans_eq (mul_one 1)
    have harg_hi : ‖argProj z - argProj w‖ ≤ 8 * len := by
      rw [hz_exp, hw_exp]
      have htab : |z_t - w_t| ≤ len := abs_le.mpr ⟨by linarith [hz_t.1, hw_t.2],
        by linarith [hz_t.2, hw_t.1]⟩
      exact (norm_exp_two_pi_I_sub_le z_t w_t).trans
        (by nlinarith [Real.pi_lt_four, abs_nonneg (z_t - w_t)])
    have hsq := norm_one_sub_mul_star_sq_eq' z w
    have harg_sq : ‖argProj z - argProj w‖ ^ 2 ≤ (8 * len) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr harg_hi
    have h1mr_sq : (1 - ‖z‖ * ‖w‖) ^ 2 ≤ (2 * len) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by positivity)).mpr h1mr
    have hmul : ‖z‖ * ‖w‖ * ‖argProj z - argProj w‖ ^ 2 ≤ 1 * (8 * len) ^ 2 :=
      mul_le_mul hzw_le1 harg_sq (sq_nonneg _) zero_le_one
    have htot : ‖u‖ ^ 2 ≤ (10 * len) ^ 2 := by
      change ‖1 - z * star w‖ ^ 2 ≤ _; nlinarith [sq_nonneg len]
    exact (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp htot
  obtain ⟨harea_lo, _⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0.le hlen1
  have harea_pos : 0 < (diskArea (carlesonSquare a len)).toReal :=
    lt_of_lt_of_le (sq_pos_of_pos hlen0) harea_lo
  have harea_rpow : len ^ α ≤ (diskArea (carlesonSquare a len)).toReal ^ (α / 2) := by
    have hr := Real.rpow_le_rpow (sq_nonneg len) harea_lo (by positivity : 0 ≤ α / 2)
    rwa [← Real.rpow_natCast len 2, ← Real.rpow_mul hlen0.le,
      show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring] at hr
  have hu_rpow_lo : (10 : ℝ) ^ (-α) * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ ≤
      ‖u‖ ^ (-α) := by
    calc (10 : ℝ) ^ (-α) * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹
        ≤ (10 : ℝ) ^ (-α) * (len ^ α)⁻¹ := by gcongr
      _ = (10 * len) ^ (-α) := by
          rw [Real.mul_rpow (by positivity) hlen0.le, Real.rpow_neg (by positivity),
            Real.rpow_neg hlen0.le]
      _ ≤ ‖u‖ ^ (-α) := Real.rpow_le_rpow_of_nonpos hu_norm_pos hu_le (neg_nonpos.mpr hα.le)
  rw [hexp_re]
  exact (mul_le_mul hu_rpow_lo hcos_ge hcos_pos.le (Real.rpow_nonneg hu_norm_pos.le _)).trans_eq'
    (by ring)

private lemma hardyKernelOp_lowerBound_angularSplit {α a len : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / 4)
    {Q_src Q_dst : Set ℂ} (hsrc_sub : Q_src ⊆ carlesonSquare a len)
    (hdst_sub : Q_dst ⊆ carlesonSquare a len) {θ : ℝ}
    (hsec : ∀ z ∈ Q_dst, ∀ w ∈ Q_src,
      ∃ z_t ∈ Ico a (a + len), ∃ w_t ∈ Ico a (a + len),
        argProj z = Complex.exp (2 * Real.pi * I * (z_t : ℂ)) ∧
        argProj w = Complex.exp (2 * Real.pi * I * (w_t : ℂ)) ∧
        ((w_t ≤ z_t ∧ θ = -(α * Real.pi / 4)) ∨ (z_t ≤ w_t ∧ θ = α * Real.pi / 4)))
    {g : ℂ → ℝ} (hg_int : Integrable g diskArea) (hg_nn : ∀ w ∈ Q_src, 0 ≤ g w)
    (hg_supp : ∀ᵐ w ∂diskArea, w ∉ Q_src → g w = 0) {z : ℂ} (hz : z ∈ Q_dst) :
    Real.cos (α * Real.pi / 4) * (10 : ℝ) ^ (-α) *
        ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea ≤
      ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  let η : ℂ := Complex.exp ((θ : ℂ) * I)
  have hη_norm : ‖η‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz_sq : z ∈ carlesonSquare a len := hdst_sub hz
  have hint_rot : Integrable (fun w ↦ η * ((g w : ℂ) * hardyKernel α z w)) diskArea :=
    ((integrable_mul_hardyKernel_iff hz_sq.1).mpr
      (Complex.ofRealCLM.integrable_comp hg_int)).const_mul η
  have hre_eq : (η * hardyKernelOp α (fun w ↦ (g w : ℂ)) z).re =
      ∫ w, g w * (η * hardyKernel α z w).re ∂diskArea := by
    rw [hardyKernelOp_def, ← integral_const_mul, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_rot]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    have hmul : η * ((g w : ℂ) * hardyKernel α z w) =
        ((g w : ℝ) : ℂ) * (η * hardyKernel α z w) := by ring
    dsimp only; rw [Complex.reCLM_apply, hmul, Complex.re_ofReal_mul]
  have hint_rhs : Integrable (fun w ↦ g w * (η * hardyKernel α z w).re) diskArea := by
    refine (Complex.reCLM.integrable_comp hint_rot).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    have hmul : η * ((g w : ℂ) * hardyKernel α z w) =
        ((g w : ℝ) : ℂ) * (η * hardyKernel α z w) := by ring
    dsimp only; rw [Complex.reCLM_apply, hmul, Complex.re_ofReal_mul]
  have hmono : ∫ w, Real.cos (α * Real.pi / 4) * (10 : ℝ) ^ (-α) *
        ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * g w ∂diskArea ≤
      ∫ w, g w * (η * hardyKernel α z w).re ∂diskArea := by
    refine integral_mono_ae (hg_int.const_mul _) hint_rhs ?_
    filter_upwards [hg_supp] with w hw
    by_cases hwm : w ∈ Q_src
    · obtain ⟨z_t, hz_t, w_t, hw_t, hz_exp, hw_exp, hθ⟩ := hsec z hz w hwm
      rw [mul_comm (g w)]
      exact mul_le_mul_of_nonneg_right
        (hardyKernel_sector_lowerBound hα hα2 hlen0 hlen_hi hz_sq (hsrc_sub hwm)
          hz_t hw_t hz_exp hw_exp θ hθ) (hg_nn w hwm)
    · simp [hw hwm]
  rw [integral_const_mul] at hmono
  exact hmono.trans (hre_eq.symm.trans_le
    ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, hη_norm, one_mul])))

lemma sameBox_le_of_lt_two_alpha {α p p' : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hσ_wt : IsDiskWeight (dualDiskWeight p' ω)) (hbd : IsBoundedHardyKernelOp α p ω) :
    ∃ (θ₀ M_small : ℝ), 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 ≤ M_small ∧
      ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
        weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
            ENNReal.ofReal M_small * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  obtain ⟨A, hA0, hA_spec⟩ := isBoundedWeightedHardyKernelOp_iff.mp
    ((isBoundedHardyKernelOp_iff_weighted hp hω).mp hbd)
  let c_α : ℝ := Real.cos (α * Real.pi / 4) * (10 : ℝ) ^ (-α)
  have hc_pos : 0 < c_α := by
    have : 0 < Real.cos (α * Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    dsimp [c_α]; positivity
  let C₂ : ℝ := (2 * A / c_α) ^ p
  refine ⟨1 / 4, 2 ^ p * C₂, by norm_num, by norm_num, by positivity, fun a len hlen0 hlen_hi ↦ ?_⟩
  have hlen1 : len < 1 := hlen_hi.trans_lt (by norm_num)
  obtain ⟨t_med, ht_mem, hμ_left, hμ_right⟩ := exists_angular_median_split hω hlen0 hlen1
  set QI := carlesonSquare a len
  set Q_left := angularSubSquare len a t_med
  set Q_right := angularSubSquare len t_med (a + len)
  set σ := dualDiskWeight p' ω
  have hAI_pos : 0 < (diskArea QI).toReal :=
    ENNReal.toReal_pos (diskArea_carlesonSquare_pos hlen0 hlen1.le).ne' (measure_ne_top _ _)
  have hleft_sub : Q_left ⊆ QI := angularSubSquare_subset_carlesonSquare le_rfl ht_mem.2
  have hright_sub : Q_right ⊆ QI := angularSubSquare_subset_carlesonSquare ht_mem.1 le_rfl
  have htest_lr := weakType_box_testing hp hω hσ_wt hA0 hA_spec
    measurableSet_angularSubSquare (hleft_sub.trans carlesonSquare_subset_ball) hc_pos hAI_pos
    (Q_dst := Q_right) fun {g} hg_int hg_nn hg_supp z hz ↦
      hardyKernelOp_lowerBound_angularSplit hα hα2 hlen0 hlen_hi hleft_sub hright_sub
        (θ := -(α * Real.pi / 4)) (fun z hz w hw ↦ by
          obtain ⟨zt, hzt, hze⟩ := mem_circleArc_iff.mp hz.2.1
          obtain ⟨wt, hwt, hwe⟩ := mem_circleArc_iff.mp hw.2.1
          exact ⟨zt, ⟨by linarith [ht_mem.1, hzt.1], by linarith [hzt.2]⟩,
            wt, ⟨hwt.1, by linarith [ht_mem.2, hwt.2]⟩, hze, hwe,
            Or.inl ⟨by linarith [hzt.1, hwt.2], rfl⟩⟩)
        hg_int hg_nn hg_supp hz
  have htest_rl := weakType_box_testing hp hω hσ_wt hA0 hA_spec
    measurableSet_angularSubSquare (hright_sub.trans carlesonSquare_subset_ball) hc_pos hAI_pos
    (Q_dst := Q_left) fun {g} hg_int hg_nn hg_supp z hz ↦
      hardyKernelOp_lowerBound_angularSplit hα hα2 hlen0 hlen_hi hright_sub hleft_sub
        (θ := α * Real.pi / 4) (fun z hz w hw ↦ by
          obtain ⟨zt, hzt, hze⟩ := mem_circleArc_iff.mp hz.2.1
          obtain ⟨wt, hwt, hwe⟩ := mem_circleArc_iff.mp hw.2.1
          exact ⟨zt, ⟨hzt.1, by linarith [ht_mem.2, hzt.2]⟩,
            wt, ⟨by linarith [ht_mem.1, hwt.1], by linarith [hwt.2]⟩, hze, hwe,
            Or.inr ⟨by linarith [hzt.2, hwt.1], rfl⟩⟩)
        hg_int hg_nn hg_supp hz
  rw [ENNReal.ofReal_toReal (measure_ne_top diskArea QI)] at htest_lr htest_rl
  have hhalf : ∀ Q₁ Q₂ : Set ℂ,
      weightedDiskMeasure ω Q₂ = ENNReal.ofReal (1 / 2) * weightedDiskMeasure ω QI →
      weightedDiskMeasure ω Q₂ * (weightedDiskMeasure σ Q₁) ^ (p - 1) ≤
        ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2) →
      weightedDiskMeasure ω QI * (weightedDiskMeasure σ Q₁) ^ (p - 1) ≤
        (2 : ℝ≥0∞) * ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2) := fun Q₁ Q₂ hμ hbd ↦ by
    calc weightedDiskMeasure ω QI * (weightedDiskMeasure σ Q₁) ^ (p - 1)
        = (2 : ℝ≥0∞) * (ENNReal.ofReal (1 / 2) * weightedDiskMeasure ω QI *
            (weightedDiskMeasure σ Q₁) ^ (p - 1)) := by
            rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = (2 : ℝ≥0∞) * (weightedDiskMeasure ω Q₂ * (weightedDiskMeasure σ Q₁) ^ (p - 1)) := by
            rw [← hμ]
      _ ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2)) :=
            mul_le_mul_right hbd _
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2) := by ring
  have hω_left := hhalf Q_left Q_right hμ_right htest_lr
  have hω_right := hhalf Q_right Q_left hμ_left htest_rl
  have hσ_eq : weightedDiskMeasure σ QI =
      weightedDiskMeasure σ Q_left + weightedDiskMeasure σ Q_right := by
    rw [← measure_union (disjoint_angularSubSquare hlen1) measurableSet_angularSubSquare,
      angularSubSquare_union_eq ht_mem.1 ht_mem.2]
  have hσ_pow : (weightedDiskMeasure σ QI) ^ (p - 1) ≤
      (2 : ℝ≥0∞) ^ (p - 1) *
        max ((weightedDiskMeasure σ Q_left) ^ (p - 1))
          ((weightedDiskMeasure σ Q_right) ^ (p - 1)) := by
    have hmax : weightedDiskMeasure σ QI ≤
        2 * max (weightedDiskMeasure σ Q_left) (weightedDiskMeasure σ Q_right) := by
      rw [hσ_eq, two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc (weightedDiskMeasure σ QI) ^ (p - 1)
        ≤ (2 * max (weightedDiskMeasure σ Q_left) (weightedDiskMeasure σ Q_right)) ^ (p - 1) :=
          ENNReal.rpow_le_rpow hmax hp1.le
      _ = (2 : ℝ≥0∞) ^ (p - 1) *
            (max (weightedDiskMeasure σ Q_left) (weightedDiskMeasure σ Q_right)) ^ (p - 1) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp1.le
      _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
            max ((weightedDiskMeasure σ Q_left) ^ (p - 1))
              ((weightedDiskMeasure σ Q_right) ^ (p - 1)) := by
          refine mul_le_mul_right ?_ _
          rcases le_total (weightedDiskMeasure σ Q_left) (weightedDiskMeasure σ Q_right) with h | h
          · rw [max_eq_right h]; exact le_max_right _ _
          · rw [max_eq_left h]; exact le_max_left _ _
  have hprod_le : weightedDiskMeasure ω QI * (weightedDiskMeasure σ QI) ^ (p - 1) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * ((2 : ℝ≥0∞) * ENNReal.ofReal C₂ * (diskArea QI) ^ (p * α / 2)) := by
    refine (mul_le_mul_right hσ_pow _).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rcases le_total ((weightedDiskMeasure σ Q_left) ^ (p - 1))
        ((weightedDiskMeasure σ Q_right) ^ (p - 1)) with h | h
    · rw [max_eq_right h]; exact hω_right
    · rw [max_eq_left h]; exact hω_left
  refine hprod_le.trans_eq ?_
  have h2_eq : (2 : ℝ≥0∞) ^ (p - 1) * ((2 : ℝ≥0∞) * ENNReal.ofReal C₂) =
      ENNReal.ofReal (2 ^ p * C₂) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1) * 2)]
    congr 1
    rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  rw [← mul_assoc, h2_eq]

end Papers.arxiv_2504_09992
