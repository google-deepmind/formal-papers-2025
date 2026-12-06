module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.PeriodicSpacetimeJet

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Smooth Periodic Cutoff Approximation up to `t = 0`

This module proves shifted smooth periodic cutoff approximation up to `t = 0` for `H^1` functions
with `L^2(AddCircle L)` initial traces on `(0, T) × AddCircle L`, together with a bounded variant
yielding uniform `L^∞` control when `v, ∂_t v, ∂_x v ∈ L^∞`, for Giesselmann and Ranocha (2025).

## Main declarations

* `Papers.«arxiv-2508.04112».exists_smooth_periodic_cutoff_approx`: given `v, vt, vx ∈ L^2`
  with weak time/space derivatives on `(0, T) × AddCircle L`, initial trace
  `HasInitialL2Trace L v v₀`, and a smooth time cutoff `θ` supported in `(-∞, T)`, constructs a
  sequence `φ_n` of `C^∞` periodic spacetime functions vanishing for `t ≥ T` whose values, time
  derivatives, and spatial derivatives converge in `L^2((0, T) × AddCircle L)` to `θ v`,
  `θ' v + θ vt`, and `θ vx`, while `φ_n 0 → θ 0 • v₀` in `L^2(AddCircle L)`.
* `Papers.«arxiv-2508.04112».exists_bounded_smooth_periodic_cutoff_approx`: under the
  additional hypotheses `v, vt, vx ∈ L^∞((0, T) × AddCircle L)`, constructs the same smooth
  periodic cutoff sequence with a uniform `L^∞` bound on `φ_n`, `∂_t φ_n`, and `∂_x φ_n`.

## Source correspondence

* Section 2, Theorem 2.1: approximation of weak solutions and test
  multipliers up to `t = 0` by smooth periodic functions vanishing near `t = T`.
* Section 3: bounded smooth periodic cutoff approximation for `W^{m,∞}` weak partial
  jets.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Topology

private def zeroExtSlab {L : ℝ} (T : ℝ) (g : ℝ → AddCircle L → ℝ) : WithLp 2 (ℝ × ℝ) → ℝ :=
  fun z ↦ if (WithLp.ofLp z).1 ∈ Ioo 0 T then spacetimeCover g z else 0

private def shiftConvPeriodic {L : ℝ} [Fact (0 < L)] (T ε : ℝ)
    (ρ : ContDiffBump (0 : WithLp 2 (ℝ × ℝ))) (g : ℝ → AddCircle L → ℝ) :
    ℝ → AddCircle L → ℝ :=
  fun t ↦ AddCircle.liftIoc L 0 (fun ξ ↦
    (zeroExtSlab T g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
      (WithLp.toLp 2 (t + ε, ξ)))

private theorem zeroExtSlab_add_space_period {L : ℝ} (T : ℝ) (g : ℝ → AddCircle L → ℝ)
    (z : WithLp 2 (ℝ × ℝ)) :
    zeroExtSlab T g (z + L • spaceDir) = zeroExtSlab T g z := by
  simp only [zeroExtSlab, WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_spaceDir, Prod.smul_mk,
    smul_eq_mul, mul_zero, Prod.fst_add, add_zero, spacetimeCover_add_space_period]

private theorem measurePreserving_sub_left_vol (z : WithLp 2 (ℝ × ℝ)) :
    MeasurePreserving (fun y : WithLp 2 (ℝ × ℝ) ↦ z - y) volume volume := by
  have h : (fun y : WithLp 2 (ℝ × ℝ) ↦ z - y) = (fun w ↦ z + w) ∘ (fun y ↦ -y) := by
    ext y; simp [sub_eq_add_neg]
  rw [h]
  exact (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)

private theorem norm_convolution_le_essSup_of_normed
    (ρ : ContDiffBump (0 : WithLp 2 (ℝ × ℝ))) {F : WithLp 2 (ℝ × ℝ) → ℝ} {C : ℝ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_bdd : ∀ᵐ y ∂volume, ‖F y‖ ≤ C) (z : WithLp 2 (ℝ × ℝ)) :
    ‖(F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume)) z‖ ≤ C := by
  have hfl : (F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume)) z =
      ∫ y, ρ.normed volume y * F (z - y) := by
    rw [convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ), convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [hfl]
  have hF_shift : ∀ᵐ y ∂volume, ‖F (z - y)‖ ≤ C :=
    (measurePreserving_sub_left_vol z).quasiMeasurePreserving.ae hF_bdd
  have hρ_int : Integrable (fun y ↦ ρ.normed volume y * C) volume :=
    ρ.integrable_normed.mul_const C
  calc ‖∫ y, ρ.normed volume y * F (z - y)‖
      ≤ ∫ y, ‖ρ.normed volume y * F (z - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ρ.normed volume y * C := by
        refine integral_mono_ae ?_ hρ_int ?_
        · refine hρ_int.mono' ?_ ?_
          · exact (ρ.continuous_normed.aestronglyMeasurable.mul
              (hF_meas.comp_measurePreserving (measurePreserving_sub_left_vol z))).norm
          · filter_upwards [hF_shift] with y hy
            rw [norm_norm, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left hy (ρ.nonneg_normed y)
        · filter_upwards [hF_shift] with y hy
          rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed y)]
          exact mul_le_mul_of_nonneg_left hy (ρ.nonneg_normed y)
    _ = C := by rw [integral_mul_const, ρ.integral_normed, one_mul]

private theorem periodic_of_convolution_space_periodic {L : ℝ}
    {F : WithLp 2 (ℝ × ℝ) → ℝ} (hF : ∀ z, F (z + L • spaceDir) = F z)
    (K : WithLp 2 (ℝ × ℝ) → ℝ) :
    ∀ z, (F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] K) (z + L • spaceDir) =
      (F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] K) z := by
  intro z
  rw [convolution_def, convolution_def]
  refine (integral_add_right_eq_self
    (fun w ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).flip (F w)) (K (z + L • spaceDir - w)))
    (L • spaceDir)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have h1 : z + L • spaceDir - (w + L • spaceDir) = z - w := by abel
  change ((ContinuousLinearMap.lsmul ℝ ℝ).flip (F (w + L • spaceDir)))
      (K (z + L • spaceDir - (w + L • spaceDir))) =
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip (F w)) (K (z - w))
  rw [hF w, h1]

private theorem enorm_integral_mul_sq_le_lintegral
    (ρ : ContDiffBump (0 : WithLp 2 (ℝ × ℝ))) (h : WithLp 2 (ℝ × ℝ) → ℝ) :
    ‖∫ y, ρ.normed volume y * h y‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y, ENNReal.ofReal (ρ.normed volume y) * ‖h y‖ₑ ^ (2 : ℝ) := by
  have hρ_nn : ∀ y, 0 ≤ ρ.normed volume y := ρ.nonneg_normed
  have hρ_int : ∫⁻ y, ENNReal.ofReal (ρ.normed volume y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed (.of_forall hρ_nn),
      ρ.integral_normed, ENNReal.ofReal_one]
  by_cases hm : AEStronglyMeasurable (fun y ↦ ρ.normed volume y * h y) volume
  · calc ‖∫ y, ρ.normed volume y * h y‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ y, ‖ρ.normed volume y * h y‖ₑ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)
      _ = (∫⁻ y, ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) *
            (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) * ‖h y‖ₑ)) ^ (2 : ℝ) := by
          congr 1
          refine lintegral_congr fun y ↦ ?_
          rw [eNorm_mul, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / (2 : ℝ)) + 1 / (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
            ← ofReal_norm, Real.norm_of_nonneg (hρ_nn y)]
      _ ≤ ((∫⁻ y, (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ y, (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) * ‖h y‖ₑ) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ))) ^ (2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
          have hm1 : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)))
              volume := (ρ.continuous_normed.measurable.ennreal_ofReal.pow_const _).aemeasurable
          have hm2 : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) *
              ‖h y‖ₑ) volume := by
            have h1 : ∀ y, ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) * ‖h y‖ₑ =
                (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)))⁻¹ *
                  ‖ρ.normed volume y * h y‖ₑ := fun y ↦ by
              by_cases hy : ρ.normed volume y = 0
              · simp [hy]
              · have hpos : 0 < ENNReal.ofReal (ρ.normed volume y) :=
                  ENNReal.ofReal_pos.2 (lt_of_le_of_ne (hρ_nn y) (Ne.symm hy))
                have hrp_ne0 : ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) ≠ 0 :=
                  (ENNReal.rpow_pos hpos ENNReal.ofReal_ne_top).ne'
                have hrp_top : ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
                  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
                rw [eNorm_mul, Real.eNorm_eq_ofReal (hρ_nn y)]
                have hsplit : ENNReal.ofReal (ρ.normed volume y) =
                    ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) *
                      ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) := by
                  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
                    show (1 / (2 : ℝ)) + 1 / (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
                calc ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) * ‖h y‖ₑ
                    = ((ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)))⁻¹ *
                        ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ))) *
                        (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) * ‖h y‖ₑ) := by
                      rw [ENNReal.inv_mul_cancel hrp_ne0 hrp_top, one_mul]
                  _ = (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)))⁻¹ *
                        ((ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)) *
                          ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ))) * ‖h y‖ₑ) := by
                      simp only [mul_assoc]
                  _ = (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ)))⁻¹ *
                        (ENNReal.ofReal (ρ.normed volume y) * ‖h y‖ₑ) := by
                      rw [← hsplit]
            simp_rw [h1]
            exact hm1.inv.mul hm.eNorm
          simpa only [one_div, Pi.mul_apply] using
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hm1 hm2
      _ = ∫⁻ y, ENNReal.ofReal (ρ.normed volume y) * ‖h y‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
          have h1 : (∫⁻ y, (ENNReal.ofReal (ρ.normed volume y) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) = 1 := by
            simp_rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
            exact hρ_int
          rw [h1, one_mul]
          refine lintegral_congr fun y ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
  · rw [integral_undef (fun hi ↦ hm hi.aestronglyMeasurable), eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

private theorem memLp_zeroExtSlab_strip {L T : ℝ} [hL : Fact (0 < L)]
    {g : ℝ → AddCircle L → ℝ}
    (hg : MemLp (Function.uncurry g) 2 ((volume.restrict (Ioo 0 T)).prod volume)) (a b : ℝ) :
    MemLp (zeroExtSlab T g) 2
      (volume.restrict {z : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp z).2 ∈ Ioo a b}) := by
  let S_ab : Set (WithLp 2 (ℝ × ℝ)) := {z | (WithLp.ofLp z).2 ∈ Ioo a b}
  let S_T : Set (WithLp 2 (ℝ × ℝ)) :=
    {z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo a b}
  have hST_m : MeasurableSet S_T :=
    (measurableSet_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst.measurable).inter
      (measurableSet_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd.measurable)
  have hSab_m : MeasurableSet S_ab :=
    measurableSet_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd.measurable
  have hpre : WithLp.toLp 2 ⁻¹' S_T = Ioo 0 T ×ˢ Ioo a b := by ext p; simp [S_T]
  have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo a b)))
      (volume.restrict S_T) := by
    have h := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding S_T
    rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have hmem_Iab : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo a b))) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b| / L)
    have hNsub : Ioo a b ⊆ Ioc (-(N : ℝ) * L) ((N : ℝ) * L) := fun x hx ↦ by
      have hNL : max |a| |b| < (N : ℝ) * L := (div_lt_iff₀ hL.out).1 hN
      have ha : -((N : ℝ) * L) < a := by
        have h1 : -a ≤ |a| := neg_le_abs a
        have h2 : |a| < (N : ℝ) * L := (le_max_left |a| |b|).trans_lt hNL
        linarith
      have hb : b < (N : ℝ) * L := (le_abs_self b).trans_lt ((le_max_right _ _).trans_lt hNL)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hper_k (k : ℤ) : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod
          (volume.restrict (Ioc ((k : ℝ) * L) ((k : ℝ) * L + L)))) :=
      hg.comp_measurePreserving
        ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
          (AddCircle.measurePreserving_mk L ((k : ℝ) * L)))
    have hunion : ∀ m : ℕ, MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod
          (volume.restrict (Ioc (-(N : ℝ) * L) (-(N : ℝ) * L + (m : ℝ) * L)))) := by
      intro m
      induction m with
      | zero =>
        have hemp : Ioc (-(N : ℝ) * L) (-(N : ℝ) * L + (0 : ℕ) * L) = ∅ := by
          ext x; simp
        rw [hemp, Measure.restrict_empty, Measure.prod_zero]
        rw [MemLp, eLpNorm_measure_zero]
        exact ENNReal.zero_lt_top
      | succ m ih =>
        set x₀ : ℝ := -(N : ℝ) * L + (m : ℝ) * L
        have hstep : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2
            ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioc x₀ (x₀ + L)))) := by
          simpa [x₀, Int.cast_add, Int.cast_neg, Int.cast_natCast, add_mul, neg_mul] using
            hper_k (-(N : ℤ) + m)
        have hdisj : Disjoint
            (Ioo 0 T ×ˢ Ioc (-(N : ℝ) * L) x₀) (Ioo 0 T ×ˢ Ioc x₀ (x₀ + L)) :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
        rw [Measure.prod_restrict] at ih hstep ⊢
        have hm1 : MeasurableSet (Ioo 0 T ×ˢ Ioc (-(N : ℝ) * L) x₀) :=
          measurableSet_Ioo.prod measurableSet_Ioc
        have hm2 : MeasurableSet (Ioo 0 T ×ˢ Ioc x₀ (x₀ + L)) :=
          measurableSet_Ioo.prod measurableSet_Ioc
        have hun : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2) 2
            ((volume.prod volume).restrict
              ((Ioo 0 T ×ˢ Ioc (-(N : ℝ) * L) x₀) ∪ (Ioo 0 T ×ˢ Ioc x₀ (x₀ + L)))) := by
          rw [← memLp_indicator_iff_restrict (hm1.union hm2).nullMeasurableSet,
            Set.indicator_union_of_disjoint hdisj]
          exact ((memLp_indicator_iff_restrict hm1.nullMeasurableSet).2 ih).add
            ((memLp_indicator_iff_restrict hm2.nullMeasurableSet).2 hstep)
        refine hun.mono_measure (Measure.restrict_mono (fun p hp ↦ ?_) le_rfl)
        rcases le_or_gt p.2 x₀ with hp2 | hp2
        · exact Or.inl ⟨hp.1, hp.2.1, hp2⟩
        · refine Or.inr ⟨hp.1, hp2, ?_⟩
          have : -(N : ℝ) * L + ((m + 1 : ℕ) : ℝ) * L = x₀ + L := by
            dsimp [x₀]; push_cast; ring
          linarith [hp.2.2]
    have h2N := hunion (2 * N)
    have hlen : -(N : ℝ) * L + ((2 * N : ℕ) : ℝ) * L = (N : ℝ) * L := by push_cast; ring
    rw [hlen] at h2N
    rw [Measure.prod_restrict] at h2N ⊢
    exact h2N.mono_measure (Measure.restrict_mono (prod_mono subset_rfl hNsub) le_rfl)
  have hmem_ST : MemLp (spacetimeCover g) 2 (volume.restrict S_T) := by
    have hsymm := hmp.symm (MeasurableEquiv.toLp 2 (ℝ × ℝ))
    refine (hmem_Iab.comp_measurePreserving hsymm).ae_eq (.of_forall fun z ↦ ?_)
    simp [spacetimeCover_apply]
  have hind : MemLp (S_T.indicator (spacetimeCover g)) 2 (volume.restrict S_ab) :=
    ((memLp_indicator_iff_restrict hST_m.nullMeasurableSet).2 hmem_ST).mono_measure
      Measure.restrict_le_self
  refine hind.ae_eq ?_
  filter_upwards [ae_restrict_mem hSab_m] with z hz
  by_cases ht : (WithLp.ofLp z).1 ∈ Ioo 0 T
  · have hmem : z ∈ S_T := ⟨ht, hz⟩
    rw [Set.indicator_of_mem hmem, zeroExtSlab, ite_eq_left ht]
  · have hnot : z ∉ S_T := fun h ↦ ht h.1
    rw [Set.indicator_of_notMem hnot, zeroExtSlab, ite_eq_right ht]

private theorem locallyIntegrable_zeroExtSlab {L T : ℝ} [Fact (0 < L)]
    {g : ℝ → AddCircle L → ℝ}
    (hg : MemLp (Function.uncurry g) 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
    LocallyIntegrable (zeroExtSlab T g) volume := by
  intro z
  set s : Set (WithLp 2 (ℝ × ℝ)) :=
    {w | (WithLp.ofLp w).1 ∈ Ioo ((WithLp.ofLp z).1 - 1) ((WithLp.ofLp z).1 + 1) ∧
      (WithLp.ofLp w).2 ∈ Ioo ((WithLp.ofLp z).2 - 1) ((WithLp.ofLp z).2 + 1)}
  have hs_open : IsOpen s :=
    (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
      (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd)
  refine ⟨s, hs_open.mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict s) := by
    refine ⟨?_⟩
    have hpre : WithLp.toLp 2 ⁻¹' s =
        Ioo ((WithLp.ofLp z).1 - 1) ((WithLp.ofLp z).1 + 1) ×ˢ
          Ioo ((WithLp.ofLp z).2 - 1) ((WithLp.ofLp z).2 + 1) := by ext p; simp [s]
    rw [Measure.restrict_apply_univ, ← (WithLp.volume_preserving_toLp ℝ ℝ).measure_preimage
      hs_open.measurableSet.nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have hsub : s ⊆ {w : WithLp 2 (ℝ × ℝ) |
      (WithLp.ofLp w).2 ∈ Ioo ((WithLp.ofLp z).2 - 1) ((WithLp.ofLp z).2 + 1)} := fun _ hw ↦ hw.2
  exact ((memLp_zeroExtSlab_strip hg ((WithLp.ofLp z).2 - 1)
    ((WithLp.ofLp z).2 + 1)).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two

private theorem spacetimeCover_shiftConvPeriodic {L T ε : ℝ} [Fact (0 < L)]
    (ρ : ContDiffBump (0 : WithLp 2 (ℝ × ℝ))) (g : ℝ → AddCircle L → ℝ)
    (z : WithLp 2 (ℝ × ℝ)) :
    spacetimeCover (shiftConvPeriodic T ε ρ g) z =
      (zeroExtSlab T g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
        (z + ε • timeDir) := by
  set convG := zeroExtSlab T g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume)
  have hper : ∀ w, convG (w + L • spaceDir) = convG w :=
    periodic_of_convolution_space_periodic (zeroExtSlab_add_space_period T g) (ρ.normed volume)
  set t := (WithLp.ofLp z).1
  set x := (WithLp.ofLp z).2
  have hshift : z + ε • timeDir = WithLp.toLp 2 (t + ε, x) :=
    (WithLp.ofLp_injective 2) (by ext <;> simp [t, x, timeDir_def])
  rw [spacetimeCover_apply, hshift]
  dsimp only [shiftConvPeriodic, AddCircle.liftIoc, Function.comp_apply]
  set ξ : ℝ := (AddCircle.equivIoc L 0 (x : AddCircle L) : ℝ)
  have hmod : (ξ : AddCircle L) = (x : AddCircle L) :=
    (AddCircle.measurableEquivIoc L 0).symm_apply_apply (x : AddCircle L)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmod
  obtain ⟨k, hk⟩ := hmod
  have hxk : x = ξ + (k : ℝ) * L := by
    have h1 : (k : ℝ) * L = -ξ + x := by simpa [zsmul_eq_mul] using hk
    linarith
  have hper_z : ∀ m : ℤ, ∀ p : WithLp 2 (ℝ × ℝ), convG (p + (m : ℝ) • (L • spaceDir)) =
      convG p := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro p; simp
    | succ m ih =>
      intro p
      have h1 : p + (((m : ℤ) + 1 : ℤ) : ℝ) • (L • spaceDir) =
          (p + ((m : ℤ) : ℝ) • (L • spaceDir)) + L • spaceDir := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [h1, hper, ih]
    | pred m ih =>
      intro p
      have h1 : (p + ((-(m : ℤ) - 1 : ℤ) : ℝ) • (L • spaceDir)) + L • spaceDir =
          p + ((-(m : ℤ) : ℤ) : ℝ) • (L • spaceDir) := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [← hper (p + ((-(m : ℤ) - 1 : ℤ) : ℝ) • (L • spaceDir)), h1, ih]
  have hvec : WithLp.toLp 2 (t + ε, x) =
      WithLp.toLp 2 (t + ε, ξ) + (k : ℝ) • (L • spaceDir) :=
    (WithLp.ofLp_injective 2) (by
      ext
      · simp [spaceDir_def]
      · simp [spaceDir_def, hxk])
  rw [hvec, hper_z k]
  rfl

private theorem eLpNorm_shiftConv_zero_sub_le {L T ε : ℝ} [hL : Fact (0 < L)]
    {v : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ}
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hv₀ : MemLp v₀ 2 volume) (ρ : ContDiffBump (0 : WithLp 2 (ℝ × ℝ)))
    (hεr : ρ.rOut < ε) (hεrT : ε + ρ.rOut < T) {η : ℝ≥0∞}
    (hη : ∀ y : WithLp 2 (ℝ × ℝ), y ∈ Metric.closedBall 0 ρ.rOut →
      eLpNorm (fun x : AddCircle L ↦
        v (ε - (WithLp.ofLp y).1) (x - ((WithLp.ofLp y).2 : AddCircle L)) - v₀ x) 2 volume ≤ η) :
    eLpNorm (fun x : AddCircle L ↦ shiftConvPeriodic T ε ρ v 0 x - v₀ x) 2 volume ≤ η := by
  set V := zeroExtSlab T v
  set convV := V ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume)
  set f : AddCircle L → ℝ := shiftConvPeriodic T ε ρ v 0
  have hconv_cont : Continuous convV :=
    (ρ.hasCompactSupport_normed.contDiff_convolution_right (n := (0 : ℕ∞))
      (ContinuousLinearMap.lsmul ℝ ℝ).flip (locallyIntegrable_zeroExtSlab hv)
      ρ.contDiff_normed).continuous
  have hf_meas : AEStronglyMeasurable (fun x ↦ f x - v₀ x) volume := by
    have hfm : Measurable f :=
      ((hconv_cont.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_const.prodMk continuous_id))).measurable.comp measurable_subtype_coe).comp
        (AddCircle.measurableEquivIoc L 0).measurable
    exact hfm.aestronglyMeasurable.sub hv₀.aestronglyMeasurable
  have hconv_int (x : AddCircle L) :
      Integrable (fun y : WithLp 2 (ℝ × ℝ) ↦ ρ.normed volume y *
        V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ)) - y)) volume := by
    set a := WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ))
    have hcomp_loc : IntegrableOn (fun y ↦ V (a - y)) (tsupport (ρ.normed volume)) volume := by
      have himg : IsCompact ((fun y ↦ a - y) '' tsupport (ρ.normed volume)) :=
        ρ.hasCompactSupport_normed.isCompact.image (continuous_const.sub continuous_id)
      have h1 := (locallyIntegrable_zeroExtSlab hv).integrableOn_isCompact himg
      have hmp := (measurePreserving_sub_left_vol a).restrict_preimage_emb
        (MeasurableEquiv.subLeft a).measurableEmbedding
        ((fun y ↦ a - y) '' tsupport (ρ.normed volume))
      have hsub : tsupport (ρ.normed volume) ⊆
          (fun y ↦ a - y) ⁻¹' ((fun y ↦ a - y) '' tsupport (ρ.normed volume)) :=
        subset_preimage_image _ _
      exact ((hmp.integrable_comp_emb
        (MeasurableEquiv.subLeft a).measurableEmbedding).2 h1).mono_measure
          (Measure.restrict_mono hsub le_rfl)
    have hρc : Continuous (ρ.normed volume) := ρ.continuous_normed
    obtain ⟨Cρ, hCρ⟩ := hρc.bounded_above_of_compact_support ρ.hasCompactSupport_normed
    have hmul : IntegrableOn (fun y ↦ ρ.normed volume y * V (a - y))
        (tsupport (ρ.normed volume)) volume :=
      hcomp_loc.bdd_mul hρc.aestronglyMeasurable.restrict (.of_forall hCρ)
    rw [← integrable_indicator_iff (isClosed_tsupport _).measurableSet] at hmul
    refine hmul.congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport (ρ.normed volume)
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
  have hdiff_eq (x : AddCircle L) :
      f x - v₀ x = ∫ y : WithLp 2 (ℝ × ℝ), ρ.normed volume y *
        (V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ)) - y) - v₀ x) := by
    have hfx : f x = ∫ y : WithLp 2 (ℝ × ℝ), ρ.normed volume y *
        V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ)) - y) := by
      have h0 : (0 : ℝ) + ε = ε := zero_add ε
      change convV (WithLp.toLp 2 (0 + ε, (AddCircle.equivIoc L 0 x : ℝ))) = _
      rw [h0, show convV = (ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V from
        convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ), convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hconst : v₀ x = ∫ y : WithLp 2 (ℝ × ℝ), ρ.normed volume y * v₀ x := by
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    rw [hfx]
    conv_lhs => rw [hconst]
    rw [← integral_sub (hconv_int x) (ρ.integrable_normed.mul_const (v₀ x))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); ring
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf_meas, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hmeas_prod : AEMeasurable (fun p : AddCircle L × WithLp 2 (ℝ × ℝ) ↦
      ENNReal.ofReal (ρ.normed volume p.2) *
        ‖V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 p.1 : ℝ)) - p.2) - v₀ p.1‖ₑ ^ (2 : ℝ))
      (volume.prod volume) := by
    have hρm : AEMeasurable (fun p : AddCircle L × WithLp 2 (ℝ × ℝ) ↦
        ENNReal.ofReal (ρ.normed volume p.2)) (volume.prod volume) :=
      ((ρ.continuous_normed.measurable.ennreal_ofReal).comp measurable_snd).aemeasurable
    have hv₀m : AEStronglyMeasurable (fun p : AddCircle L × WithLp 2 (ℝ × ℝ) ↦ v₀ p.1)
        (volume.prod volume) := hv₀.aestronglyMeasurable.comp_fst
    have hVm : AEStronglyMeasurable (fun p : AddCircle L × WithLp 2 (ℝ × ℝ) ↦
        V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 p.1 : ℝ)) - p.2)) (volume.prod volume) := by
      let Φ : AddCircle L × WithLp 2 (ℝ × ℝ) → ℝ × AddCircle L :=
        fun p ↦ (ε - (WithLp.ofLp p.2).1, p.1 - ((WithLp.ofLp p.2).2 : AddCircle L))
      have hΦ_eq : (fun p : AddCircle L × WithLp 2 (ℝ × ℝ) ↦
          V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 p.1 : ℝ)) - p.2)) =
          fun p ↦ if (Φ p).1 ∈ Ioo 0 T then Function.uncurry v (Φ p) else 0 := by
        ext ⟨x, y⟩
        have hx : ((AddCircle.equivIoc L 0 x : ℝ) : AddCircle L) = x :=
          (AddCircle.measurableEquivIoc L 0).symm_apply_apply x
        simp only [V, zeroExtSlab, Φ, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
          spacetimeCover_apply, QuotientAddGroup.mk_sub, hx, Function.uncurry_apply_pair]
      rw [hΦ_eq]
      have hV_prod_m : AEStronglyMeasurable
          (fun q : ℝ × AddCircle L ↦ if q.1 ∈ Ioo 0 T then Function.uncurry v q else 0)
          (volume.prod volume) := by
        have hv_res : MemLp (Function.uncurry v) 2
            ((volume.prod (volume : Measure (AddCircle L))).restrict (Ioo 0 T ×ˢ univ)) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]; exact hv
        have hind := (memLp_indicator_iff_restrict (measurableSet_Ioo.prod
          MeasurableSet.univ).nullMeasurableSet).2 hv_res
        exact hind.aestronglyMeasurable.congr (.of_forall fun ⟨t, x⟩ ↦ by
          by_cases ht : t ∈ Ioo 0 T <;> simp [Set.indicator, ht])
      have hΦ_qmp : QuasiMeasurePreserving Φ (volume.prod volume) (volume.prod volume) := by
        let ψ₁ : AddCircle L × WithLp 2 (ℝ × ℝ) → AddCircle L × (ℝ × ℝ) :=
          Prod.map id WithLp.ofLp
        let ψ₂ : AddCircle L × (ℝ × ℝ) → ℝ × AddCircle L :=
          fun p ↦ (ε - p.2.1, p.1 - (p.2.2 : AddCircle L))
        have hψ₁ : MeasurePreserving ψ₁ (volume.prod volume) (volume.prod (volume.prod volume)) :=
          (MeasurePreserving.id volume).prod (by
            rw [← Measure.volume_eq_prod]
            exact (WithLp.volume_preserving_toLp ℝ ℝ).symm (MeasurableEquiv.toLp 2 (ℝ × ℝ)))
        have hψ₂ : QuasiMeasurePreserving ψ₂ (volume.prod (volume.prod volume))
            (volume.prod volume) := by
          have hmψ₂ : Measurable ψ₂ :=
            (measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
              (measurable_fst.sub
                (AddCircle.measurable_mk'.comp (measurable_snd.comp measurable_snd)))
          refine ⟨hmψ₂.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
          rw [Measure.map_apply hmψ₂ hs]
          have hswap : ∀ u : ℝ, ∫⁻ t : ℝ, ∫⁻ x : AddCircle L,
              s.indicator 1 (ε - t, x - (u : AddCircle L)) ∂volume ∂volume = 0 := fun u ↦ by
            have h1 : ∀ t : ℝ, ∫⁻ x : AddCircle L,
                s.indicator 1 (ε - t, x - (u : AddCircle L)) ∂volume =
                ∫⁻ x : AddCircle L, s.indicator 1 (ε - t, x) ∂volume := fun t ↦
              lintegral_sub_right_eq_self (fun x ↦ s.indicator 1 (ε - t, x)) (u : AddCircle L)
            simp_rw [h1]
            rw [lintegral_sub_left_eq_self (fun t ↦ ∫⁻ x, s.indicator 1 (t, x) ∂volume) ε,
              ← lintegral_prod _ (measurable_one.indicator hs).aemeasurable,
              lintegral_indicator_one hs, hs0]
          have hzero : ∫⁻ p : AddCircle L × (ℝ × ℝ), (ψ₂ ⁻¹' s).indicator 1 p
              ∂(volume.prod (volume.prod volume)) = 0 := by
            rw [lintegral_prod_symm _ (measurable_one.indicator (hmψ₂ hs)).aemeasurable]
            calc ∫⁻ q : ℝ × ℝ, ∫⁻ x : AddCircle L, (ψ₂ ⁻¹' s).indicator 1 (x, q)
                  ∂volume ∂(volume.prod volume)
                = ∫⁻ u : ℝ, ∫⁻ t : ℝ, ∫⁻ x : AddCircle L,
                    s.indicator 1 (ε - t, x - (u : AddCircle L)) ∂volume ∂volume ∂volume := by
                  rw [lintegral_prod_symm _ ?_]
                  · rfl
                  · exact (measurable_one.indicator (hmψ₂ hs)).aemeasurable.lintegral_prod_left'
              _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume := lintegral_congr hswap
              _ = 0 := by simp
          simpa [lintegral_indicator_one (hmψ₂ hs)] using hzero
        exact QuasiMeasurePreserving.comp hψ₂ hψ₁.quasiMeasurePreserving
      exact hV_prod_m.comp_quasiMeasurePreserving hΦ_qmp
    exact hρm.mul ((hVm.sub hv₀m).eNorm.pow_const _)
  have hsq : (∫⁻ x : AddCircle L, ‖f x - v₀ x‖ₑ ^ (2 : ℝ)) ≤ η ^ (2 : ℝ) := by
    calc ∫⁻ x : AddCircle L, ‖f x - v₀ x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x : AddCircle L, ∫⁻ y : WithLp 2 (ℝ × ℝ),
            ENNReal.ofReal (ρ.normed volume y) *
              ‖V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ)) - y) - v₀ x‖ₑ ^ (2 : ℝ) := by
          refine lintegral_mono fun x ↦ ?_
          rw [hdiff_eq x]
          exact enorm_integral_mul_sq_le_lintegral ρ _
      _ = ∫⁻ y : WithLp 2 (ℝ × ℝ), ∫⁻ x : AddCircle L,
            ENNReal.ofReal (ρ.normed volume y) *
              ‖V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ)) - y) - v₀ x‖ₑ ^ (2 : ℝ) :=
          lintegral_lintegral_swap hmeas_prod
      _ ≤ ∫⁻ y : WithLp 2 (ℝ × ℝ), ENNReal.ofReal (ρ.normed volume y) * η ^ (2 : ℝ) := by
          refine lintegral_mono fun y ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          by_cases hy : y ∈ Metric.closedBall 0 ρ.rOut
          · refine mul_le_mul_right ?_ _
            have hy1 : |(WithLp.ofLp y).1| ≤ ρ.rOut := (WithLp.norm_fst_le (x := y)).trans
              (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
            have htIoo : ε - (WithLp.ofLp y).1 ∈ Ioo 0 T :=
              ⟨by linarith [(abs_le.1 hy1).2, hεr], by linarith [(abs_le.1 hy1).1, hεrT]⟩
            have hcongr : (∫⁻ x : AddCircle L,
                ‖V (WithLp.toLp 2 (ε, (AddCircle.equivIoc L 0 x : ℝ)) - y) - v₀ x‖ₑ ^ (2 : ℝ)) =
                ∫⁻ x : AddCircle L,
                  ‖v (ε - (WithLp.ofLp y).1) (x - ((WithLp.ofLp y).2 : AddCircle L)) -
                    v₀ x‖ₑ ^ (2 : ℝ) := by
              refine lintegral_congr fun x ↦ ?_
              have hx : ((AddCircle.equivIoc L 0 x : ℝ) : AddCircle L) = x :=
                (AddCircle.measurableEquivIoc L 0).symm_apply_apply x
              simp only [V, zeroExtSlab, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, htIoo,
                ↓reduceIte, spacetimeCover_apply, QuotientAddGroup.mk_sub, hx]
            rw [hcongr]
            have hηy := hη y hy
            by_cases hm_y : AEStronglyMeasurable (fun x : AddCircle L ↦
                v (ε - (WithLp.ofLp y).1) (x - ((WithLp.ofLp y).2 : AddCircle L)) - v₀ x) volume
            · rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm_y,
                eLpNorm'_eq_lintegral_eNorm] at hηy
              simp only [ENNReal.toReal_ofNat, one_div] at hηy
              calc (∫⁻ x : AddCircle L,
                      ‖v (ε - (WithLp.ofLp y).1) (x - ((WithLp.ofLp y).2 : AddCircle L)) -
                        v₀ x‖ₑ ^ (2 : ℝ))
                  = ((∫⁻ x : AddCircle L,
                      ‖v (ε - (WithLp.ofLp y).1) (x - ((WithLp.ofLp y).2 : AddCircle L)) -
                        v₀ x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
                    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
                _ ≤ η ^ (2 : ℝ) := ENNReal.rpow_le_rpow hηy (by norm_num)
            · rw [eLpNorm_of_not_aestronglyMeasurable hm_y, top_le_iff] at hηy
              rw [hηy, ENNReal.top_rpow_of_pos (by norm_num)]; exact le_top
          · have hρ0 : ρ.normed volume y = 0 :=
              image_eq_zero_of_notMem_tsupport (by rwa [ρ.tsupport_normed_eq])
            simp [hρ0]
      _ = η ^ (2 : ℝ) := by
          rw [lintegral_mul_const _ (ρ.continuous_normed.measurable.ennreal_ofReal),
            ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
              (.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one, one_mul]
  calc (∫⁻ x : AddCircle L, ‖f x - v₀ x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
      ≤ (η ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow hsq (by positivity)
    _ = η := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

private theorem tendsto_eLpNorm_shiftConv_sub {L T : ℝ} [hL : Fact (0 < L)]
    {g : ℝ → AddCircle L → ℝ}
    (hg : MemLp (Function.uncurry g) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (nhds 0))
    {ρ : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × ℝ))}
    (hρ_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (nhds 0)) :
    Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
      shiftConvPeriodic T (ε n) (ρ n) g p.1 p.2 - g p.1 p.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) := by
  set G := zeroExtSlab T g
  set S_box : Set (WithLp 2 (ℝ × ℝ)) := {z | (WithLp.ofLp z).2 ∈ Ioo (-L) (2 * L)}
  have hS_box_m : MeasurableSet S_box :=
    measurableSet_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd.measurable
  set G_cut : WithLp 2 (ℝ × ℝ) → ℝ := S_box.indicator G
  have hG_cut_mem : MemLp G_cut 2 volume :=
    (memLp_indicator_iff_restrict hS_box_m.nullMeasurableSet).2
      (memLp_zeroExtSlab_strip hg (-L) (2 * L))
  have hconv_tend : Tendsto (fun n ↦ eLpNorm
      (fun z : WithLp 2 (ℝ × ℝ) ↦
        (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
          (z + ε n • timeDir) - G_cut z) 2 volume) atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ eLpNorm
        (fun z : WithLp 2 (ℝ × ℝ) ↦
          (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume)) z -
            G_cut z) 2 volume) atTop (nhds 0) := by
      have h :=
        TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hρ_lim hG_cut_mem
      refine h.congr fun n ↦ eLpNorm_congr_ae (.of_forall fun z ↦ ?_)
      have hfl : (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume)) =
          ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G_cut :=
        convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
      change (((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G_cut) z - G_cut z) = _
      rw [hfl]
    have h2 : Tendsto (fun n ↦ eLpNorm
        (fun z : WithLp 2 (ℝ × ℝ) ↦ G_cut (z + ε n • timeDir) - G_cut z) 2 volume)
        atTop (nhds 0) := by
      have htr := hG_cut_mem.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top
      have hdir : Tendsto (fun n ↦ ε n • timeDir) atTop (nhds 0) := by
        simpa using hε_lim.smul_const timeDir
      exact htr.comp hdir
    have hsum : Tendsto (fun n ↦
        eLpNorm (fun z ↦ (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
            ((ρ n).normed volume)) z - G_cut z) 2 volume +
          eLpNorm (fun z ↦ G_cut (z + ε n • timeDir) - G_cut z) 2 volume) atTop (nhds 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hsplit : (fun z : WithLp 2 (ℝ × ℝ) ↦
        (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
          (z + ε n • timeDir) - G_cut z) =
        (fun z ↦ (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
          (z + ε n • timeDir) - G_cut (z + ε n • timeDir)) +
        (fun z ↦ G_cut (z + ε n • timeDir) - G_cut z) := by
      ext z; simp
    rw [hsplit]
    have htr_eq : eLpNorm (fun z ↦ (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
        ((ρ n).normed volume)) (z + ε n • timeDir) - G_cut (z + ε n • timeDir)) 2 volume =
        eLpNorm (fun z ↦ (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          ((ρ n).normed volume)) z - G_cut z) 2 volume := by
      have hconv_meas : AEStronglyMeasurable
          (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume)) volume :=
        ((ρ n).hasCompactSupport_normed.contDiff_convolution_right (n := (0 : ℕ∞))
          (ContinuousLinearMap.lsmul ℝ ℝ).flip (hG_cut_mem.locallyIntegrable one_le_two)
          (ρ n).contDiff_normed).continuous.aestronglyMeasurable
      exact eLpNorm_comp_measurePreserving (hconv_meas.sub hG_cut_mem.aestronglyMeasurable)
        (measurePreserving_add_right volume (ε n • timeDir))
    exact (eLpNorm_add_le one_le_two).trans (by rw [htr_eq])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv_tend
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hρ_lim.eventually (gt_mem_nhds hL.out)] with n hn
  have hmp_val : MeasurePreserving (fun y : AddCircle L ↦ (AddCircle.equivIoc L 0 y : ℝ))
      volume (volume.restrict (Ioc 0 (0 + L))) := by
    have h := (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L (a := 0))
    exact h
  have hmp_ioc : MeasurePreserving
      (fun p : ℝ × AddCircle L ↦ WithLp.toLp 2 (p.1, (AddCircle.equivIoc L 0 p.2 : ℝ)))
      ((volume.restrict (Ioo 0 T)).prod volume)
      (volume.restrict {z : WithLp 2 (ℝ × ℝ) |
        (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc 0 (0 + L)}) := by
    have h1 : MeasurePreserving (fun p : ℝ × AddCircle L ↦ (p.1, (AddCircle.equivIoc L 0 p.2 : ℝ)))
        ((volume.restrict (Ioo 0 T)).prod volume)
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioc 0 (0 + L)))) :=
      (MeasurePreserving.id _).prod hmp_val
    have h2 : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioc 0 (0 + L))))
        (volume.restrict {z : WithLp 2 (ℝ × ℝ) |
          (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc 0 (0 + L)}) := by
      have h := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage_emb
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding
        {z : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc 0 (0 + L)}
      have hpre : WithLp.toLp 2 ⁻¹' {z : WithLp 2 (ℝ × ℝ) |
          (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc 0 (0 + L)} =
          Ioo 0 T ×ˢ Ioc 0 (0 + L) := by ext p; simp
      rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact h2.comp h1
  have hagree : ∀ p : ℝ × AddCircle L, p.1 ∈ Ioo 0 T →
      shiftConvPeriodic T (ε n) (ρ n) g p.1 p.2 - g p.1 p.2 =
      (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
        (WithLp.toLp 2 (p.1, (AddCircle.equivIoc L 0 p.2 : ℝ)) + ε n • timeDir) -
        G_cut (WithLp.toLp 2 (p.1, (AddCircle.equivIoc L 0 p.2 : ℝ))) := by
    intro ⟨t, x⟩ ht
    set ξ : ℝ := (AddCircle.equivIoc L 0 x : ℝ)
    have hξ_mem : ξ ∈ Ioc 0 (0 + L) := (AddCircle.equivIoc L 0 x).2
    have hξ_coe : (ξ : AddCircle L) = x := (AddCircle.measurableEquivIoc L 0).symm_apply_apply x
    have hξ_box : WithLp.toLp 2 (t, ξ) ∈ S_box := by
      simp only [S_box, mem_ofPred_eq, mem_Ioo]
      exact ⟨by linarith [hξ_mem.1, hL.out], by linarith [hξ_mem.2, hL.out]⟩
    have ht' : (WithLp.ofLp (WithLp.toLp 2 (t, ξ))).1 ∈ Ioo 0 T := ht
    have hG_cut_val : G_cut (WithLp.toLp 2 (t, ξ)) = g t x := by
      dsimp only [G_cut, G]
      rw [Set.indicator_of_mem hξ_box, zeroExtSlab, ite_eq_left ht', spacetimeCover_toLp, hξ_coe]
    have hshift_eq : WithLp.toLp 2 (t, ξ) + ε n • timeDir = WithLp.toLp 2 (t + ε n, ξ) :=
      (WithLp.ofLp_injective 2) (by ext <;> simp [timeDir_def])
    rw [hG_cut_val, hshift_eq]
    congr 1
    change (G ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
        (WithLp.toLp 2 (t + ε n, ξ)) =
      (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
        (WithLp.toLp 2 (t + ε n, ξ))
    rw [convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ),
      convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ), convolution_def, convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases hy : y ∈ Metric.closedBall 0 (ρ n).rOut
    · have hy2 : |(WithLp.ofLp y).2| ≤ (ρ n).rOut := (WithLp.norm_snd_le (x := y)).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      have hsub_box : WithLp.toLp 2 (t + ε n, ξ) - y ∈ S_box := by
        simp only [S_box, mem_ofPred_eq, WithLp.ofLp_sub, Prod.snd_sub, mem_Ioo]
        exact ⟨by linarith [(abs_le.1 hy2).2, hξ_mem.1, hn],
          by linarith [(abs_le.1 hy2).1, hξ_mem.2, hn]⟩
      simp [G_cut, Set.indicator_of_mem hsub_box]
    · have hρ0 : (ρ n).normed volume y = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [(ρ n).tsupport_normed_eq])
      simp [hρ0]
  have hconv_cut_meas : AEStronglyMeasurable (fun z : WithLp 2 (ℝ × ℝ) ↦
      (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
        (z + ε n • timeDir) - G_cut z) volume :=
    (((ρ n).hasCompactSupport_normed.contDiff_convolution_right (n := (0 : ℕ∞))
      (ContinuousLinearMap.lsmul ℝ ℝ).flip (hG_cut_mem.locallyIntegrable one_le_two)
      (ρ n).contDiff_normed).continuous.comp
      (continuous_id.add continuous_const)).aestronglyMeasurable.sub
      hG_cut_mem.aestronglyMeasurable
  have hfst_Ioo : ∀ᵐ p : ℝ × AddCircle L ∂(volume.restrict (Ioo 0 T)).prod volume, p.1 ∈ Ioo 0 T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Eventually.of_forall fun _ ↦ ht)
  calc eLpNorm (fun p : ℝ × AddCircle L ↦
        shiftConvPeriodic T (ε n) (ρ n) g p.1 p.2 - g p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)
      = eLpNorm ((fun z : WithLp 2 (ℝ × ℝ) ↦
          (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
            (z + ε n • timeDir) - G_cut z) ∘
          fun p : ℝ × AddCircle L ↦ WithLp.toLp 2 (p.1, (AddCircle.equivIoc L 0 p.2 : ℝ))) 2
        ((volume.restrict (Ioo 0 T)).prod volume) :=
        eLpNorm_congr_ae (hfst_Ioo.mono fun p hp ↦ hagree p hp)
    _ = eLpNorm (fun z : WithLp 2 (ℝ × ℝ) ↦
          (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
            (z + ε n • timeDir) - G_cut z) 2
        (volume.restrict {z : WithLp 2 (ℝ × ℝ) |
          (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc 0 (0 + L)}) :=
        eLpNorm_comp_measurePreserving
          (hconv_cut_meas.mono_measure Measure.restrict_le_self) hmp_ioc
    _ ≤ eLpNorm (fun z : WithLp 2 (ℝ × ℝ) ↦
          (G_cut ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
            (z + ε n • timeDir) - G_cut z) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem ae_norm_zeroExtSlab_le {L T C : ℝ} [hL : Fact (0 < L)]
    {g : ℝ → AddCircle L → ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), ‖Function.uncurry g p‖ ≤ C) :
    ∀ᵐ z : WithLp 2 (ℝ × ℝ) ∂volume, ‖zeroExtSlab T g z‖ ≤ C := by
  have hk_ae (k : ℤ) : ∀ᵐ z : WithLp 2 (ℝ × ℝ) ∂volume.restrict
      {z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc ((k : ℝ) * L) ((k : ℝ) * L + L)},
      ‖spacetimeCover g z‖ ≤ C := by
    set Bk : Set (WithLp 2 (ℝ × ℝ)) :=
      {z | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioc ((k : ℝ) * L) ((k : ℝ) * L + L)}
    have hpre : WithLp.toLp 2 ⁻¹' Bk = Ioo 0 T ×ˢ Ioc ((k : ℝ) * L) ((k : ℝ) * L + L) := by
      ext p; simp [Bk]
    have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
        ((volume.restrict (Ioo 0 T)).prod
          (volume.restrict (Ioc ((k : ℝ) * L) ((k : ℝ) * L + L))))
        (volume.restrict Bk) := by
      have h := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage_emb
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding Bk
      rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    have hpull := ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
      (AddCircle.measurePreserving_mk L ((k : ℝ) * L))).quasiMeasurePreserving.ae hg_bdd
    have hsymm := hmp.symm (MeasurableEquiv.toLp 2 (ℝ × ℝ))
    exact (hsymm.quasiMeasurePreserving.ae hpull).mono fun z hz ↦ by
      rw [spacetimeCover_apply]
      exact hz
  have hcover : {z : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp z).1 ∈ Ioo 0 T} =
      ⋃ k : ℤ, {z : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp z).1 ∈ Ioo 0 T ∧
        (WithLp.ofLp z).2 ∈ Ioc ((k : ℝ) * L) ((k : ℝ) * L + L)} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hz1
      obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc hL.out (WithLp.ofLp z).2 0
      refine ⟨-k, hz1, ?_⟩
      have hk1 := hk.1
      simp only [zero_add, zsmul_eq_mul, mem_Ioc] at hk1 ⊢
      exact ⟨by push_cast; linarith [hk1.1], by push_cast; linarith [hk1.2]⟩
    · rintro ⟨_, hz1, _⟩; exact hz1
  have hslab_ae : ∀ᵐ z : WithLp 2 (ℝ × ℝ) ∂volume.restrict
      {z | (WithLp.ofLp z).1 ∈ Ioo 0 T}, ‖spacetimeCover g z‖ ≤ C := by
    rw [hcover, ae_restrict_iUnion_iff]
    exact hk_ae
  have hm_slab : MeasurableSet {z : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp z).1 ∈ Ioo 0 T} :=
    measurableSet_Ioo.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst.measurable
  filter_upwards [(ae_restrict_iff' hm_slab).1 hslab_ae] with z hz
  by_cases ht' : (WithLp.ofLp z).1 ∈ Ioo 0 T
  · rw [zeroExtSlab, ite_eq_left ht']; exact hz ht'
  · rw [zeroExtSlab, ite_eq_right ht', norm_zero]; exact hC

private theorem derivs_mul_shiftConvPeriodic {L T T₁ T₂ ε : ℝ} [hL : Fact (0 < L)]
    {v vt vx : ℝ → AddCircle L → ℝ} {θ : ℝ → ℝ}
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd_t : HasPeriodicWeakTimeDeriv L T v vt) (hd_x : HasPeriodicWeakSpaceDeriv L T v vx)
    (hθ : ContDiff ℝ ∞ θ) (hT₁_lt_T₂ : T₁ < T₂) (hθ_zero : ∀ t ≥ T₁, θ t = 0)
    (ρ : ContDiffBump (0 : WithLp 2 (ℝ × ℝ)))
    (hε_pos : 0 < ε) (hr_eq : ρ.rOut = ε / 2)
    (hε_T : ε ≤ (T - T₂) / 8) (hε_L : ε ≤ L / 8) :
    let φ : ℝ → AddCircle L → ℝ := fun t x ↦ θ t * shiftConvPeriodic T ε ρ v t x
    (∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      periodicTimeDeriv φ t x =
        deriv θ t * shiftConvPeriodic T ε ρ v t x + θ t * shiftConvPeriodic T ε ρ vt t x) ∧
    (∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      periodicSpaceDeriv (φ t) x = θ t * shiftConvPeriodic T ε ρ vx t x) := by
  intro φ
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hθ'_zero : ∀ t, T₂ ≤ t → deriv θ t = 0 := fun t ht ↦ by
    have hconst : θ =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Ioi_mem_nhds (hT₁_lt_T₂.trans_le ht)) fun s hs ↦
        hθ_zero s (le_of_lt hs)
    rw [hconst.deriv_eq]; simp
  have hd_t_V : TauCeti.HasWeakLineDerivOn volume (periodicSlab L T)
      (zeroExtSlab T v) (zeroExtSlab T vt) timeDir := by
    have hV_ae : spacetimeCover v =ᵐ[volume.restrict (periodicSlab L T)] zeroExtSlab T v :=
      (ae_restrict_iff' (periodicSlab L T).isOpen.measurableSet).2
        (.of_forall fun z hz ↦ by
          rw [SetLike.mem_coe, mem_periodicSlab] at hz
          rw [zeroExtSlab, ite_eq_left hz.1])
    have hVt_ae : spacetimeCover vt =ᵐ[volume.restrict (periodicSlab L T)] zeroExtSlab T vt :=
      (ae_restrict_iff' (periodicSlab L T).isOpen.measurableSet).2
        (.of_forall fun z hz ↦ by
          rw [SetLike.mem_coe, mem_periodicSlab] at hz
          rw [zeroExtSlab, ite_eq_left hz.1])
    exact ((hasPeriodicWeakTimeDeriv_iff.1 hd_t).congr_ae hV_ae).congr_ae_deriv hVt_ae
  have hd_x_V : TauCeti.HasWeakLineDerivOn volume (periodicSlab L T)
      (zeroExtSlab T v) (zeroExtSlab T vx) spaceDir := by
    have hV_ae : spacetimeCover v =ᵐ[volume.restrict (periodicSlab L T)] zeroExtSlab T v :=
      (ae_restrict_iff' (periodicSlab L T).isOpen.measurableSet).2
        (.of_forall fun z hz ↦ by
          rw [SetLike.mem_coe, mem_periodicSlab] at hz
          rw [zeroExtSlab, ite_eq_left hz.1])
    have hVx_ae : spacetimeCover vx =ᵐ[volume.restrict (periodicSlab L T)] zeroExtSlab T vx :=
      (ae_restrict_iff' (periodicSlab L T).isOpen.measurableSet).2
        (.of_forall fun z hz ↦ by
          rw [SetLike.mem_coe, mem_periodicSlab] at hz
          rw [zeroExtSlab, ite_eq_left hz.1])
    exact ((hasPeriodicWeakSpaceDeriv_iff.1 hd_x).congr_ae hV_ae).congr_ae_deriv hVx_ae
  have hball_in (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t < T₂) (ξ : ℝ) (hξ : ξ ∈ Ioc 0 (0 + L))
      (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ tsupport (ρ.normed volume)) :
      WithLp.toLp 2 (t + ε, ξ) - y ∈ periodicSlab L T := by
    rw [ρ.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right, hr_eq] at hy
    have hy1 : |(WithLp.ofLp y).1| ≤ ε / 2 := (WithLp.norm_fst_le (x := y)).trans hy
    have hy2 : |(WithLp.ofLp y).2| ≤ ε / 2 := (WithLp.norm_snd_le (x := y)).trans hy
    rw [mem_periodicSlab]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [WithLp.ofLp_sub, Prod.fst_sub]; linarith [(abs_le.1 hy1).2]
    · simp only [WithLp.ofLp_sub, Prod.fst_sub]; linarith [(abs_le.1 hy1).1]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub]; linarith [(abs_le.1 hy2).2, hξ.1, hL.out]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub]; linarith [(abs_le.1 hy2).1, hξ.2, hL.out]
  constructor
  · intro t ht x
    by_cases ht2 : t < T₂
    · set ξ : ℝ := (AddCircle.equivIoc L 0 x : ℝ)
      have hξ_mem : ξ ∈ Ioc 0 (0 + L) := (AddCircle.equivIoc L 0 x).2
      have hline := hd_t_V.hasLineDerivAt_convolution_right (locallyIntegrable_zeroExtSlab hv)
        (ρ.normed volume) ρ.contDiff_normed ρ.hasCompactSupport_normed
        (WithLp.toLp 2 (t + ε, ξ)) (hball_in t ht.1.le ht2 ξ hξ_mem)
      have h1 : (fun s : ℝ ↦
          (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ) + s • timeDir)) =
          fun s : ℝ ↦
            (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
              (WithLp.toLp 2 ((t + s) + ε, ξ)) := by
        ext s; congr 1; apply WithLp.ofLp_injective 2; ext <;> simp [timeDir_def]; ring
      rw [HasLineDerivAt, h1] at hline
      have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id t).sub_const t
      have hline' : HasDerivAt (fun s ↦
          (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 ((t + s) + ε, ξ)))
          ((zeroExtSlab T vt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ))) ((fun τ : ℝ ↦ τ - t) t) := by
        simpa only [sub_self] using hline
      have hdw : HasDerivAt (fun τ ↦ shiftConvPeriodic T ε ρ v τ x)
          (shiftConvPeriodic T ε ρ vt t x) t := by
        simpa [shiftConvPeriodic, AddCircle.liftIoc, ξ, Function.comp_def, add_sub_cancel] using
          HasDerivAt.comp (h := fun τ : ℝ ↦ τ - t) t hline' hsub
      have hdθ : HasDerivAt θ (deriv θ t) t := (hθ1.differentiable one_ne_zero t).hasDerivAt
      have hprod := hdθ.mul hdw
      have hfn : (θ * fun τ ↦ shiftConvPeriodic T ε ρ v τ x) = fun s ↦ φ s x := rfl
      rw [periodicTimeDeriv_apply, ← hfn]
      exact hprod.deriv
    · have hge : T₂ ≤ t := not_lt.1 ht2
      have hθ0 : θ t = 0 := hθ_zero t (hT₁_lt_T₂.le.trans hge)
      have hθ'0 : deriv θ t = 0 := hθ'_zero t hge
      have hφ0 : (fun τ ↦ φ τ x) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds (hT₁_lt_T₂.trans_le hge)) fun s hs ↦ by
          simp [φ, hθ_zero s (le_of_lt hs)]
      rw [periodicTimeDeriv_apply, hφ0.deriv_eq, hθ0, hθ'0]; simp
  · intro t ht x
    by_cases ht2 : t < T₂
    · set ξ : ℝ := (AddCircle.equivIoc L 0 x : ℝ)
      have hξ_mem : ξ ∈ Ioc 0 (0 + L) := (AddCircle.equivIoc L 0 x).2
      have hξ_coe : (ξ : AddCircle L) = x := (AddCircle.measurableEquivIoc L 0).symm_apply_apply x
      have hline := hd_x_V.hasLineDerivAt_convolution_right (locallyIntegrable_zeroExtSlab hv)
        (ρ.normed volume) ρ.contDiff_normed ρ.hasCompactSupport_normed
        (WithLp.toLp 2 (t + ε, ξ)) (hball_in t ht.1.le ht2 ξ hξ_mem)
      have h1 : (fun s : ℝ ↦
          (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ) + s • spaceDir)) =
          fun s : ℝ ↦
            (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
              (WithLp.toLp 2 (t + ε, ξ + s)) := by
        ext s; congr 1; apply WithLp.ofLp_injective 2; ext <;> simp [spaceDir_def]
      rw [HasLineDerivAt, h1] at hline
      have hsub : HasDerivAt (fun y : ℝ ↦ y - ξ) 1 ξ := (hasDerivAt_id ξ).sub_const ξ
      have hline' : HasDerivAt (fun s ↦
          (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ + s)))
          ((zeroExtSlab T vx ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ))) ((fun y : ℝ ↦ y - ξ) ξ) := by
        simpa only [sub_self] using hline
      have hdw_cov : HasDerivAt (fun y : ℝ ↦
          (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, y)))
          ((zeroExtSlab T vx ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ))) ξ := by
        simpa [Function.comp_def, add_sub_cancel] using
          HasDerivAt.comp (h := fun y : ℝ ↦ y - ξ) ξ hline' hsub
      have hcov_eq : spaceCover (φ t) = fun y : ℝ ↦ θ t *
          (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, y)) := by
        ext y
        have h1' := spacetimeCover_shiftConvPeriodic (T := T) (ε := ε) ρ v (WithLp.toLp 2 (t, y))
        have h2' : WithLp.toLp 2 (t, y) + ε • timeDir = WithLp.toLp 2 (t + ε, y) :=
          (WithLp.ofLp_injective 2) (by ext <;> simp [timeDir_def])
        rw [spaceCover_apply]; dsimp only [φ]
        rw [← spacetimeCover_toLp (shiftConvPeriodic T ε ρ v) t y, h1', h2']
      have hd_sp : HasDerivAt (spaceCover (φ t)) (θ t *
          (zeroExtSlab T vx ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ.normed volume))
            (WithLp.toLp 2 (t + ε, ξ))) ξ := by
        rw [hcov_eq]; exact hdw_cov.const_mul (θ t)
      have hper_eq : periodicSpaceDeriv (φ t) x = deriv (spaceCover (φ t)) ξ := by
        rw [← hξ_coe, periodicSpaceDeriv_coe]
      rw [hper_eq, hd_sp.deriv]; rfl
    · have hθ0 : θ t = 0 := hθ_zero t (hT₁_lt_T₂.le.trans (not_lt.1 ht2))
      have hφ0 : φ t = 0 := by ext y; simp [φ, hθ0]
      rw [hφ0, hθ0, zero_mul]
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [periodicSpaceDeriv_coe]
      have h0 : spaceCover (0 : AddCircle L → ℝ) = fun _ ↦ (0 : ℝ) := by
        ext; simp [spaceCover_apply]
      rw [h0]; simp

private theorem exists_smooth_periodic_cutoff_approx_core {L T : ℝ} [hL : Fact (0 < L)]
    {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} {θ : ℝ → ℝ}
    (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvx : MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd_t : HasPeriodicWeakTimeDeriv L T v vt)
    (hd_x : HasPeriodicWeakSpaceDeriv L T v vx)
    (hv₀ : HasInitialL2Trace L v v₀)
    (hθ : ContDiff ℝ ∞ θ)
    (hθ_supp : ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0) :
    ∃ (φ : ℕ → ℝ → AddCircle L → ℝ),
      (∀ n, ContDiff ℝ ∞ (spacetimeCover (φ n))) ∧
      (∀ n t x, T ≤ t → φ n t x = 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦ φ n p.1 p.2 - θ p.1 * v p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicTimeDeriv (φ n) p.1 p.2 - (deriv θ p.1 * v p.1 p.2 + θ p.1 * vt p.1 p.2)) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicSpaceDeriv (φ n p.1) p.2 - θ p.1 * vx p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ φ n 0 x - θ 0 * v₀ x) 2 volume)
        atTop (nhds 0) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume),
          ‖Function.uncurry v p‖ ≤ C ∧ ‖Function.uncurry vt p‖ ≤ C ∧
            ‖Function.uncurry vx p‖ ≤ C) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
          (∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
            |φ n t x| ≤ M ∧ |periodicTimeDeriv (φ n) t x| ≤ M ∧
              |periodicSpaceDeriv (φ n t) x| ≤ M)) := by
  obtain ⟨T₁, hT₁_lt, hθ_zero⟩ := hθ_supp
  set T₂ : ℝ := (max 0 T₁ + T) / 2
  have hT₁_lt_T₂ : T₁ < T₂ := by dsimp [T₂]; linarith [le_max_right 0 T₁]
  have hT₂_lt_T : T₂ < T := by dsimp [T₂]; linarith [max_lt hT hT₁_lt]
  set δ₀ : ℝ := min ((T - T₂) / 4) (L / 4)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith [hL.out])
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ.continuous.continuousOn : ContinuousOn θ (Icc 0 T))
  obtain ⟨Mθ', hMθ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hθ1.continuous_deriv le_rfl).continuousOn : ContinuousOn (deriv θ) (Icc 0 T))
  set Bθ : ℝ := max (max Mθ Mθ') 0
  have hBθ_nn : 0 ≤ Bθ := le_max_right _ _
  have hθ_bdd : ∀ t ∈ Ioo 0 T, |θ t| ≤ Bθ := fun t ht ↦ by
    have h1 : |θ t| ≤ Mθ := by simpa [Real.norm_eq_abs] using hMθ t (Ioo_subset_Icc_self ht)
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hθ'_bdd : ∀ t ∈ Ioo 0 T, |deriv θ t| ≤ Bθ := fun t ht ↦ by
    have h1 : |deriv θ t| ≤ Mθ' := by simpa [Real.norm_eq_abs] using hMθ' t (Ioo_subset_Icc_self ht)
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  let ε : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_le : ∀ n, ε n ≤ δ₀ / 2 := fun n ↦ by
    dsimp [ε]; exact div_le_div_of_nonneg_left hδ₀.le (by positivity) (by linarith)
  have hε_T : ∀ n, ε n ≤ (T - T₂) / 8 := fun n ↦
    (hε_le n).trans (by dsimp [δ₀]; linarith [min_le_left ((T - T₂) / 4) (L / 4)])
  have hε_L : ∀ n, ε n ≤ L / 8 := fun n ↦
    (hε_le n).trans (by dsimp [δ₀]; linarith [min_le_right ((T - T₂) / 4) (L / 4)])
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Nat.cast_add]; ring_nf
    simpa [ε, div_eq_mul_inv] using h1.const_mul δ₀
  let ρ : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × ℝ)) := fun n ↦
    ⟨ε n / 4, ε n / 2, by linarith [hε_pos n], by linarith [hε_pos n]⟩
  have hρ_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (nhds 0) := by
    simpa [ρ] using hε_lim.div_const 2
  let φ : ℕ → ℝ → AddCircle L → ℝ := fun n t x ↦ θ t * shiftConvPeriodic T (ε n) (ρ n) v t x
  have hφ_smooth (n : ℕ) : ContDiff ℝ ∞ (spacetimeCover (φ n)) := by
    have hcov : spacetimeCover (φ n) = fun z ↦ θ (WithLp.ofLp z).1 *
        (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume))
          (z + ε n • timeDir) := by
      ext z; rw [spacetimeCover_apply]; dsimp only [φ]
      rw [← spacetimeCover_apply (shiftConvPeriodic T (ε n) (ρ n) v) z,
        spacetimeCover_shiftConvPeriodic]
    have hcs : ContDiff ℝ ∞
        (zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume)) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_right (n := (⊤ : ℕ∞))
        (ContinuousLinearMap.lsmul ℝ ℝ).flip (locallyIntegrable_zeroExtSlab hv)
        (ρ n).contDiff_normed
    rw [hcov]
    exact (hθ.comp (contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff)).mul
      (hcs.comp (contDiff_id.add contDiff_const))
  have hderivs (n : ℕ) := derivs_mul_shiftConvPeriodic hv hd_t hd_x hθ hT₁_lt_T₂ hθ_zero (ρ n)
    (hε_pos n) rfl (hε_T n) (hε_L n)
  have hfst : ∀ᵐ p : ℝ × AddCircle L ∂(volume.restrict (Ioo 0 T)).prod volume, p.1 ∈ Ioo 0 T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Eventually.of_forall fun _ ↦ ht)
  have hshift_meas (n : ℕ) {g : ℝ → AddCircle L → ℝ}
      (hg : MemLp (Function.uncurry g) 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
      AEStronglyMeasurable (fun p : ℝ × AddCircle L ↦
        shiftConvPeriodic T (ε n) (ρ n) g p.1 p.2) ((volume.restrict (Ioo 0 T)).prod volume) := by
    have hc : Continuous (zeroExtSlab T g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
        ((ρ n).normed volume)) :=
      ((ρ n).hasCompactSupport_normed.contDiff_convolution_right (n := (0 : ℕ∞))
        (ContinuousLinearMap.lsmul ℝ ℝ).flip (locallyIntegrable_zeroExtSlab hg)
        (ρ n).contDiff_normed).continuous
    have hm : Measurable (fun p : ℝ × AddCircle L ↦ shiftConvPeriodic T (ε n) (ρ n) g p.1 p.2) :=
      hc.measurable.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp
        ((measurable_fst.add measurable_const).prodMk
          (measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc L 0).measurable.comp
            measurable_snd))))
    exact hm.aestronglyMeasurable
  refine ⟨φ, hφ_smooth, fun n t x ht ↦ by simp [φ, hθ_zero t (hT₁_lt.le.trans ht)],
    ?_, ?_, ?_, ?_, ?_⟩
  · have hw_lim := tendsto_eLpNorm_shiftConv_sub hv hε_lim hρ_lim
    have hlim_B : Tendsto (fun n ↦ ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
        shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul hw_lim (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_B (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hm : AEStronglyMeasurable (fun p : ℝ × AddCircle L ↦ φ n p.1 p.2 - θ p.1 * v p.1 p.2)
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      ((hθ.continuous.comp continuous_fst).aestronglyMeasurable.mul (hshift_meas n hv)).sub
        ((hθ.continuous.comp continuous_fst).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    calc eLpNorm (fun p : ℝ × AddCircle L ↦ φ n p.1 p.2 - θ p.1 * v p.1 p.2) 2
          ((volume.restrict (Ioo 0 T)).prod volume)
        ≤ eLpNorm (Bθ • fun p : ℝ × AddCircle L ↦
            shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2) 2
            ((volume.restrict (Ioo 0 T)).prod volume) := by
          refine eLpNorm_mono_ae hm ?_
          filter_upwards [hfst] with ⟨t, x⟩ ht
          simp only [φ, Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul, ← mul_sub, abs_mul,
            abs_of_nonneg hBθ_nn]
          exact mul_le_mul_of_nonneg_right (hθ_bdd t ht) (abs_nonneg _)
      _ = ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
            shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2) 2
            ((volume.restrict (Ioo 0 T)).prod volume) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hBθ_nn]
  · have hw_lim := tendsto_eLpNorm_shiftConv_sub hv hε_lim hρ_lim
    have hwt_lim := tendsto_eLpNorm_shiftConv_sub hvt hε_lim hρ_lim
    have hsum_lim : Tendsto (fun n ↦
        ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
          shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2) 2
          ((volume.restrict (Ioo 0 T)).prod volume) +
        ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
          shiftConvPeriodic T (ε n) (ρ n) vt p.1 p.2 - vt p.1 p.2) 2
          ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) := by
      simpa [mul_zero] using
        (ENNReal.Tendsto.const_mul hw_lim (Or.inr ENNReal.ofReal_ne_top)).add
          (ENNReal.Tendsto.const_mul hwt_lim (Or.inr ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hcongr : eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicTimeDeriv (φ n) p.1 p.2 - (deriv θ p.1 * v p.1 p.2 + θ p.1 * vt p.1 p.2)) 2
        ((volume.restrict (Ioo 0 T)).prod volume) =
        eLpNorm ((fun p : ℝ × AddCircle L ↦
            deriv θ p.1 * (shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2)) +
          (fun p : ℝ × AddCircle L ↦
            θ p.1 * (shiftConvPeriodic T (ε n) (ρ n) vt p.1 p.2 - vt p.1 p.2))) 2
          ((volume.restrict (Ioo 0 T)).prod volume) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hfst] with ⟨t, x⟩ ht
      rw [(hderivs n).1 t ht x]; simp only [Pi.add_apply]; ring
    rw [hcongr]
    have hm1 : AEStronglyMeasurable (fun p : ℝ × AddCircle L ↦
        deriv θ p.1 * (shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2))
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      (((hθ1.continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable).mul
        ((hshift_meas n hv).sub hv.aestronglyMeasurable)
    have hm2 : AEStronglyMeasurable (fun p : ℝ × AddCircle L ↦
        θ p.1 * (shiftConvPeriodic T (ε n) (ρ n) vt p.1 p.2 - vt p.1 p.2))
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      ((hθ.continuous.comp continuous_fst).aestronglyMeasurable).mul
        ((hshift_meas n hvt).sub hvt.aestronglyMeasurable)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · calc eLpNorm (fun p : ℝ × AddCircle L ↦
            deriv θ p.1 * (shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2)) 2
            ((volume.restrict (Ioo 0 T)).prod volume)
          ≤ eLpNorm (Bθ • fun p : ℝ × AddCircle L ↦
              shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2) 2
              ((volume.restrict (Ioo 0 T)).prod volume) := by
            refine eLpNorm_mono_ae hm1 ?_
            filter_upwards [hfst] with ⟨t, x⟩ ht
            simp only [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg hBθ_nn]
            exact mul_le_mul_of_nonneg_right (hθ'_bdd t ht) (abs_nonneg _)
        _ = ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
              shiftConvPeriodic T (ε n) (ρ n) v p.1 p.2 - v p.1 p.2) 2
              ((volume.restrict (Ioo 0 T)).prod volume) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hBθ_nn]
    · calc eLpNorm (fun p : ℝ × AddCircle L ↦
            θ p.1 * (shiftConvPeriodic T (ε n) (ρ n) vt p.1 p.2 - vt p.1 p.2)) 2
            ((volume.restrict (Ioo 0 T)).prod volume)
          ≤ eLpNorm (Bθ • fun p : ℝ × AddCircle L ↦
              shiftConvPeriodic T (ε n) (ρ n) vt p.1 p.2 - vt p.1 p.2) 2
              ((volume.restrict (Ioo 0 T)).prod volume) := by
            refine eLpNorm_mono_ae hm2 ?_
            filter_upwards [hfst] with ⟨t, x⟩ ht
            simp only [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg hBθ_nn]
            exact mul_le_mul_of_nonneg_right (hθ_bdd t ht) (abs_nonneg _)
        _ = ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
              shiftConvPeriodic T (ε n) (ρ n) vt p.1 p.2 - vt p.1 p.2) 2
              ((volume.restrict (Ioo 0 T)).prod volume) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hBθ_nn]
  · have hwx_lim := tendsto_eLpNorm_shiftConv_sub hvx hε_lim hρ_lim
    have hlim_B : Tendsto (fun n ↦ ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
        shiftConvPeriodic T (ε n) (ρ n) vx p.1 p.2 - vx p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul hwx_lim (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_B (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hmx : AEStronglyMeasurable (fun p : ℝ × AddCircle L ↦
        periodicSpaceDeriv (φ n p.1) p.2 - θ p.1 * vx p.1 p.2)
        ((volume.restrict (Ioo 0 T)).prod volume) := by
      refine (((hθ.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (hshift_meas n hvx)).sub
        ((hθ.continuous.comp continuous_fst).aestronglyMeasurable.mul
          hvx.aestronglyMeasurable)).congr ?_
      filter_upwards [hfst] with ⟨t, x⟩ ht
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair]
      rw [(hderivs n).2 t ht x]
    calc eLpNorm (fun p : ℝ × AddCircle L ↦
          periodicSpaceDeriv (φ n p.1) p.2 - θ p.1 * vx p.1 p.2) 2
          ((volume.restrict (Ioo 0 T)).prod volume)
        ≤ eLpNorm (Bθ • fun p : ℝ × AddCircle L ↦
            shiftConvPeriodic T (ε n) (ρ n) vx p.1 p.2 - vx p.1 p.2) 2
            ((volume.restrict (Ioo 0 T)).prod volume) := by
          refine eLpNorm_mono_ae hmx ?_
          filter_upwards [hfst] with ⟨t, x⟩ ht
          rw [(hderivs n).2 t ht x]
          simp only [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul, ← mul_sub, abs_mul,
            abs_of_nonneg hBθ_nn]
          exact mul_le_mul_of_nonneg_right (hθ_bdd t ht) (abs_nonneg _)
      _ = ENNReal.ofReal Bθ * eLpNorm (fun p : ℝ × AddCircle L ↦
            shiftConvPeriodic T (ε n) (ρ n) vx p.1 p.2 - vx p.1 p.2) 2
            ((volume.restrict (Ioo 0 T)).prod volume) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hBθ_nn]
  · have hv₀' := hasInitialL2Trace_iff.1 hv₀
    have hT₂_pos : 0 < T₂ := by dsimp [T₂]; linarith [le_max_left 0 T₁]
    have hw0_lim : Tendsto (fun n ↦ eLpNorm
        (fun x : AddCircle L ↦ shiftConvPeriodic T (ε n) (ρ n) v 0 x - v₀ x) 2 volume)
        atTop (nhds 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη_pos
      have hη2_pos : 0 < η / 2 := ENNReal.half_pos hη_pos.ne'
      have htr_ev := (ENNReal.tendsto_nhds_zero.1 hv₀'.2.2) (η / 2) hη2_pos
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at htr_ev
      obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := htr_ev
      have hshift_ev := (ENNReal.tendsto_nhds_zero.1
        (hv₀'.1.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top)) (η / 2) hη2_pos
      rw [Metric.eventually_nhds_iff] at hshift_ev
      obtain ⟨δ₂, hδ₂, hδ₂_le⟩ := hshift_ev
      filter_upwards [hε_lim.eventually (gt_mem_nhds (lt_min (half_pos hδ₁) (half_pos hδ₂)))]
        with n hn
      have hε_lt_δ₁ : 3 / 2 * ε n < δ₁ := by linarith [lt_min_iff.1 hn]
      have hε_lt_δ₂ : ε n / 2 < δ₂ := by linarith [lt_min_iff.1 hn]
      have hεr_lt_T : ε n + (ρ n).rOut < T := by
        have h1 := hε_T n; dsimp [ρ]; linarith
      refine eLpNorm_shiftConv_zero_sub_le hv hv₀'.1 (ρ n) (by dsimp [ρ]; linarith [hε_pos n])
        hεr_lt_T fun y hy ↦ ?_
      have hy1 : |(WithLp.ofLp y).1| ≤ ε n / 2 := (WithLp.norm_fst_le (x := y)).trans
        (by simpa [ρ, Metric.mem_closedBall, dist_zero_right] using hy)
      have hy2 : |(WithLp.ofLp y).2| ≤ ε n / 2 := (WithLp.norm_snd_le (x := y)).trans
        (by simpa [ρ, Metric.mem_closedBall, dist_zero_right] using hy)
      have hy1_lo : -(ε n / 2) ≤ (WithLp.ofLp y).1 := (abs_le.1 hy1).1
      have hy1_hi : (WithLp.ofLp y).1 ≤ ε n / 2 := (abs_le.1 hy1).2
      set τ := ε n - (WithLp.ofLp y).1
      set h : AddCircle L := -((WithLp.ofLp y).2 : AddCircle L)
      have hτ_pos : 0 < τ := by
        change 0 < ε n - (WithLp.ofLp y).1
        linarith [hε_pos n]
      have hτ_lt : τ < δ₁ := by
        change ε n - (WithLp.ofLp y).1 < δ₁
        linarith
      have hτ_le : eLpNorm (v τ - v₀) 2 volume ≤ η / 2 :=
        hδ₁_le ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact hτ_lt,
          hτ_pos⟩
      have hh_lt : dist h 0 < δ₂ := by
        rw [dist_zero_right, norm_neg]
        have h1 : ε n / 2 ≤ |L| / 2 := by rw [abs_of_pos hL.out]; linarith [hε_L n, hL.out]
        rw [(AddCircle.norm_coe_eq_abs_iff L hL.out.ne').2 (hy2.trans h1)]
        exact hy2.trans_lt hε_lt_δ₂
      have hsplit : (fun x : AddCircle L ↦ v τ (x - ((WithLp.ofLp y).2 : AddCircle L)) - v₀ x) =
          (fun x ↦ (v τ - v₀) (x + h)) + (fun x ↦ v₀ (x + h) - v₀ x) := by
        ext x; simp [h, sub_eq_add_neg]
      rw [hsplit]
      have hshift_v : eLpNorm (fun x : AddCircle L ↦ (v τ - v₀) (x + h)) 2 volume =
          eLpNorm (v τ - v₀) 2 volume := by
        by_cases hm : AEStronglyMeasurable (v τ - v₀) volume
        · exact eLpNorm_comp_measurePreserving hm (measurePreserving_add_right volume h)
        · have hm' : ¬ AEStronglyMeasurable (fun x : AddCircle L ↦ (v τ - v₀) (x + h)) volume :=
            fun h' ↦ hm (by
              have h'' : AEStronglyMeasurable
                  ((fun x : AddCircle L ↦ (v τ - v₀) (x + h)) ∘ (· + -h)) volume :=
                h'.comp_measurePreserving (measurePreserving_add_right volume (-h))
              have hfun : ((fun x : AddCircle L ↦ (v τ - v₀) (x + h)) ∘ (· + -h)) = v τ - v₀ := by
                ext x; simp
              rwa [hfun] at h'')
          rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable hm']
      calc eLpNorm ((fun x ↦ (v τ - v₀) (x + h)) + (fun x ↦ v₀ (x + h) - v₀ x)) 2 volume
          ≤ eLpNorm (fun x ↦ (v τ - v₀) (x + h)) 2 volume +
              eLpNorm (fun x ↦ v₀ (x + h) - v₀ x) 2 volume := eLpNorm_add_le one_le_two
        _ ≤ η / 2 + η / 2 := add_le_add (hshift_v ▸ hτ_le) (hδ₂_le hh_lt)
        _ = η := ENNReal.add_halves η
    have hlim_θ0 : Tendsto (fun n ↦ ‖θ 0‖ₑ * eLpNorm
        (fun x : AddCircle L ↦ shiftConvPeriodic T (ε n) (ρ n) v 0 x - v₀ x) 2 volume)
        atTop (nhds 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul hw0_lim (Or.inr eNorm_ne_top)
    refine hlim_θ0.congr fun n ↦ ?_
    have heq : (fun x : AddCircle L ↦ φ n 0 x - θ 0 * v₀ x) =
        θ 0 • fun x : AddCircle L ↦ shiftConvPeriodic T (ε n) (ρ n) v 0 x - v₀ x := by
      ext x; simp [φ, mul_sub]
    rw [heq, eLpNorm_const_smul]
  · intro C hC hbdd
    refine ⟨2 * Bθ * C, by positivity, fun n t ht x ↦ ?_⟩
    have hV_bdd := ae_norm_zeroExtSlab_le (T := T) hC (hbdd.mono fun _ h ↦ h.1)
    have hVt_bdd := ae_norm_zeroExtSlab_le (T := T) hC (hbdd.mono fun _ h ↦ h.2.1)
    have hVx_bdd := ae_norm_zeroExtSlab_le (T := T) hC (hbdd.mono fun _ h ↦ h.2.2)
    have hw_le (z : WithLp 2 (ℝ × ℝ)) :
        |(zeroExtSlab T v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          ((ρ n).normed volume)) z| ≤ C := by
      simpa only [Real.norm_eq_abs] using norm_convolution_le_essSup_of_normed (ρ n)
        (locallyIntegrable_zeroExtSlab hv).aestronglyMeasurable hV_bdd z
    have hwt_le (z : WithLp 2 (ℝ × ℝ)) :
        |(zeroExtSlab T vt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          ((ρ n).normed volume)) z| ≤ C := by
      simpa only [Real.norm_eq_abs] using norm_convolution_le_essSup_of_normed (ρ n)
        (locallyIntegrable_zeroExtSlab hvt).aestronglyMeasurable hVt_bdd z
    have hwx_le (z : WithLp 2 (ℝ × ℝ)) :
        |(zeroExtSlab T vx ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          ((ρ n).normed volume)) z| ≤ C := by
      simpa only [Real.norm_eq_abs] using norm_convolution_le_essSup_of_normed (ρ n)
        (locallyIntegrable_zeroExtSlab hvx).aestronglyMeasurable hVx_bdd z
    have h1 : |φ n t x| ≤ Bθ * C := by
      dsimp only [φ, shiftConvPeriodic, AddCircle.liftIoc, Function.comp_apply]
      rw [abs_mul]
      exact mul_le_mul (hθ_bdd t ht) (hw_le _) (abs_nonneg _) hBθ_nn
    have h2 : |periodicTimeDeriv (φ n) t x| ≤ 2 * Bθ * C := by
      rw [(hderivs n).1 t ht x]
      calc |deriv θ t * shiftConvPeriodic T (ε n) (ρ n) v t x +
              θ t * shiftConvPeriodic T (ε n) (ρ n) vt t x|
          ≤ |deriv θ t * shiftConvPeriodic T (ε n) (ρ n) v t x| +
              |θ t * shiftConvPeriodic T (ε n) (ρ n) vt t x| := abs_add_le _ _
        _ = |deriv θ t| * |shiftConvPeriodic T (ε n) (ρ n) v t x| +
              |θ t| * |shiftConvPeriodic T (ε n) (ρ n) vt t x| := by rw [abs_mul, abs_mul]
        _ ≤ Bθ * C + Bθ * C := add_le_add
              (mul_le_mul (hθ'_bdd t ht) (hw_le _) (abs_nonneg _) hBθ_nn)
              (mul_le_mul (hθ_bdd t ht) (hwt_le _) (abs_nonneg _) hBθ_nn)
        _ = 2 * Bθ * C := by ring
    have h3 : |periodicSpaceDeriv (φ n t) x| ≤ Bθ * C := by
      rw [(hderivs n).2 t ht x, abs_mul]
      exact mul_le_mul (hθ_bdd t ht) (hwx_le _) (abs_nonneg _) hBθ_nn
    exact ⟨h1.trans (by nlinarith [mul_nonneg hBθ_nn hC]), h2,
      h3.trans (by nlinarith [mul_nonneg hBθ_nn hC])⟩

/-- **Shifted smooth periodic cutoff approximation up to `t = 0`.** Given `v, vt, vx ∈ L^2` with
weak time and space derivatives on `(0, T) × AddCircle L`, initial trace `HasInitialL2Trace L v v₀`,
and a smooth time cutoff `θ` vanishing on `[T₁, ∞)` for some `T₁ < T`, there exists a sequence of
`C^∞` periodic spacetime functions `φ_n` vanishing for `t ≥ T` whose values, time derivatives, and
spatial derivatives converge in `L^2((0, T) × AddCircle L)` to `θ v`, `θ' v + θ vt`, and `θ vx`,
with initial traces converging in `L^2(AddCircle L)` to `θ(0) v₀`. -/
theorem exists_smooth_periodic_cutoff_approx {L T : ℝ} [Fact (0 < L)]
    {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} {θ : ℝ → ℝ}
    (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvx : MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd_t : HasPeriodicWeakTimeDeriv L T v vt)
    (hd_x : HasPeriodicWeakSpaceDeriv L T v vx)
    (hv₀ : HasInitialL2Trace L v v₀)
    (hθ : ContDiff ℝ ∞ θ)
    (hθ_supp : ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0) :
    ∃ (φ : ℕ → ℝ → AddCircle L → ℝ),
      (∀ n, ContDiff ℝ ∞ (spacetimeCover (φ n))) ∧
      (∀ n t x, T ≤ t → φ n t x = 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦ φ n p.1 p.2 - θ p.1 * v p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicTimeDeriv (φ n) p.1 p.2 - (deriv θ p.1 * v p.1 p.2 + θ p.1 * vt p.1 p.2)) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicSpaceDeriv (φ n p.1) p.2 - θ p.1 * vx p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ φ n 0 x - θ 0 * v₀ x) 2 volume)
        atTop (nhds 0) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, -⟩ :=
    exists_smooth_periodic_cutoff_approx_core hT hv hvt hvx hd_t hd_x hv₀ hθ hθ_supp
  exact ⟨φ, h1, h2, h3, h4, h5, h6⟩

/-- **Bounded shifted smooth periodic cutoff approximation up to `t = 0`.** Under the additional
assumption `v, vt, vx ∈ L^∞((0, T) × AddCircle L)`, the smooth periodic cutoff sequence `φ_n`
admits a uniform pointwise bound on `φ_n`, `∂_t φ_n`, and `∂_x φ_n` on `(0, T) × AddCircle L`. -/
theorem exists_bounded_smooth_periodic_cutoff_approx {L T : ℝ} [Fact (0 < L)]
    {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} {θ : ℝ → ℝ}
    (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    (hvx : MemLp (Function.uncurry vx) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    (hd_t : HasPeriodicWeakTimeDeriv L T v vt)
    (hd_x : HasPeriodicWeakSpaceDeriv L T v vx)
    (hv₀ : HasInitialL2Trace L v v₀)
    (hθ : ContDiff ℝ ∞ θ)
    (hθ_supp : ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0) :
    ∃ (φ : ℕ → ℝ → AddCircle L → ℝ) (M : ℝ),
      0 ≤ M ∧
      (∀ n, ContDiff ℝ ∞ (spacetimeCover (φ n))) ∧
      (∀ n t x, T ≤ t → φ n t x = 0) ∧
      (∀ n, ∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
        |φ n t x| ≤ M ∧ |periodicTimeDeriv (φ n) t x| ≤ M ∧
          |periodicSpaceDeriv (φ n t) x| ≤ M) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦ φ n p.1 p.2 - θ p.1 * v p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicTimeDeriv (φ n) p.1 p.2 - (deriv θ p.1 * v p.1 p.2 + θ p.1 * vt p.1 p.2)) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × AddCircle L ↦
        periodicSpaceDeriv (φ n p.1) p.2 - θ p.1 * vx p.1 p.2) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : AddCircle L ↦ φ n 0 x - θ 0 * v₀ x) 2 volume)
        atTop (nhds 0) := by
  have := isFiniteMeasure_prod_slab L T
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, hbdd⟩ :=
    exists_smooth_periodic_cutoff_approx_core hT
      (hv.mono_exponent le_top) (hvt.mono_exponent le_top) (hvx.mono_exponent le_top)
      hd_t hd_x hv₀ hθ hθ_supp
  set C : ℝ := max (max (eLpNorm (Function.uncurry v) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume)).toReal
    (eLpNorm (Function.uncurry vt) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal)
    (eLpNorm (Function.uncurry vx) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg.trans (le_max_right _ _)
  have hle_C {g : ℝ → AddCircle L → ℝ}
      (hg : MemLp (Function.uncurry g) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
      (hC_ge :
        (eLpNorm (Function.uncurry g) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal ≤ C) :
      ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), ‖Function.uncurry g p‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry g)
      (μ := (volume.restrict (Ioo 0 T)).prod volume)] with p hp
    have hfin :
        eLpNormEssSup (Function.uncurry g) ((volume.restrict (Ioo 0 T)).prod volume) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top.ne
    have hp' : ‖Function.uncurry g p‖ ≤ (eLpNormEssSup (Function.uncurry g)
        ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]; exact hp
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at hp'
    exact hp'.trans hC_ge
  have hae_all : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume),
      ‖Function.uncurry v p‖ ≤ C ∧ ‖Function.uncurry vt p‖ ≤ C ∧ ‖Function.uncurry vx p‖ ≤ C := by
    filter_upwards [hle_C hv ((le_max_left _ _).trans (le_max_left _ _)),
      hle_C hvt ((le_max_right _ _).trans (le_max_left _ _)),
      hle_C hvx (le_max_right _ _)] with p h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨M, hM_nn, hM⟩ := hbdd C hC_nn hae_all
  exact ⟨φ, M, hM_nn, h1, h2, hM, h3, h4, h5, h6⟩

end Papers.arxiv_2508_04112

end
