module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. K. Kazemi, S. M. Taheri, "Entropy of
   spatial network with applications to non-extensive statistical mechanics", arXiv:2502.13225
   (v1), https://arxiv.org/abs/2502.13225. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13225.ConnectionModels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Three-Dimensional Unit-Ball Pairwise Distance Density Law

This module derives the pairwise Euclidean distance distribution (`manu.tex:344-347`, Section 5.1,
Eq. (28)) directly from three-dimensional Lebesgue measure on the unit closed ball
$B_3 = \{x \in \mathbb{R}^3 \mid \|x\| \le 1\}$:

- `unitBall3DMeasure`: normalized Lebesgue probability measure on $B_3 \subset \mathbb{R}^3$.
- `instIsProbabilityMeasureUnitBall3DMeasure`: `IsProbabilityMeasure unitBall3DMeasure`.
- `map_dist_unitBall3DMeasure`: the pushforward of `unitBall3DMeasure.prod unitBall3DMeasure`
  under `(x, y) ↦ dist x y` equals `volume.withDensity` with density
  `Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity`.

## Main declarations

- `Papers.arxiv_2502_13225.unitBall3DMeasure`,
  `Papers.arxiv_2502_13225.unitBall3DMeasure_def`,
  `Papers.arxiv_2502_13225.instIsProbabilityMeasureUnitBall3DMeasure`,
  `Papers.arxiv_2502_13225.map_dist_unitBall3DMeasure`.

## Source correspondence

- `manu.tex`, Section 5.1, Eq. (28) (`manu.tex:344-347`):
  derives $f(x) = 3 x^2 (1 - \frac{3}{4} x + \frac{1}{16} x^3)$ on $[0, 2]$ from 3D Lebesgue
  volume on the unit ball.
-/

public section

open scoped ENNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2502_13225

/-- Uniform Lebesgue probability measure on the closed unit ball
$B_3 = \{x \in \mathbb{R}^3 \mid \|x\| \le 1\}$ in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitBall3DMeasure :
    Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ •
    volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Definitional unfolding of `unitBall3DMeasure`. -/
lemma unitBall3DMeasure_def :
    unitBall3DMeasure =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ •
        volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  rfl

private lemma volume_closedBall_fin_three_unit :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (Real.pi * 4 / 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three]
  simp

private lemma volume_closedBall_fin_three_unit_pos :
    0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [volume_closedBall_fin_three_unit, ENNReal.ofReal_pos]
  positivity

private lemma volume_closedBall_fin_three_unit_ne_top :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ ∞ := by
  rw [volume_closedBall_fin_three_unit]
  exact ENNReal.ofReal_ne_top

/-- `unitBall3DMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 3)`. -/
instance instIsProbabilityMeasureUnitBall3DMeasure :
    IsProbabilityMeasure unitBall3DMeasure := by
  refine ⟨?_⟩
  rw [unitBall3DMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel volume_closedBall_fin_three_unit_pos.ne'
    volume_closedBall_fin_three_unit_ne_top

private noncomputable def unitVec0 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_unitVec0 : ‖unitVec0‖ = 1 := by
  have hsq : ‖unitVec0‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [unitVec0, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg unitVec0]

private lemma unitVec0_apply_zero : unitVec0 0 = 1 := by
  simp [unitVec0]

private lemma unitVec0_apply_one : unitVec0 1 = 0 := by
  simp [unitVec0]

private lemma unitVec0_apply_two : unitVec0 2 = 0 := by
  simp [unitVec0]

private lemma volume_closedBall_inter_closedBall_eq_norm_smul
    (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall x r) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
        Metric.closedBall (‖x‖ • unitVec0) r) := by
  set w : EuclideanSpace ℝ (Fin 3) := ‖x‖ • unitVec0
  have hnorm : ‖x‖ = ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), norm_unitVec0, mul_one]
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Submodule.reflection (ℝ ∙ (x - w))ᗮ
  have hTx : T x = w := Submodule.reflection_sub hnorm
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hpre :
      T ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall w r) =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall x r := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      T.norm_map]
    refine and_congr_right fun _ ↦ ?_
    rw [← hTx, T.isometry.dist_eq z x]
  rw [← hpre, hmp.measure_preimage (MeasurableSet.inter measurableSet_closedBall
    measurableSet_closedBall).nullMeasurableSet]

private noncomputable def splitE3Equiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma measurePreserving_splitE3Equiv :
    MeasurePreserving splitE3Equiv volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h3.comp (h2.comp h1))

private lemma splitE3Equiv_symm_apply (u : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (splitE3Equiv.symm (u, y) 0 = u) ∧
      (splitE3Equiv.symm (u, y) 1 = y 0) ∧
      (splitE3Equiv.symm (u, y) 2 = y 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [splitE3Equiv] <;> rfl

private lemma norm_sq_splitE3Equiv_symm (u : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖splitE3Equiv.symm (u, y)‖ ^ 2 = u ^ 2 + ‖y‖ ^ 2 := by
  have h3 : ‖splitE3Equiv.symm (u, y)‖ ^ 2 =
      (splitE3Equiv.symm (u, y) 0) ^ 2 +
        (splitE3Equiv.symm (u, y) 1) ^ 2 +
        (splitE3Equiv.symm (u, y) 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h2 : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  obtain ⟨h0', h1', h2'⟩ := splitE3Equiv_symm_apply u y
  rw [h3, h2, h0', h1', h2']
  ring

private lemma dist_sq_splitE3Equiv_symm_smul (u s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dist (splitE3Equiv.symm (u, y)) (s • unitVec0) ^ 2 = (u - s) ^ 2 + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  have h2 : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  obtain ⟨h0', h1', h2'⟩ := splitE3Equiv_symm_apply u y
  simp only [Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    unitVec0_apply_zero, unitVec0_apply_one, unitVec0_apply_two, mul_one, mul_zero, sub_zero,
    Real.norm_eq_abs, sq_abs, h0', h1', h2', h2]
  ring

private lemma volume_fin_two_norm_sq_le (Rsq : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ^ 2 ≤ Rsq} =
      ENNReal.ofReal (Real.pi * max 0 Rsq) := by
  by_cases hR : Rsq < 0
  · have hemp : {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ^ 2 ≤ Rsq} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hR.trans_le (sq_nonneg _)
    rw [hemp, measure_empty, max_eq_left hR.le, mul_zero, ENNReal.ofReal_zero]
  · have hR0 : 0 ≤ Rsq := not_lt.mp hR
    have hset : {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ^ 2 ≤ Rsq} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt Rsq) := by
      ext y
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hy
        exact Real.le_sqrt_of_sq_le hy
      · intro hy
        calc ‖y‖ ^ 2 ≤ (Real.sqrt Rsq) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
          _ = Rsq := Real.sq_sqrt hR0
    rw [hset, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg Rsq), Real.sq_sqrt hR0,
      ← ENNReal.ofReal_mul hR0, max_eq_right hR0, mul_comm]

private lemma volume_closedBall_inter_closedBall_eq_integral (r s : ℝ) (hr : 0 ≤ r) :
    volume.real
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
          Metric.closedBall (s • unitVec0) r) =
      ∫ u in (-1 : ℝ)..1,
        Real.pi * max 0 (min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2)) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall (s • unitVec0) r
  let S' : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {p | ‖p.2‖ ^ 2 ≤ min (1 - p.1 ^ 2) (r ^ 2 - (p.1 - s) ^ 2)}
  have hS'_meas : MeasurableSet S' := by
    refine measurableSet_le (measurable_snd.norm.pow_const 2) ?_
    exact (measurable_const.sub (measurable_fst.pow_const 2)).min
      (measurable_const.sub ((measurable_fst.sub_const s).pow_const 2))
  have hpre : splitE3Equiv ⁻¹' S' = S := by
    ext x
    have hsplit : splitE3Equiv.symm (splitE3Equiv x) = x := splitE3Equiv.symm_apply_apply x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S', S, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ^ 2 ≤ 1 ^ 2 ↔ ‖x‖ ≤ 1 := by
      constructor
      · intro h
        nlinarith [norm_nonneg x]
      · intro h
        exact pow_le_pow_left₀ (norm_nonneg x) h 2
    have h2 : dist x (s • unitVec0) ^ 2 ≤ r ^ 2 ↔ dist x (s • unitVec0) ≤ r := by
      constructor
      · intro h
        nlinarith [dist_nonneg (x := x) (y := s • unitVec0), hr]
      · intro h
        exact pow_le_pow_left₀ dist_nonneg h 2
    rw [← h1, ← h2]
    conv_rhs => rw [← hsplit]
    rw [norm_sq_splitE3Equiv_symm, dist_sq_splitE3Equiv_symm_smul, one_pow, le_min_iff]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith, by linarith⟩
  have hvol : volume S = (volume.prod volume) S' := by
    rw [← hpre, measurePreserving_splitE3Equiv.measure_preimage hS'_meas.nullMeasurableSet]
  have hprod : (volume.prod volume) S' =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.pi * max 0 (min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2))) := by
    rw [Measure.prod_apply hS'_meas]
    refine lintegral_congr fun u ↦ ?_
    have hsec : Prod.mk u ⁻¹' S' =
        {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ^ 2 ≤ min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2)} := rfl
    rw [hsec, volume_fin_two_norm_sq_le]
  let g : ℝ → ℝ := fun u ↦ Real.pi * max 0 (min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2))
  have hg_cont : Continuous g := by
    refine continuous_const.mul (continuous_const.max ?_)
    exact (continuous_const.sub (continuous_id.pow 2)).min
      (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
  have hg_nonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦ mul_nonneg Real.pi_pos.le (le_max_left _ _)
  have hg_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → g u = 0 := by
    intro u hu
    have hsq : 1 < u ^ 2 := by
      rcases not_and_or.mp hu with hlt | hgt
      · nlinarith [not_le.mp hlt]
      · nlinarith [not_le.mp hgt]
    have hmin : min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2) ≤ 0 :=
      (min_le_left _ _).trans (by linarith)
    simp [g, max_eq_left hmin]
  have hlint :
      (∫⁻ u : ℝ, ENNReal.ofReal (g u)) = ENNReal.ofReal (∫ u in (-1 : ℝ)..1, g u) := by
    have hIcc :
        (∫⁻ u : ℝ, ENNReal.ofReal (g u)) = ∫⁻ u in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (g u) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · simp [hu]
      · simp [hu, hg_supp u hu]
    have hint : IntegrableOn g (Set.Icc (-1 : ℝ) 1) :=
      hg_cont.continuousOn.integrableOn_Icc
    rw [hIcc, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nonneg)]
  rw [measureReal_def, hvol, hprod, hlint, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ hg_nonneg u

private noncomputable def ballInterVolumeFormula (r s : ℝ) : ℝ :=
  if s + r ≤ 1 then Real.pi * 4 / 3 * r ^ 3
  else if s ≤ r - 1 then Real.pi * 4 / 3
  else Real.pi * (1 + r - s) ^ 2 * (s ^ 2 + 2 * s * (1 + r) - 3 * (1 - r) ^ 2) / (12 * s)

private lemma volume_real_closedBall_inter_smul_eq (r s : ℝ) (hr0 : 0 < r)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    volume.real
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
          Metric.closedBall (s • unitVec0) r) =
      ballInterVolumeFormula r s := by
  by_cases h1 : s + r ≤ 1
  · have hsub : Metric.closedBall (s • unitVec0) r ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      intro y hy
      simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have hnorm_s : ‖s • unitVec0‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_unitVec0, mul_one]
      calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y (s • unitVec0) + dist (s • unitVec0) 0 := dist_triangle y (s • unitVec0) 0
        _ = dist y (s • unitVec0) + ‖s • unitVec0‖ := by rw [dist_zero_right]
        _ ≤ r + s := add_le_add hy hnorm_s.le
        _ ≤ 1 := by linarith
    rw [Set.inter_eq_right.mpr hsub, measureReal_def,
      EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity), ballInterVolumeFormula]
    simp [h1]
    ring
  · by_cases h2 : s ≤ r - 1
    · have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
          Metric.closedBall (s • unitVec0) r := by
        intro y hy
        simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
        have hnorm_s : ‖s • unitVec0‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_unitVec0, mul_one]
        calc dist y (s • unitVec0) ≤ ‖y‖ + ‖s • unitVec0‖ := dist_le_norm_add_norm y _
          _ ≤ 1 + s := add_le_add hy hnorm_s.le
          _ ≤ r := by linarith
      rw [Set.inter_eq_left.mpr hsub, measureReal_def, volume_closedBall_fin_three_unit,
        ENNReal.toReal_ofReal (by positivity), ballInterVolumeFormula]
      simp [h1, h2]
    · have hsr : 1 < s + r := not_le.mp h1
      have hrs : r - 1 < s := not_le.mp h2
      rw [ballInterVolumeFormula]
      simp only [h1, ↓reduceIte, h2]
      rw [volume_closedBall_inter_closedBall_eq_integral r s hr0.le]
      let g : ℝ → ℝ := fun u ↦ Real.pi * max 0 (min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2))
      change ∫ u in (-1 : ℝ)..1, g u = _
      set u0 : ℝ := (s ^ 2 + 1 - r ^ 2) / (2 * s)
      have h_m1_sr : -1 < s - r := by linarith
      have h_sr_u0 : s - r < u0 := by
        dsimp only [u0]
        rw [lt_div_iff₀ (by linarith)]
        nlinarith [show (1 - (s - r)) * (1 + (s - r)) > 0 from
          mul_pos (by linarith) (by linarith)]
      have h_u0_1 : u0 < 1 := by
        dsimp only [u0]
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [show (r - (1 - s)) * (r + (1 - s)) > 0 from
          mul_pos (by linarith) (by linarith)]
      have hg_cont : Continuous g := by
        refine continuous_const.mul (continuous_const.max ?_)
        exact (continuous_const.sub (continuous_id.pow 2)).min
          (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
      have hint1 : IntervalIntegrable g volume (-1) (s - r) :=
        hg_cont.intervalIntegrable _ _
      have hint2 : IntervalIntegrable g volume (s - r) u0 :=
        hg_cont.intervalIntegrable _ _
      have hint3 : IntervalIntegrable g volume u0 1 :=
        hg_cont.intervalIntegrable _ _
      have hint23 : IntervalIntegrable g volume (s - r) 1 :=
        hg_cont.intervalIntegrable _ _
      have hsplit : ∫ u in (-1 : ℝ)..1, g u =
          (∫ u in (-1 : ℝ)..(s - r), g u) +
            ((∫ u in (s - r)..u0, g u) + ∫ u in u0..1, g u) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint23,
          ← intervalIntegral.integral_add_adjacent_intervals hint2 hint3]
      have hI1 : ∫ u in (-1 : ℝ)..(s - r), g u = 0 := by
        have hzero : ∫ u in (-1 : ℝ)..(s - r), (0 : ℝ) = 0 := intervalIntegral.integral_zero
        rw [← hzero]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le h_m1_sr.le] at hu
        have hr_le : r ^ 2 - (u - s) ^ 2 ≤ 0 := by nlinarith [hu.2]
        have hmin : min (1 - u ^ 2) (r ^ 2 - (u - s) ^ 2) ≤ 0 := (min_le_right _ _).trans hr_le
        simp [g, max_eq_left hmin]
      have hdiff_id : ∀ u : ℝ,
          (1 - u ^ 2) - (r ^ 2 - (u - s) ^ 2) = 2 * s * (u0 - u) := by
        intro u
        dsimp only [u0]
        field_simp [hs0.ne']
        ring
      have hI2 : ∫ u in (s - r)..u0, g u =
          ∫ u in (s - r)..u0, Real.pi * (r ^ 2 - (u - s) ^ 2) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le h_sr_u0.le] at hu
        have hr_nn : 0 ≤ r ^ 2 - (u - s) ^ 2 := by
          have hus : s - r ≤ u := hu.1.le
          have hus2 : u ≤ s + r := hu.2.trans (h_u0_1.le.trans (by linarith))
          nlinarith
        have hle : r ^ 2 - (u - s) ^ 2 ≤ 1 - u ^ 2 := by
          have := hdiff_id u
          nlinarith [hu.2, hs0]
        simp [g, min_eq_right hle, max_eq_right hr_nn]
      have hI3 : ∫ u in u0..1, g u = ∫ u in u0..1, Real.pi * (1 - u ^ 2) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le h_u0_1.le] at hu
        have h1_nn : 0 ≤ 1 - u ^ 2 := by
          have hum1 : -1 ≤ u := (h_m1_sr.trans h_sr_u0).le.trans hu.1.le
          nlinarith [hu.2]
        have hle : 1 - u ^ 2 ≤ r ^ 2 - (u - s) ^ 2 := by
          have := hdiff_id u
          nlinarith [hu.1, hs0]
        simp [g, min_eq_left hle, max_eq_right h1_nn]
      have hI2_val : ∫ u in (s - r)..u0, Real.pi * (r ^ 2 - (u - s) ^ 2) =
          Real.pi * (r ^ 2 * u0 - (u0 - s) ^ 3 / 3) -
            Real.pi * (r ^ 2 * (s - r) - ((s - r) - s) ^ 3 / 3) := by
        have hderiv : ∀ u ∈ Set.uIcc (s - r) u0,
            HasDerivAt (fun t : ℝ ↦ Real.pi * (r ^ 2 * t - (t - s) ^ 3 / 3))
              (Real.pi * (r ^ 2 - (u - s) ^ 2)) u := by
          intro u _
          have hd1 : HasDerivAt (fun t : ℝ ↦ r ^ 2 * t) (r ^ 2) u := by
            simpa using (hasDerivAt_id u).const_mul (r ^ 2)
          have hd2 : HasDerivAt (fun t : ℝ ↦ (t - s) ^ 3 / 3)
              ((3 * (u - s) ^ 2 * 1) / 3) u := by
            exact (((hasDerivAt_id u).sub_const s).pow 3).div_const 3
          convert (hd1.sub hd2).const_mul Real.pi using 1
          ring
        have hcont : Continuous (fun t : ℝ ↦ Real.pi * (r ^ 2 - (t - s) ^ 2)) := by fun_prop
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
      have hI3_val : ∫ u in u0..1, Real.pi * (1 - u ^ 2) =
          Real.pi * (1 - 1 ^ 3 / 3) - Real.pi * (u0 - u0 ^ 3 / 3) := by
        have hderiv : ∀ u ∈ Set.uIcc u0 1,
            HasDerivAt (fun t : ℝ ↦ Real.pi * (t - t ^ 3 / 3))
              (Real.pi * (1 - u ^ 2)) u := by
          intro u _
          have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
          have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) ((3 * u ^ 2) / 3) u :=
            (hasDerivAt_pow 3 u).div_const 3
          convert (hd1.sub hd2).const_mul Real.pi using 1
          ring
        have hcont : Continuous (fun t : ℝ ↦ Real.pi * (1 - t ^ 2)) := by fun_prop
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
      rw [hsplit, hI1, zero_add, hI2, hI3, hI2_val, hI3_val]
      dsimp only [u0]
      field_simp [hs0.ne']
      ring

private lemma radial_integral_ballInterVolumeFormula (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) :
    ∫ s in (0 : ℝ)..1, s ^ 2 * ballInterVolumeFormula r s =
      Real.pi * (4 / 9) * (r ^ 3 - 9 / 16 * r ^ 4 + 1 / 32 * r ^ 6) := by
  let a : ℝ := |1 - r|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha1 : a ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let P1 : ℝ → ℝ := fun s ↦ s ^ 2 * (Real.pi * 4 / 3 * min 1 (r ^ 3))
  let P2 : ℝ → ℝ := fun s ↦
    Real.pi / 12 * (s * (1 + r - s) ^ 2 * (s ^ 2 + 2 * s * (1 + r) - 3 * (1 - r) ^ 2))
  have hP1_eq : ∀ s ∈ Set.uIoc 0 a,
      s ^ 2 * ballInterVolumeFormula r s = P1 s := by
    intro s hs
    rw [Set.uIoc_of_le ha0] at hs
    by_cases hr1 : r ≤ 1
    · have ha_eq : a = 1 - r := abs_of_nonneg (sub_nonneg.mpr hr1)
      have hs_le : s + r ≤ 1 := by linarith [hs.2, ha_eq]
      have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0.le hr1
      simp only [ballInterVolumeFormula, hs_le, ↓reduceIte, P1, min_eq_right hr3]
    · have hr1' : 1 < r := not_le.mp hr1
      have ha_eq : a = r - 1 := by
        dsimp only [a]
        rw [abs_of_neg (sub_neg.mpr hr1')]
        ring
      have hsr : ¬ (s + r ≤ 1) := by linarith [hs.1, hr1']
      have hs_le : s ≤ r - 1 := by linarith [hs.2, ha_eq]
      have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1'.le
      simp only [ballInterVolumeFormula, hsr, ↓reduceIte, hs_le, P1, min_eq_left hr3]
      ring
  have hP2_eq : ∀ s ∈ Set.uIoc a 1,
      s ^ 2 * ballInterVolumeFormula r s = P2 s := by
    intro s hs
    rw [Set.uIoc_of_le ha1] at hs
    have ha_lt_s : a < s := hs.1
    have h1 : ¬ (s + r ≤ 1) := by
      have : 1 - r ≤ a := le_abs_self _
      linarith
    have h2 : ¬ (s ≤ r - 1) := by
      have : r - 1 ≤ a := by rw [← neg_sub]; exact neg_le_abs _
      linarith
    have hs0 : s ≠ 0 := (ha0.trans_lt ha_lt_s).ne'
    simp only [ballInterVolumeFormula, h1, ↓reduceIte, h2, P2]
    field_simp [hs0]
  have hcP1 : Continuous P1 := by unfold P1; fun_prop
  have hcP2 : Continuous P2 := by unfold P2; fun_prop
  have hint1 : IntervalIntegrable (fun s ↦ s ^ 2 * ballInterVolumeFormula r s) volume 0 a :=
    (hcP1.intervalIntegrable 0 a).congr fun s hs ↦ (hP1_eq s hs).symm
  have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * ballInterVolumeFormula r s) volume a 1 :=
    (hcP2.intervalIntegrable a 1).congr fun s hs ↦ (hP2_eq s hs).symm
  have hsplit : ∫ s in (0 : ℝ)..1, s ^ 2 * ballInterVolumeFormula r s =
      (∫ s in (0 : ℝ)..a, P1 s) + ∫ s in a..1, P2 s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hP1_eq s hs),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hP2_eq s hs)]
  have hI1 : ∫ s in (0 : ℝ)..a, P1 s =
      a ^ 3 / 3 * (Real.pi * 4 / 3 * min 1 (r ^ 3)) := by
    have hderiv : ∀ s ∈ Set.uIcc 0 a,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 * (Real.pi * 4 / 3 * min 1 (r ^ 3))) (P1 s) s := by
      intro s _
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) ((3 * s ^ 2) / 3) s :=
        (hasDerivAt_pow 3 s).div_const 3
      convert hd.mul_const (Real.pi * 4 / 3 * min 1 (r ^ 3)) using 1
      dsimp only [P1]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcP1.intervalIntegrable 0 a)]
    ring
  let F2 : ℝ → ℝ := fun s ↦
    Real.pi / 12 *
      (s ^ 6 / 6 - 3 * (1 + r ^ 2) * s ^ 4 / 2 + 8 * (1 + r ^ 3) * s ^ 3 / 3 -
        3 * (1 - r) ^ 2 * (1 + r) ^ 2 * s ^ 2 / 2)
  have hI2 : ∫ s in a..1, P2 s = F2 1 - F2 a := by
    have hderiv : ∀ s ∈ Set.uIcc a 1, HasDerivAt F2 (P2 s) s := by
      intro s _
      have hd6 : HasDerivAt (fun t : ℝ ↦ t ^ 6 / 6) ((6 * s ^ 5) / 6) s :=
        (hasDerivAt_pow 6 s).div_const 6
      have hd4 : HasDerivAt (fun t : ℝ ↦ 3 * (1 + r ^ 2) * t ^ 4 / 2)
          (3 * (1 + r ^ 2) * (4 * s ^ 3) / 2) s := by
        simpa using ((hasDerivAt_pow 4 s).const_mul (3 * (1 + r ^ 2))).div_const 2
      have hd3 : HasDerivAt (fun t : ℝ ↦ 8 * (1 + r ^ 3) * t ^ 3 / 3)
          (8 * (1 + r ^ 3) * (3 * s ^ 2) / 3) s := by
        simpa using ((hasDerivAt_pow 3 s).const_mul (8 * (1 + r ^ 3))).div_const 3
      have hd2 : HasDerivAt (fun t : ℝ ↦ 3 * (1 - r) ^ 2 * (1 + r) ^ 2 * t ^ 2 / 2)
          (3 * (1 - r) ^ 2 * (1 + r) ^ 2 * (2 * s) / 2) s := by
        simpa using
          ((hasDerivAt_pow 2 s).const_mul (3 * (1 - r) ^ 2 * (1 + r) ^ 2)).div_const 2
      convert (((hd6.sub hd4).add hd3).sub hd2).const_mul (Real.pi / 12) using 1
      dsimp only [P2]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcP2.intervalIntegrable a 1)
  rw [hsplit, hI1, hI2]
  by_cases hr1 : r ≤ 1
  · have ha_eq : a = 1 - r := abs_of_nonneg (sub_nonneg.mpr hr1)
    have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0.le hr1
    rw [ha_eq, min_eq_right hr3]
    dsimp only [F2]
    ring
  · have hr1' : 1 < r := not_le.mp hr1
    have ha_eq : a = r - 1 := by
      dsimp only [a]
      rw [abs_of_neg (sub_neg.mpr hr1')]
      ring
    have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1'.le
    rw [ha_eq, min_eq_left hr3]
    dsimp only [F2]
    ring

private lemma ballInterVolumeFormula_nonneg {r s : ℝ} (hr0 : 0 < r)
    (hs0 : 0 < s) (hs1 : s ≤ 1) : 0 ≤ ballInterVolumeFormula r s := by
  rw [← volume_real_closedBall_inter_smul_eq r s hr0 hs0 hs1]
  exact measureReal_nonneg

private lemma ballInterVolumeFormula_le {r s : ℝ} (hr0 : 0 < r)
    (hs0 : 0 < s) (hs1 : s ≤ 1) : ballInterVolumeFormula r s ≤ Real.pi * 4 / 3 := by
  rw [← volume_real_closedBall_inter_smul_eq r s hr0 hs0 hs1]
  have hle : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
        Metric.closedBall (s • unitVec0) r) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    measure_mono Set.inter_subset_left
  have hreal : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
        Metric.closedBall (s • unitVec0) r) ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_mono volume_closedBall_fin_three_unit_ne_top hle
  have hreal_unit : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi * 4 / 3 := by
    rw [measureReal_def, volume_closedBall_fin_three_unit, ENNReal.toReal_ofReal (by positivity)]
  exact hreal.trans_eq hreal_unit

private lemma measurable_ballInterVolumeFormula (r : ℝ) :
    Measurable (ballInterVolumeFormula r) := by
  unfold ballInterVolumeFormula
  refine Measurable.ite (measurableSet_le (measurable_id.add_const r) measurable_const)
    measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  fun_prop

private lemma measure_unitBall3DMeasure_prod_dist_Iic (r : ℝ) :
    (unitBall3DMeasure.prod unitBall3DMeasure)
        {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | Dist.dist p.1 p.2 ≤ r} =
      (volume.withDensity
        (fun t ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)))
        (Set.Iic r) := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hset_meas :
      MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        Dist.dist p.1 p.2 ≤ r} :=
    measurableSet_le measurable_dist measurable_const
  have hrhs_eq :
      (volume.withDensity
        (fun t ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)))
        (Set.Iic r) =
      ∫⁻ t in Set.Iic r,
        ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t) :=
    withDensity_apply _ measurableSet_Iic
  by_cases hr0 : r ≤ 0
  · have hrhs_zero :
        (volume.withDensity
          (fun t ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)))
          (Set.Iic r) = 0 := by
      rw [hrhs_eq]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact ((measurable_unitBall3DPairDistDensity.indicator
          measurableSet_Icc).ennreal_ofReal).aemeasurable
      · have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Iic r)), t ≠ (0 : ℝ) := by
          have hvol : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
            rw [ae_iff]
            simp [measure_singleton]
          exact ae_mono Measure.restrict_le_self hvol
        filter_upwards [ae_restrict_mem measurableSet_Iic, hne0] with t ht ht0
        by_cases ht2 : t ∈ Set.Icc (0 : ℝ) 2
        · exact absurd (le_antisymm (ht.trans hr0) ht2.1) ht0
        · simp [ht2]
    have hlhs_zero :
        (unitBall3DMeasure.prod unitBall3DMeasure)
          {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | Dist.dist p.1 p.2 ≤ r} =
          0 := by
      rw [Measure.prod_apply hset_meas]
      refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun x ↦ ?_)
      · exact Measurable.aemeasurable
          (measurable_measure_prodMk_left hset_meas)
      · have hsub : {y : EuclideanSpace ℝ (Fin 3) | Dist.dist x y ≤ r} ⊆ {x} := by
          intro y hy
          have h0 : Dist.dist x y = 0 := le_antisymm (hy.trans hr0) dist_nonneg
          exact (dist_eq_zero.mp h0).symm
        refine nonpos_iff_eq_zero.mp ?_
        calc unitBall3DMeasure {y | Dist.dist x y ≤ r}
            ≤ unitBall3DMeasure {x} := measure_mono hsub
          _ = (volume B)⁻¹ * volume.restrict B {x} := by
              simp [unitBall3DMeasure_def, smul_eq_mul, B]
          _ ≤ (volume B)⁻¹ * volume {x} := by
              gcongr
              exact Measure.restrict_le_self
          _ = 0 := by simp [measure_singleton]
    rw [hlhs_zero, hrhs_zero]
  · have hr0_pos : 0 < r := not_le.mp hr0
    by_cases hr2 : 2 ≤ r
    · have hlhs_one :
          (unitBall3DMeasure.prod unitBall3DMeasure)
            {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | Dist.dist p.1 p.2 ≤ r} =
            1 := by
        have hsub : B ×ˢ B ⊆
            {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | Dist.dist p.1 p.2 ≤ r} := by
          rintro ⟨x, y⟩ ⟨hx, hy⟩
          simp only [Set.mem_ofPred_eq, B, Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
          calc Dist.dist x y ≤ Dist.dist x 0 + Dist.dist 0 y := dist_triangle x 0 y
            _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
            _ ≤ 1 + 1 := add_le_add hx hy
            _ ≤ r := by linarith
        have hB1 : unitBall3DMeasure B = 1 := by
          rw [unitBall3DMeasure_def, smul_apply, smul_eq_mul,
            Measure.restrict_apply hB_meas, Set.inter_self]
          exact ENNReal.inv_mul_cancel volume_closedBall_fin_three_unit_pos.ne'
            volume_closedBall_fin_three_unit_ne_top
        have hprod1 : (unitBall3DMeasure.prod unitBall3DMeasure) (B ×ˢ B) = 1 := by
          rw [Measure.prod_prod, hB1, mul_one]
        exact le_antisymm (prob_le_one) (hprod1.symm.trans_le (measure_mono hsub))
      have hcont_dens : Continuous unitBall3DPairDistDensity := by
        have heq : unitBall3DPairDistDensity =
            fun x ↦ 3 * x ^ 2 * (1 - 3 / 4 * x + 1 / 16 * x ^ 3) :=
          funext unitBall3DPairDistDensity_def
        rw [heq]
        fun_prop
      have hrhs_one :
          (volume.withDensity
            (fun t ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)))
            (Set.Iic r) = 1 := by
        rw [hrhs_eq]
        have hIcc :
            (∫⁻ t in Set.Iic r,
              ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)) =
            ∫⁻ t in Set.Icc (0 : ℝ) 2, ENNReal.ofReal (unitBall3DPairDistDensity t) := by
          rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht2 : t ∈ Set.Icc (0 : ℝ) 2
          · have htr : t ∈ Set.Iic r := ht2.2.trans hr2
            simp [ht2, htr]
          · simp [ht2]
        have hint : IntegrableOn unitBall3DPairDistDensity (Set.Icc 0 2) :=
          hcont_dens.continuousOn.integrableOn_Icc
        rw [hIcc, ← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
            unitBall3DPairDistDensity_nonneg ht.1 ht.2),
          integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
          integral_unitBall3DPairDistDensity, ENNReal.ofReal_one]
      rw [hlhs_one, hrhs_one]
    · have hr2_lt : r < 2 := not_le.mp hr2
      have hcont_dens : Continuous unitBall3DPairDistDensity := by
        have heq : unitBall3DPairDistDensity =
            fun x ↦ 3 * x ^ 2 * (1 - 3 / 4 * x + 1 / 16 * x ^ 3) :=
          funext unitBall3DPairDistDensity_def
        rw [heq]
        fun_prop
      have hrhs_val :
          (volume.withDensity
            (fun t ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)))
            (Set.Iic r) =
          ENNReal.ofReal (r ^ 3 - 9 / 16 * r ^ 4 + 1 / 32 * r ^ 6) := by
        rw [hrhs_eq]
        have hIcc :
            (∫⁻ t in Set.Iic r,
              ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity t)) =
            ∫⁻ t in Set.Icc (0 : ℝ) r, ENNReal.ofReal (unitBall3DPairDistDensity t) := by
          rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t ↦ ?_
          by_cases htr : t ∈ Set.Icc (0 : ℝ) r
          · have ht2 : t ∈ Set.Icc (0 : ℝ) 2 := ⟨htr.1, htr.2.trans hr2_lt.le⟩
            have htic : t ∈ Set.Iic r := htr.2
            simp [htr, ht2, htic]
          · by_cases htic : t ∈ Set.Iic r
            · have ht0 : ¬ (0 ≤ t) := fun h ↦ htr ⟨h, htic⟩
              have ht2 : t ∉ Set.Icc (0 : ℝ) 2 := fun h ↦ ht0 h.1
              simp [htr, ht2, htic]
            · simp [htr, htic]
        have hint : IntegrableOn unitBall3DPairDistDensity (Set.Icc 0 r) :=
          hcont_dens.continuousOn.integrableOn_Icc
        rw [hIcc, ← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
            unitBall3DPairDistDensity_nonneg ht.1 (ht.2.trans hr2_lt.le)),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr0_pos.le]
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
            HasDerivAt (fun t : ℝ ↦ t ^ 3 - 9 / 16 * t ^ 4 + 1 / 32 * t ^ 6)
              (unitBall3DPairDistDensity x) x := by
          intro x _
          have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
            simpa using hasDerivAt_pow 3 x
          have h4 : HasDerivAt (fun t : ℝ ↦ 9 / 16 * t ^ 4) (9 / 16 * (4 * x ^ 3)) x := by
            simpa using (hasDerivAt_pow 4 x).const_mul (9 / 16 : ℝ)
          have h6 : HasDerivAt (fun t : ℝ ↦ 1 / 32 * t ^ 6) (1 / 32 * (6 * x ^ 5)) x := by
            simpa using (hasDerivAt_pow 6 x).const_mul (1 / 32 : ℝ)
          convert (h3.sub h4).add h6 using 1
          rw [unitBall3DPairDistDensity_def]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont_dens.intervalIntegrable 0 r)]
        congr 1
        ring
      have hlhs_prod :
          (unitBall3DMeasure.prod unitBall3DMeasure)
            {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | Dist.dist p.1 p.2 ≤ r} =
          (volume B)⁻¹ * (volume B)⁻¹ *
            ∫⁻ x in B, volume (B ∩ Metric.closedBall x r) := by
        rw [Measure.prod_apply hset_meas, unitBall3DMeasure_def, lintegral_smul_measure,
          smul_eq_mul, ← lintegral_indicator hB_meas]
        have hcongr :
            (∫⁻ a : EuclideanSpace ℝ (Fin 3),
              B.indicator (fun a ↦ ((volume B)⁻¹ • volume.restrict B)
                (Prod.mk a ⁻¹' {p | Dist.dist p.1 p.2 ≤ r})) a) =
            ∫⁻ a : EuclideanSpace ℝ (Fin 3),
              (volume B)⁻¹ *
                B.indicator (fun x ↦ volume (B ∩ Metric.closedBall x r)) a := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_apply, smul_eq_mul,
              Measure.restrict_apply' hB_meas]
            have hset : Prod.mk x ⁻¹'
                {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
                  Dist.dist p.1 p.2 ≤ r} ∩ B = B ∩ Metric.closedBall x r := by
              ext y
              simp [Set.mem_inter_iff, Metric.mem_closedBall, dist_comm, and_comm]
            rw [hset]
          · simp [Set.indicator_of_notMem hx]
        change (volume B)⁻¹ * (∫⁻ a : EuclideanSpace ℝ (Fin 3),
          B.indicator (fun a ↦ ((volume B)⁻¹ • volume.restrict B)
            (Prod.mk a ⁻¹' {p | Dist.dist p.1 p.2 ≤ r})) a) = _
        rw [hcongr, lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr volume_closedBall_fin_three_unit_pos.ne'),
          ← mul_assoc, lintegral_indicator hB_meas]
      let φ : EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun x ↦ if ‖x‖ ≤ 1 then ballInterVolumeFormula r ‖x‖ else 0
      have hφ_meas : Measurable φ :=
        Measurable.ite (measurableSet_le measurable_norm measurable_const)
          ((measurable_ballInterVolumeFormula r).comp measurable_norm) measurable_const
      have hφ_nonneg : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ φ x := by
        intro x
        dsimp only [φ]
        split_ifs with hx
        · by_cases hx0 : x = 0
          · subst hx0
            dsimp only [ballInterVolumeFormula]
            simp only [norm_zero, zero_add]
            split_ifs with hr1 h0le
            · positivity
            · positivity
            · exfalso
              have : 1 < r := not_le.mp hr1
              linarith
          · exact ballInterVolumeFormula_nonneg hr0_pos (norm_pos_iff.mpr hx0) hx
        · exact le_rfl
      have hφ_bound : ∀ x : EuclideanSpace ℝ (Fin 3), φ x ≤ Real.pi * 4 / 3 := by
        intro x
        dsimp only [φ]
        split_ifs with hx
        · by_cases hx0 : x = 0
          · subst hx0
            dsimp only [ballInterVolumeFormula]
            simp only [norm_zero, zero_add]
            split_ifs with hr1 h0le
            · have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0_pos.le hr1
              nlinarith [Real.pi_pos]
            · exact le_rfl
            · exfalso
              have : 1 < r := not_le.mp hr1
              linarith
          · exact ballInterVolumeFormula_le hr0_pos (norm_pos_iff.mpr hx0) hx
        · positivity
      have hφ_int : Integrable φ volume := by
        refine Integrable.mono'
          ((integrableOn_const (C := Real.pi * 4 / 3)
            volume_closedBall_fin_three_unit_ne_top).integrable_indicator hB_meas) ?_ ?_
        · exact hφ_meas.aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_of_nonneg (hφ_nonneg x)]
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem (show x ∈ Metric.closedBall 0 1 from hx)]
            exact hφ_bound x
          · have hx1 : ¬ (‖x‖ ≤ 1) := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
            rw [Set.indicator_of_notMem (show x ∉ Metric.closedBall 0 1 from hx)]
            simp [φ, hx1]
      have hlint_eq :
          (∫⁻ x in B, volume (B ∩ Metric.closedBall x r)) = ENNReal.ofReal (∫ x, φ x) := by
        have hae_x0 : ∀ᵐ x ∂volume, x ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
          rw [ae_iff]
          simp [measure_singleton]
        have hlint_full :
            (∫⁻ x in B, volume (B ∩ Metric.closedBall x r)) =
              ∫⁻ x, ENNReal.ofReal (φ x) := by
          rw [← lintegral_indicator hB_meas]
          refine lintegral_congr_ae ?_
          filter_upwards [hae_x0] with x hx0
          by_cases hx : x ∈ B
          · have hx1 : ‖x‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
            have hvol_real :
                volume.real (B ∩ Metric.closedBall x r) = ballInterVolumeFormula r ‖x‖ := by
              rw [measureReal_def, volume_closedBall_inter_closedBall_eq_norm_smul,
                ← measureReal_def]
              exact volume_real_closedBall_inter_smul_eq r ‖x‖ hr0_pos
                (norm_pos_iff.mpr hx0) hx1
            have hfin : volume (B ∩ Metric.closedBall x r) ≠ ∞ :=
              ne_top_of_le_ne_top volume_closedBall_fin_three_unit_ne_top
                (measure_mono Set.inter_subset_left)
            rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_toReal hfin, ← measureReal_def, hvol_real]
            simp [φ, hx1]
          · have hx1 : ¬ (‖x‖ ≤ 1) := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
            simp [Set.indicator_of_notMem hx, φ, hx1]
        rw [hlint_full, ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nonneg)]
      have hhaar :
          (∫ x, φ x) = (Real.pi * 4 / 3) ^ 2 * (r ^ 3 - 9 / 16 * r ^ 4 + 1 / 32 * r ^ 6) := by
        let h_rad : ℝ → ℝ := fun s ↦ if s ≤ 1 then ballInterVolumeFormula r s else 0
        have hφ_eq : φ = fun x ↦ h_rad ‖x‖ := rfl
        rw [hφ_eq, MeasureTheory.integral_fun_norm_addHaar volume h_rad]
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
        have hvol_ball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
            Real.pi * 4 / 3 := by
          rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
            ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
        have hIoi :
            (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
              h_rad y) =
            ∫ s in (0 : ℝ)..1, s ^ 2 * ballInterVolumeFormula r s := by
          rw [hdim]
          simp only [Nat.reduceSub, smul_eq_mul]
          have hIoc : (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * h_rad y) =
              ∫ y in Set.Ioc (0 : ℝ) 1, y ^ 2 * h_rad y := by
            rw [← integral_indicator measurableSet_Ioi,
              ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            by_cases hy0 : 0 < y
            · by_cases hy1 : y ≤ 1
              · simp [Set.mem_Ioi, Set.mem_Ioc, hy0, hy1]
              · simp [Set.mem_Ioi, Set.mem_Ioc, hy0, hy1, h_rad]
            · simp [Set.mem_Ioi, Set.mem_Ioc, hy0]
          rw [hIoc, ← intervalIntegral.integral_of_le zero_le_one]
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
          rw [Set.uIoc_of_le zero_le_one] at hs
          simp [h_rad, hs.2]
        rw [hIoi, hdim, hvol_ball, nsmul_eq_mul, smul_eq_mul,
          radial_integral_ballInterVolumeFormula r hr0_pos hr2_lt]
        ring
      have hr3_nonneg : 0 ≤ r ^ 3 - 9 / 16 * r ^ 4 + 1 / 32 * r ^ 6 := by
        have hint : 0 ≤ ∫ t in (0 : ℝ)..r, unitBall3DPairDistDensity t :=
          intervalIntegral.integral_nonneg hr0_pos.le fun t ht ↦
            unitBall3DPairDistDensity_nonneg ht.1 (ht.2.trans hr2_lt.le)
        have heq_int : ∫ t in (0 : ℝ)..r, unitBall3DPairDistDensity t =
            r ^ 3 - 9 / 16 * r ^ 4 + 1 / 32 * r ^ 6 := by
          have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
              HasDerivAt (fun t : ℝ ↦ t ^ 3 - 9 / 16 * t ^ 4 + 1 / 32 * t ^ 6)
                (unitBall3DPairDistDensity x) x := by
            intro x _
            have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
              simpa using hasDerivAt_pow 3 x
            have h4 : HasDerivAt (fun t : ℝ ↦ 9 / 16 * t ^ 4) (9 / 16 * (4 * x ^ 3)) x := by
              simpa using (hasDerivAt_pow 4 x).const_mul (9 / 16 : ℝ)
            have h6 : HasDerivAt (fun t : ℝ ↦ 1 / 32 * t ^ 6) (1 / 32 * (6 * x ^ 5)) x := by
              simpa using (hasDerivAt_pow 6 x).const_mul (1 / 32 : ℝ)
            convert (h3.sub h4).add h6 using 1
            rw [unitBall3DPairDistDensity_def]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_dens.intervalIntegrable 0 r)]
          ring
        linarith
      rw [hlhs_prod, hlint_eq, hhaar, volume_closedBall_fin_three_unit, hrhs_val]
      have hpi_pos : 0 < Real.pi * 4 / 3 := by positivity
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hpi_pos.le, sq,
        ← mul_assoc, ← mul_assoc,
        mul_assoc (ENNReal.ofReal (Real.pi * 4 / 3))⁻¹ (ENNReal.ofReal (Real.pi * 4 / 3))⁻¹ _,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi_pos).ne' ENNReal.ofReal_ne_top,
        mul_one,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi_pos).ne' ENNReal.ofReal_ne_top,
        one_mul]

/-- **3D unit-ball pair-distance density law (`manu.tex:344-347`, Section 5.1, Eq. (28))**:
the pushforward of `unitBall3DMeasure.prod unitBall3DMeasure` under the Euclidean pairwise
distance `(x, y) ↦ dist x y` has Lebesgue density `unitBall3DPairDistDensity` supported on
`[0, 2]`. -/
theorem map_dist_unitBall3DMeasure :
    (unitBall3DMeasure.prod unitBall3DMeasure).map
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ Dist.dist p.1 p.2) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity r)) := by
  refine Measure.ext_of_Iic _ _ fun r ↦ ?_
  rw [Measure.map_apply measurable_dist measurableSet_Iic]
  exact measure_unitBall3DMeasure_prod_dist_Iic r

end Papers.arxiv_2502_13225
