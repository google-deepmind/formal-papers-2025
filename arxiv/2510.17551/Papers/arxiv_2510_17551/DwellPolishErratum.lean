module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.DwellSchedules
public import Papers.arxiv_2510_17551.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_17551.DwellClarke

/-!
# Directional Differentiability and `prop:polish` Counterexample

Repaired one-sided directional differentiability and erratum counterexample for `prop:polish` in
Section 4.5 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

* `HasRightDirDerivAt`, `hasRightDirDerivAt_zero`, `hasRightDirDerivAt_surfaceTailPsi`,
  `tendsto_right_dwellRisk_of_psi_dirDeriv`, `nonneg_rightDirDeriv_dwellScalarCost_of_isLocalMinOn`:
  repaired directional differentiability and one-sided stationarity (`prop:polish`).
* `polishOsc`, `polishPsiScalar`, `polishCounterModel`, `polishCounterSeq`,
  `isStrictGlobalMin_polishCounterModel`, `not_exists_rightDirDeriv_polishCounterModel`,
  `not_exists_rightDirDeriv_dwellScalarCost_polishCounterModel`:
  compiling counterexample showing `prop:polish` fails without directional differentiability of `ψ`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2510_17551

section ModelEq
variable {G : Type*} (m : DecompressionModel G)
private lemma ambientPressure_eq (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inertFrac_eq (g : G) : m.inertFrac g = m.fN2 g + m.fHe g := rfl
private lemma inspiredInert_eq (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma ppO2_eq (g : G) (z : ℝ) : m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma narFrac_eq (g : G) : m.narFrac g = m.fN2 g + m.eta * m.fO2 g := rfl
private lemma endDepth_eq (g : G) (z : ℝ) : m.endDepth g z =
    (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma rateConst_eq (i : Fin m.n) : m.rateConst i = Real.log 2 / m.tau i := rfl
private lemma ceiling_eq (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma normOversat_eq (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma runningPenalty_eq (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
private lemma tissueCoord_eq (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl
end ModelEq

section RightDirDeriv
variable {G : Type*} {m : DecompressionModel G} {kStops : ℕ}

/-- Right directional differentiability of `f : E → ℝ` at `x` in direction `v` with value `L`. -/
@[expose] def HasRightDirDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (L : ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ => (f (x + h • v) - f x) / h) (𝓝[>] 0) (𝓝 L)

/-- Equivalence unfolding `HasRightDirDerivAt`. -/
theorem hasRightDirDerivAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (L : ℝ) :
    HasRightDirDerivAt f x v L ↔
      Filter.Tendsto (fun h : ℝ => (f (x + h • v) - f x) / h) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

/-- The identically zero terminal functional is right directionally differentiable everywhere. -/
theorem hasRightDirDerivAt_zero (P v : EuclideanSpace ℝ (Fin m.n)) :
    HasRightDirDerivAt (fun _ : EuclideanSpace ℝ (Fin m.n) => (0 : ℝ)) P v 0 := by
  simp [HasRightDirDerivAt]
private lemma hasRightDirDerivAt_convex_univ_scalar {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (p₀ v : ℝ) :
    ∃ L : ℝ, Filter.Tendsto (fun h : ℝ => (g (p₀ + h * v) - g p₀) / h) (𝓝[>] 0) (𝓝 L) := by
  have hc : Continuous (fun h : ℝ => p₀ + h * v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have htend : Filter.Tendsto (fun h : ℝ => p₀ + h * v) (𝓝[>] 0) (𝓝 p₀) := by
    simpa only [zero_mul, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hbranch (s : Set ℝ) (hd : HasDerivWithinAt g (derivWithin g s p₀) s p₀)
      (hs : ∀ h > 0, p₀ + h * v ∈ s \ {p₀}) (hv0 : v ≠ 0) :
      Filter.Tendsto (fun h : ℝ => (g (p₀ + h * v) - g p₀) / h) (𝓝[>] 0)
        (𝓝 (derivWithin g s p₀ * v)) := by
    have hmap : Filter.Tendsto (fun h : ℝ => p₀ + h * v) (𝓝[>] 0) (𝓝[s \ {p₀}] p₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.mono self_mem_nhdsWithin fun h hh => hs h hh⟩
    refine (((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hmap).mul_const v).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [Function.comp_def, slope_def_field, add_sub_cancel_left]; field_simp [hh.ne', hv0]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · exact ⟨_, hbranch (Set.Iio p₀) (hg.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp))
      (fun h hh => ⟨(by nlinarith : p₀ + h * v < p₀), (by nlinarith : p₀ + h * v < p₀).ne⟩) hv.ne⟩
  · exact ⟨0, by simp⟩
  · exact ⟨_, hbranch (Set.Ioi p₀) (hg.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
      (fun h hh => ⟨(by nlinarith : p₀ < p₀ + h * v), (by nlinarith : p₀ < p₀ + h * v).ne'⟩) hv.ne'⟩
private lemma convexOn_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (P v : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ => f (P + t • v)) :=
  ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab => by
    have haff : P + (a * t₁ + b * t₂) • v = a • (P + t₁ • v) + b • (P + t₂ • v) := by
      conv_lhs => rw [← show (a + b) • P = P by rw [hab, one_smul]]
      rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
    simpa only [smul_eq_mul, haff] using hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩

/-- The fixed-horizon post-surface observation tail `surfaceTailPsi` (`prop:surface-tail`) is
right directionally differentiable everywhere in every direction. -/
theorem hasRightDirDerivAt_surfaceTailPsi (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf)
    (P v : EuclideanSpace ℝ (Fin m.n)) :
    ∃ L : ℝ, HasRightDirDerivAt (m.surfaceTailPsi gSurf hSurf) P v L := by
  obtain ⟨L, hL⟩ := hasRightDirDerivAt_convex_univ_scalar
    (convexOn_line (m.surfaceTailPsi_convexOn_univ gSurf hhSurf) P v) 0 1
  exact ⟨L, by simpa [HasRightDirDerivAt] using hL⟩
private lemma tendsto_slope_sub_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → E} {v : E} (hP : HasDerivAt P v 0) :
    Filter.Tendsto (fun h : ℝ => ‖h⁻¹ • (P h - P 0) - v‖) (𝓝[>] 0) (𝓝 0) := by
  have hs := hP.tendsto_slope_zero_right.sub (tendsto_const_nhds (x := v))
  rw [sub_self] at hs; simpa using hs.norm
private lemma tendsto_right_compose_hasDirDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : ℝ} {P : ℝ → E} {v : E}
    (hf_lip : LocallyLipschitz f) (hL : HasRightDirDerivAt f (P 0) v L) (hP : HasDerivAt P v 0) :
    Filter.Tendsto (fun h : ℝ => (f (P h) - f (P 0)) / h) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨K, U, hU, hKU⟩ := hf_lip (P 0)
  have hP_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h ∈ U :=
    (hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hU
  have ht : Filter.Tendsto (fun h : ℝ => P 0 + h • v) (𝓝[>] 0) (𝓝 (P 0)) := by
    have hc : Continuous (fun h : ℝ => P 0 + h • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hrem : Filter.Tendsto (fun h : ℝ => (f (P h) - f (P 0 + h • v)) / h) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun h => (K : ℝ) * ‖h⁻¹ • (P h - P 0) - v‖) ?_
      (by simpa using (tendsto_slope_sub_zero hP).const_mul (K : ℝ))
    filter_upwards [hP_ev, ht.eventually hU, self_mem_nhdsWithin] with h hp hl (hh : 0 < h)
    have hd := hKU.dist_le_mul _ hp _ hl; rw [Real.dist_eq, dist_eq_norm] at hd
    have hvec : ‖P h - (P 0 + h • v)‖ / h = ‖h⁻¹ • (P h - P 0) - v‖ := by
      rw [show h⁻¹ • (P h - P 0) - v = h⁻¹ • (P h - (P 0 + h • v)) by
        rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]; abel,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh, ← hvec]
    exact (div_le_div_of_nonneg_right hd hh.le).trans_eq (mul_div_assoc _ _ _)
  have hsum := hL.add hrem; rw [add_zero] at hsum
  exact hsum.congr' (Eventually.of_forall fun _ => by ring)
private lemma tendsto_right_compose_convex_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LocallyLipschitz f)
    {P : ℝ → E} {v : E} (hP : HasDerivAt P v 0) :
    ∃ L : ℝ, Filter.Tendsto (fun h : ℝ => (f (P h) - f (P 0)) / h) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨L, hL⟩ := hasRightDirDerivAt_convex_univ_scalar (convexOn_line hf_conv (P 0) v) 0 1
  exact ⟨L, tendsto_right_compose_hasDirDeriv hf_lip (by simpa [HasRightDirDerivAt] using hL) hP⟩
private lemma hasDerivAt_proj_apply {P : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {v : EuclideanSpace ℝ (Fin m.n)} (hP : HasDerivAt P v 0) (i : Fin m.n) :
    HasDerivAt (fun t => P t i) (v i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hP
private lemma hasDerivAt_transitFlow_pt [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (r : Fin (kStops + 1)) (s : ℝ) {P : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {v : EuclideanSpace ℝ (Fin m.n)} (hP : HasDerivAt P v 0) :
    HasDerivAt (fun t => seq.transitFlow r s (P t))
      (WithLp.toLp 2 fun i => Real.exp (-m.rateConst i * s) * v i) 0 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m.n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun i => by
      try simp_rw [FixedStopSequence.transitFlow_apply]
      simp_rw [tissueCoord_eq]
      exact ((hasDerivAt_proj_apply hP i).const_mul _).add_const _)
private lemma hasDerivAt_holdFlow_param [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (j : Fin kStops) {P : ℝ → EuclideanSpace ℝ (Fin m.n)} {t : ℝ → ℝ}
    {vP : EuclideanSpace ℝ (Fin m.n)} {vt : ℝ} (hP : HasDerivAt P vP 0) (ht : HasDerivAt t vt 0) :
    HasDerivAt (fun u => seq.holdFlow j (t u) (P u))
      (WithLp.toLp 2 fun i => Real.exp (-m.rateConst i * t 0) * vP i +
        vt * (m.rateConst i * (seq.holdInspired j - seq.holdFlow j (t 0) (P 0) i))) 0 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m.n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun i => by
      simp only [FixedStopSequence.holdFlow_apply]
      convert (((hasDerivAt_proj_apply hP i).sub_const _).mul
        ((ht.const_mul (-m.rateConst i)).exp)).const_add _ using 1; ring)
private lemma tendsto_right_integral_runningPenalty {T R_rad C : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R_rad)
    (_hC : 0 ≤ C) {z : ℝ → ℝ} (hz : ∀ s ∈ Set.Icc 0 T, z s ∈ Set.Icc 0 m.zMax)
    {Q : ℝ → ℝ → EuclideanSpace ℝ (Fin m.n)} {v : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hQ_int : ∀ h, IntervalIntegrable (fun s => m.runningPenalty (z s) (Q h s)) volume 0 T)
    (hQ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun h => Q h s) (v s) 0)
    (hQ_lip : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ Set.Icc 0 T, ‖Q h s - Q 0 s‖ ≤ C * h)
    (hQ_ball : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ Set.Icc 0 T, Q h s ∈ Metric.closedBall 0 R_rad)
    (hQ0_ball : ∀ s ∈ Set.Icc 0 T, Q 0 s ∈ Metric.closedBall 0 R_rad) :
    ∃ L : ℝ, Filter.Tendsto (fun h : ℝ => ((∫ s in (0 : ℝ)..T, m.runningPenalty (z s) (Q h s)) -
      (∫ s in (0 : ℝ)..T, m.runningPenalty (z s) (Q 0 s))) / h) (𝓝[>] 0) (𝓝 L) := by
  classical
  let F : ℝ → ℝ → ℝ := fun h s =>
    (m.runningPenalty (z s) (Q h s) - m.runningPenalty (z s) (Q 0 s)) / h
  have hpt : ∀ s ∈ Set.Icc 0 T, ∃ L : ℝ, Filter.Tendsto (fun h => F h s) (𝓝[>] 0) (𝓝 L) :=
    fun s hs => tendsto_right_compose_convex_hasDerivAt (convexOn_runningPenalty m (hz s hs).1)
      (convexOn_runningPenalty m (hz s hs).1).locallyLipschitz (hQ_deriv s hs)
  let f : ℝ → ℝ := fun s => if hs : s ∈ Set.Icc 0 T then (hpt s hs).choose else 0
  obtain ⟨K_pen, hK_pen⟩ := lipschitzOnWith_runningPenalty_ball (m := m) 0 hR
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T →
      ‖F h s‖ ≤ (K_pen : ℝ) * C := by
    filter_upwards [hQ_lip, hQ_ball, self_mem_nhdsWithin] with h hlip hball (hh : 0 < h)
    refine Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hT] at hs
    have hpen := (hK_pen _ (hz s ⟨hs.1.le, hs.2⟩)).dist_le_mul _ (hball s ⟨hs.1.le, hs.2⟩) _
      (hQ0_ball s ⟨hs.1.le, hs.2⟩)
    rw [Real.dist_eq, dist_eq_norm] at hpen; rw [Real.norm_eq_abs, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr (hpen.trans ((mul_le_mul_of_nonneg_left (hlip s ⟨hs.1.le, hs.2⟩)
      K_pen.2).trans_eq (mul_assoc _ _ _).symm))
  have hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F h) (volume.restrict (Set.uIoc 0 T)) := Eventually.of_forall fun h =>
    ((intervalIntegrable_iff.mp ((hQ_int h).sub (hQ_int 0))).aestronglyMeasurable.mul_const h⁻¹)
      |>.congr (Eventually.of_forall fun _ => (div_eq_mul_inv _ h).symm)
  have hlim : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T →
      Filter.Tendsto (fun h => F h s) (𝓝[>] 0) (𝓝 (f s)) := Eventually.of_forall fun s hs => by
    rw [Set.uIoc_of_le hT] at hs
    simpa only [f, show s ∈ Set.Icc 0 T from ⟨hs.1.le, hs.2⟩, dite_true] using
      (hpt s ⟨hs.1.le, hs.2⟩).choose_spec
  refine ⟨∫ s in (0 : ℝ)..T, f s, (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (K_pen : ℝ) * C) hmeas hbound intervalIntegrable_const hlim).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h _; simp only [F]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hQ_int h) (hQ_int 0)]
private lemma eventually_lip_and_ball_of_hasDerivAt {P : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {v : EuclideanSpace ℝ (Fin m.n)} (hP : HasDerivAt P v 0) :
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ‖P h - P 0‖ ≤ (‖v‖ + 1) * h) ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), ‖P h - P 0‖ ≤ 1) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [(tendsto_slope_sub_zero hP).eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      self_mem_nhdsWithin] with h hh1 (hh : 0 < h)
    rw [dist_zero_right, norm_norm] at hh1
    have h2 : ‖h⁻¹ • (P h - P 0)‖ ≤ ‖v‖ + 1 := by
      linarith [sub_add_cancel (h⁻¹ • (P h - P 0)) v ▸ norm_add_le (h⁻¹ • (P h - P 0) - v) v]
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
      inv_mul_eq_div, div_le_iff₀ hh] at h2
  · have hc : Filter.Tendsto (fun h => ‖P h - P 0‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.sub_apply, sub_self, norm_zero] using (hP.continuousAt.sub
        (continuousAt_const (y := P 0))).norm.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (hc.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
private lemma mem_closedBall_of_lip {a b : EuclideanSpace ℝ (Fin m.n)} {M : ℝ}
    (h1 : ‖a - b‖ ≤ 1) (h2 : ‖b‖ ≤ M) :
    a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m.n)) (M + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [sub_add_cancel a b ▸ norm_add_le (a - b) b]
private lemma tendsto_right_transitRisk_hasDerivAt [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) (r : Fin (kStops + 1))
    {P : ℝ → EuclideanSpace ℝ (Fin m.n)} {v : EuclideanSpace ℝ (Fin m.n)}
    (hP : HasDerivAt P v 0) :
    ∃ L : ℝ, Filter.Tendsto (fun h : ℝ =>
      (seq.transitRisk r (P h) - seq.transitRisk r (P 0)) / h) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, seq.transitDur_nonneg r⟩⟩
    (continuous_norm.comp_continuousOn (seq.continuousOn_transitFlow r (P 0)))
  obtain ⟨hlip, hball⟩ := eventually_lip_and_ball_of_hasDerivAt hP
  have hfl : ∀ {s}, 0 ≤ s → ∀ R Q, ‖seq.transitFlow r s R - seq.transitFlow r s Q‖ ≤ ‖R - Q‖ :=
    fun hs R Q => by
      simpa [dist_eq_norm] using (lipschitzWith_one_transitFlow seq r hs).dist_le_mul R Q
  exact tendsto_right_integral_runningPenalty (seq.transitDur_nonneg r)
    (by positivity : 0 ≤ ‖seq.transitFlow r s_max (P 0)‖ + 1) (by positivity : 0 ≤ ‖v‖ + 1)
    (fun _ hs => seq.transitDepth_mem_zMax hs)
    (fun h => seq.transitIntegrand_intervalIntegrable r (P h))
    (fun s _ => hasDerivAt_transitFlow_pt seq r s hP)
    (hlip.mono fun h hh s hs => (hfl hs.1 (P h) (P 0)).trans hh)
    (hball.mono fun h hh s hs => mem_closedBall_of_lip ((hfl hs.1 (P h) (P 0)).trans hh)
      (hs_max hs)) fun _ hs => mem_closedBall_of_lip (by simp) (hs_max hs)
private lemma tendsto_right_holdRisk_fixedDur_hasDerivAt [MeasurableSpace G]
    (seq : FixedStopSequence m kStops) (j : Fin kStops) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {P : ℝ → EuclideanSpace ℝ (Fin m.n)} {v : EuclideanSpace ℝ (Fin m.n)}
    (hP : HasDerivAt P v 0) :
    ∃ L : ℝ, Filter.Tendsto (fun h : ℝ =>
      (seq.holdRisk j t₀ (P h) - seq.holdRisk j t₀ (P 0)) / h) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht₀⟩⟩
    (continuous_norm.comp (seq.continuous_holdFlow j (P 0))).continuousOn
  obtain ⟨hlip, hball⟩ := eventually_lip_and_ball_of_hasDerivAt hP
  have hfl : ∀ {s : ℝ}, 0 ≤ s → ∀ R Q : EuclideanSpace ℝ (Fin m.n),
      ‖seq.holdFlow j s R - seq.holdFlow j s Q‖ ≤ ‖R - Q‖ := fun {s} hs R Q => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [PiLp.sub_apply, FixedStopSequence.holdFlow_apply, add_sub_add_left_eq_sub,
      sub_sub_sub_cancel_right, ← sub_mul, mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [sq_le_one_iff_abs_le_one, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [m.rateConst_pos i]
  exact tendsto_right_integral_runningPenalty ht₀
    (by positivity : 0 ≤ ‖seq.holdFlow j s_max (P 0)‖ + 1) (by positivity : 0 ≤ ‖v‖ + 1)
    (fun _ _ => ⟨seq.hzStop_nonneg j, (seq.hzStop_le_start j).trans m.hzStart.2⟩)
    (fun h => (seq.continuous_holdIntegrand j (P h)).intervalIntegrable 0 t₀)
    (fun s _ => hasDerivAt_holdFlow_param seq j hP (hasDerivAt_const 0 s))
    (hlip.mono fun h hh s hs => (hfl hs.1 (P h) (P 0)).trans hh)
    (hball.mono fun h hh s hs => mem_closedBall_of_lip ((hfl hs.1 (P h) (P 0)).trans hh)
      (hs_max hs)) fun _ hs => mem_closedBall_of_lip (by simp) (hs_max hs)
private lemma tendsto_right_transitSuffixRisk [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops)
    (hpsi : ∀ P ∈ ODE.nonnegOrthant (Fin m.n), ∀ v : EuclideanSpace ℝ (Fin m.n),
      (∀ i, P i = 0 → 0 ≤ v i) → ∃ L, HasRightDirDerivAt m.psi P v L)
    (τ : EuclideanSpace ℝ (Fin kStops)) (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) :
    ∀ d r (P : ℝ → EuclideanSpace ℝ (Fin m.n)) (_v : EuclideanSpace ℝ (Fin m.n)),
      r + d = kStops + 1 → HasDerivAt P _v 0 →
      (∀ h, 0 ≤ h → P h ∈ ODE.nonnegOrthant (Fin m.n)) →
      ∃ L : ℝ, Filter.Tendsto (fun h : ℝ =>
        (transitSuffixRisk seq τ r (P h) - transitSuffixRisk seq τ r (P 0)) / h)
        (𝓝[>] 0) (𝓝 L) := by
  intro d; induction d with
  | zero =>
    intro r P v hdr _ _; have hrk : kStops < r := by omega
    exact ⟨0, by simp [transitSuffixRisk_gt seq τ hrk]⟩
  | succ d ih =>
    intro r P v hdr hP hP_nn; rcases lt_trichotomy r kStops with hrk | hr_eq | hrk
    · let j : Fin kStops := ⟨r, hrk⟩
      obtain ⟨L1, hL1⟩ := tendsto_right_transitRisk_hasDerivAt seq j.castSucc hP
      have hx_deriv := hasDerivAt_transitFlow_pt seq j.castSucc (seq.transitDur j.castSucc) hP
      obtain ⟨L2, hL2⟩ := tendsto_right_holdRisk_fixedDur_hasDerivAt seq j (hτ j) hx_deriv
      obtain ⟨L3, hL3⟩ := ih (r + 1) _ _ (by omega)
        (hasDerivAt_holdFlow_param seq j hx_deriv (hasDerivAt_const 0 (τ j))) fun h hh =>
        seq.holdFlow_mem_nonnegOrthant j (hτ j)
          (seq.transitFlow_mem_nonnegOrthant ⟨seq.transitDur_nonneg _, le_rfl⟩ (hP_nn h hh))
      refine ⟨L1 + L2 + L3, ((hL1.add hL2).add hL3).congr' (Eventually.of_forall fun h => ?_)⟩
      dsimp only; rw [transitSuffixRisk_lt seq τ hrk (P h), transitSuffixRisk_lt seq τ hrk (P 0)]
      dsimp only; simp only [FixedStopSequence.transitExit_def]; ring
    · rw [hr_eq]
      let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
      obtain ⟨L1, hL1⟩ := tendsto_right_transitRisk_hasDerivAt seq rFin hP
      let Q : ℝ → EuclideanSpace ℝ (Fin m.n) := fun h => seq.transitExit rFin (P h)
      have hQ : HasDerivAt Q (WithLp.toLp 2 fun i =>
          Real.exp (-m.rateConst i * seq.transitDur rFin) * v i) 0 := by
        simpa only [Q, FixedStopSequence.transitExit_def] using
          hasDerivAt_transitFlow_pt seq rFin (seq.transitDur rFin) hP
      have hQ_nn : ∀ h, 0 ≤ h → Q h ∈ ODE.nonnegOrthant (Fin m.n) := fun h hh =>
        seq.transitFlow_mem_nonnegOrthant ⟨seq.transitDur_nonneg _, le_rfl⟩ (hP_nn h hh)
      set vQ := WithLp.toLp 2 fun i => Real.exp (-m.rateConst i * seq.transitDur rFin) * v i
      have hvQ_inward : ∀ i, Q 0 i = 0 → 0 ≤ vQ i := fun i hi => by
        refine ge_of_tendsto (by simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using
          (hasDerivAt_proj_apply hQ i).tendsto_slope_zero_right) ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact div_nonneg (by rw [hi, sub_zero]; exact hQ_nn h hh.le i) hh.le
      obtain ⟨Lpsi, hLpsi⟩ := hpsi (Q 0) (hQ_nn 0 le_rfl) vQ hvQ_inward
      have hmem_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, Q 0 + h • vQ ∈ ODE.nonnegOrthant (Fin m.n) :=
        (Filter.eventually_all.mpr fun i => by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases eq_or_lt_of_le (hQ_nn 0 le_rfl i) with hi | hi
          · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
            rw [← hi, zero_add]; exact mul_nonneg hh.le (hvQ_inward i hi.symm)
          · exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const) :
              ContinuousAt (fun h : ℝ => Q 0 i + h * vQ i) 0).tendsto.mono_left
              nhdsWithin_le_nhds).eventually (by simpa using le_mem_nhds hi)).mono
          fun h hh i => hh i
      refine ⟨L1 + Lpsi, (hL1.add (tendsto_right_compose_hasDirDeriv
        (locallyLipschitz_psi_clampNonneg m) (hLpsi.congr' (hmem_ev.mono fun _ hh => by
          simp only [clampNonneg_eq_self hh, clampNonneg_eq_self (hQ_nn 0 le_rfl)])) hQ)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hc1 := clampNonneg_eq_self (hQ_nn h hh.le)
      have hc0 := clampNonneg_eq_self (hQ_nn 0 le_rfl)
      dsimp only [Q, rFin] at hc1 hc0
      rw [transitSuffixRisk_eq, transitSuffixRisk_eq]; dsimp only; rw [hc1, hc0]; ring
    · exact ⟨0, by simp [transitSuffixRisk_gt seq τ hrk]⟩

/-- Repaired directional differentiability of `dwellRisk seq` (`prop:polish`): whenever `m.psi` is
right directionally differentiable along inward terminal-state variations (including `ψ = 0` and
`surfaceTailPsi`), `dwellRisk` has a right directional derivative along every stop coordinate at
any `τ ∈ ODE.nonnegOrthant (Fin kStops)`. -/
theorem tendsto_right_dwellRisk_of_psi_dirDeriv [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops)
    (hpsi : ∀ P ∈ ODE.nonnegOrthant (Fin m.n), ∀ v : EuclideanSpace ℝ (Fin m.n),
      (∀ i, P i = 0 → 0 ≤ v i) → ∃ L, HasRightDirDerivAt m.psi P v L)
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (j : Fin kStops) :
    ∃ L : ℝ, HasRightDirDerivAt (dwellRisk seq) τ (EuclideanSpace.single j (1 : ℝ)) L := by
  let P : ℝ → EuclideanSpace ℝ (Fin m.n) := fun h => seq.holdFlow j (τ j + h) (holdEntry seq τ j)
  have ht : HasDerivAt (fun h : ℝ => τ j + h) 1 0 := by
    simpa using (hasDerivAt_id' 0).const_add (τ j)
  obtain ⟨L_suf, hL_suf⟩ := tendsto_right_transitSuffixRisk seq hpsi τ hτ (kStops - j.val)
    (j.val + 1) P _ (by omega) (hasDerivAt_holdFlow_param seq j
      (hasDerivAt_const 0 (holdEntry seq τ j)) ht) fun h hh => seq.holdFlow_mem_nonnegOrthant j
      (add_nonneg (hτ j) hh) (holdEntry_mem_nonnegOrthant seq hτ j)
  have hftc0 : HasDerivAt (fun t => seq.holdRisk j t (holdEntry seq τ j))
      (m.runningPenalty (seq.zStop j) (P 0)) (τ j + 0) := by
    simpa only [← FixedStopSequence.holdRisk_def, add_zero, P] using
      intervalIntegral.integral_hasDerivAt_right
        ((seq.continuous_holdIntegrand j (holdEntry seq τ j)).intervalIntegrable 0 (τ j))
        ((seq.continuous_holdIntegrand j (holdEntry seq τ j)).stronglyMeasurableAtFilter
          volume (𝓝 (τ j))) (seq.continuous_holdIntegrand j (holdEntry seq τ j)).continuousAt
  have hhold_right : Filter.Tendsto (fun h : ℝ => (seq.holdRisk j (τ j + h) (holdEntry seq τ j) -
      seq.holdRisk j (τ j) (holdEntry seq τ j)) / h)
      (𝓝[>] 0) (𝓝 (m.runningPenalty (seq.zStop j) (P 0))) := by
    simpa only [Function.comp_apply, sub_zero, zero_add, add_zero, smul_eq_mul, inv_mul_eq_div]
      using ((hftc0.comp 0 ht).congr_deriv (mul_one _)).tendsto_slope_zero_right
  refine ⟨m.runningPenalty (seq.zStop j) (P 0) + L_suf, (hhold_right.add hL_suf).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [show τ + h • EuclideanSpace.single j (1 : ℝ) = updateDwell τ j (τ j + h) from by
      rw [updateDwell_eq_add]; simp,
    dwellRisk_eq_prefix_add_hold_add_postHold, ← updateDwell_self τ j,
    dwellRisk_eq_prefix_add_hold_add_postHold, updateDwell_self]
  simp only [postHoldSuffix_def]; dsimp only [P]; rw [add_zero]; ring

/-- Repaired inactive-stop right directional derivative optimality (`prop:polish`): under right
directional differentiability of `m.psi`, every local minimizer satisfies `0 ≤ D_j^+ J_λ(τ^*)`. -/
theorem nonneg_rightDirDeriv_dwellScalarCost_of_isLocalMinOn [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) (lam : ℝ)
    (hpsi : ∀ P ∈ ODE.nonnegOrthant (Fin m.n), ∀ v : EuclideanSpace ℝ (Fin m.n),
      (∀ i, P i = 0 → 0 ≤ v i) → ∃ L, HasRightDirDerivAt m.psi P v L)
    {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar)
    (j : Fin kStops) :
    ∃ L : ℝ, HasRightDirDerivAt (dwellScalarCost seq lam) τStar
      (EuclideanSpace.single j (1 : ℝ)) L ∧ 0 ≤ L := by
  classical
  obtain ⟨L_R, hL_R⟩ := tendsto_right_dwellRisk_of_psi_dirDeriv seq hpsi hτ j
  have hlin : Filter.Tendsto (fun h : ℝ => (((∑ i, (τStar + h • EuclideanSpace.single j (1 : ℝ)) i)
      + seq.fixedTransitTime) - ((∑ i, τStar i) + seq.fixedTransitTime)) / h) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) => ?_)
    have hsum : ∑ i : Fin kStops, (τStar + h • EuclideanSpace.single j (1 : ℝ)) i =
        (∑ i : Fin kStops, τStar i) + h := by simp [PiLp.add_apply, Finset.sum_add_distrib]
    dsimp only; rw [hsum, show (∑ i, τStar i) + h + seq.fixedTransitTime -
        ((∑ i, τStar i) + seq.fixedTransitTime) = h by ring, div_self hh.ne']
  have hcost : HasRightDirDerivAt (dwellScalarCost seq lam) τStar (EuclideanSpace.single j (1 : ℝ))
      (1 + lam * L_R) := (hlin.add (hL_R.const_mul lam)).congr' (Eventually.of_forall fun _ => by
    simp only [dwellScalarCost_def]; ring)
  refine ⟨1 + lam * L_R, hcost, ge_of_tendsto hcost ?_⟩
  filter_upwards [(tendsto_add_single_nhdsWithin τStar hτ j).eventually hmin,
    self_mem_nhdsWithin] with h hm (hh : 0 < h)
  exact div_nonneg (sub_nonneg.mpr hm) hh.le

end RightDirDeriv

/-! ### Compiling Erratum Counterexample for `prop:polish` -/

/-- Oscillatory scalar perturbation `u ↦ u sin(ln |u|)` (extended by `0` at `0`). -/
@[expose] noncomputable def polishOsc (u : ℝ) : ℝ :=
  if u = 0 then 0 else u * Real.sin (Real.log |u|)

/-- Definitional formula for `polishOsc`. -/
theorem polishOsc_def (u : ℝ) :
    polishOsc u = if u = 0 then 0 else u * Real.sin (Real.log |u|) := rfl

private lemma polishOsc_zero : polishOsc 0 = 0 := by simp [polishOsc]
/-- Pointwise linear bound `|polishOsc u| ≤ |u|`. -/
theorem abs_polishOsc_le (u : ℝ) : |polishOsc u| ≤ |u| := by
  by_cases hu : u = 0
  · simp [polishOsc, hu]
  · simp only [polishOsc, hu, ↓reduceIte, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_sin_le_one _)

/-- One-dimensional locally Lipschitz monotone terminal penalty `ψ(p)` lacking right
directional derivative at `p^*`. -/
@[expose] noncomputable def polishPsiScalar (pStar p : ℝ) : ℝ :=
  2 * p + pStar + (1 / 2) * polishOsc (p - pStar)

/-- Definitional formula for `polishPsiScalar`. -/
theorem polishPsiScalar_def (pStar p : ℝ) :
    polishPsiScalar pStar p = 2 * p + pStar + (1 / 2) * polishOsc (p - pStar) := rfl
private lemma polishPsiScalar_deriv_ne {pStar p : ℝ} (hp : p ≠ pStar) :
    HasDerivAt (polishPsiScalar pStar)
      (2 + (1 / 2) * (Real.sin (Real.log |p - pStar|) + Real.cos (Real.log |p - pStar|))) p := by
  have hne : p - pStar ≠ 0 := sub_ne_zero.mpr hp
  have habs : HasDerivAt (fun x => |x - pStar|) ((p - pStar) / |p - pStar|) p := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg hlt, div_neg, div_self hlt.ne]
      exact ((hasDerivAt_id' p).sub_const pStar).neg.congr_of_eventuallyEq
        ((gt_mem_nhds (sub_lt_zero.mp hlt)).mono fun _ hx => by
          dsimp only; rw [abs_of_neg (sub_lt_zero.mpr hx)]; rfl)
    · rw [abs_of_pos hgt, div_self hgt.ne']
      exact ((hasDerivAt_id' p).sub_const pStar).congr_of_eventuallyEq
        ((lt_mem_nhds (sub_pos.mp hgt)).mono fun _ hx => abs_of_pos (sub_pos.mpr hx))
  have hmul := ((hasDerivAt_id' p).sub_const pStar).mul (habs.log (abs_ne_zero.mpr hne)).sin
  have hprod : (p - pStar) * (((p - pStar) / |p - pStar|) / |p - pStar|) = 1 := by
    have ha : |p - pStar| ≠ 0 := abs_ne_zero.mpr hne; field_simp; rw [sq_abs]
  have hosc : HasDerivAt (fun x => polishOsc (x - pStar))
      (Real.sin (Real.log |p - pStar|) + Real.cos (Real.log |p - pStar|)) p :=
    (hmul.congr_of_eventuallyEq ((eventually_ne_nhds hp).mono fun _ hx => by
      simp [polishOsc, sub_ne_zero.mpr hx])).congr_deriv
      (by rw [one_mul, mul_left_comm (p - pStar), hprod, mul_one])
  exact ((by simpa using ((hasDerivAt_id' p).const_mul 2).add_const pStar :
    HasDerivAt (fun x => 2 * x + pStar) 2 p).fun_add (hosc.const_mul (1 / 2))).congr_deriv rfl

/-- Continuity of `polishPsiScalar pStar` everywhere on `ℝ`. -/
theorem polishPsiScalar_continuous (pStar : ℝ) : Continuous (polishPsiScalar pStar) := by
  rw [continuous_iff_continuousAt]; intro p; by_cases hp : p = pStar
  · subst hp; refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / 3, by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    dsimp only [polishPsiScalar]; rw [sub_self, polishOsc_zero, mul_zero, add_zero]
    have h2 : |2 * x + p + 1 / 2 * polishOsc (x - p) - (2 * p + p)| ≤
        2 * |x - p| + 1 / 2 * |polishOsc (x - p)| := by
      rw [show 2 * x + p + 1 / 2 * polishOsc (x - p) - (2 * p + p) =
          2 * (x - p) + 1 / 2 * polishOsc (x - p) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]; norm_num)
    linarith [abs_polishOsc_le (x - p)]
  · exact (polishPsiScalar_deriv_ne hp).continuousAt

/-- Slope bounds `1 ≤ Δψ / Δp ≤ 3` for `polishPsiScalar pStar` (`prop:polish` erratum). -/
theorem polishPsiScalar_bounds {pStar a b : ℝ} (hab : a ≤ b) :
    b - a ≤ polishPsiScalar pStar b - polishPsiScalar pStar a ∧
      polishPsiScalar pStar b - polishPsiScalar pStar a ≤ 3 * (b - a) := by
  have hseg (u v : ℝ) (huv : u < v) (hz : ∀ z ∈ Set.Ioo u v, z ≠ pStar) :
      v - u ≤ polishPsiScalar pStar v - polishPsiScalar pStar u ∧
        polishPsiScalar pStar v - polishPsiScalar pStar u ≤ 3 * (v - u) := by
    obtain ⟨c, _, hderiv⟩ := exists_hasDerivAt_eq_slope (polishPsiScalar pStar)
      (fun x => 2 + (1 / 2) * (Real.sin (Real.log |x - pStar|) + Real.cos (Real.log |x - pStar|)))
      huv (polishPsiScalar_continuous pStar).continuousOn
      fun x hx => polishPsiScalar_deriv_ne (hz x hx)
    have ⟨hs1, hs2⟩ := abs_le.mp (Real.abs_sin_le_one (Real.log |c - pStar|))
    have ⟨hc1, hc2⟩ := abs_le.mp (Real.abs_cos_le_one (Real.log |c - pStar|))
    have hpos := sub_pos.mpr huv
    exact ⟨by simpa only [one_mul] using
        (le_div_iff₀ hpos).mp (show 1 ≤ _ / _ by rw [← hderiv]; linarith),
      (div_le_iff₀ hpos).mp (show _ / _ ≤ 3 by rw [← hderiv]; linarith)⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · by_cases hp : pStar ∈ Set.Ioo a b
    · exact ⟨by linarith [(hseg a pStar hp.1 fun _ hz => hz.2.ne).1,
          (hseg pStar b hp.2 fun _ hz => hz.1.ne').1],
        by linarith [(hseg a pStar hp.1 fun _ hz => hz.2.ne).2,
          (hseg pStar b hp.2 fun _ hz => hz.1.ne').2]⟩
    · exact hseg a b hlt fun z hz => by rintro rfl; exact hp hz

/-- Counterexample `DecompressionModel Unit` (`prop:polish` erratum): `n = 1`, `φ(s) = s`
(piecewise linear convex), pure `O₂`, `zStart = 1`, `zExit = 1`, `M(z) = 4 + z`, `P^0 = e`, and
locally Lipschitz monotone `ψ(p) = 2 p + 1 + (1 / 2) (p - 1) sin(ln |p - 1|)` around `p^* = 1`. -/
@[expose] noncomputable def polishCounterModel : DecompressionModel Unit :=
  { pSurf := 1, hpSurf := zero_lt_one, gamma := 1, hgamma := zero_lt_one, w := 1 / 2,
    hw_pos := by norm_num, hw_lt := by norm_num, zMax := 2, hzMax := by norm_num,
    fO2 := fun _ => 1, fN2 := fun _ => 0, fHe := fun _ => 0, hfO2_nonneg := fun _ => zero_le_one,
    hfN2_nonneg := fun _ => le_rfl, hfHe_nonneg := fun _ => le_rfl,
    hfrac_sum := fun _ => by norm_num, pMin := 1 / 2, pMax := 3, hpMin := by norm_num,
    hpMin_le := by norm_num, eta := 0, heta := ⟨le_rfl, zero_le_one⟩, endMax := 2,
    hendMax := ⟨by norm_num, le_rfl⟩,
    hfeasible_nonempty := fun z hz => ⟨(), by linarith [hz.1], by linarith [hz.2], by norm_num⟩,
    n := 1, tau := fun _ => Real.log 2, htau_pos := fun _ => Real.log_pos one_lt_two,
    a := fun _ => 3, b := fun _ => 1, ha_pos := fun _ => by norm_num,
    hb_pos := fun _ => zero_lt_one, hb_le := fun _ => le_rfl,
    pInit := WithLp.toLp 2 fun _ => Real.exp 1,
    hpInit_nonneg := fun _ => (Real.exp_pos 1).le,
    zStart := 1, hzStart := ⟨zero_le_one, by norm_num⟩,
    zExit := 1, hzExit_pos := zero_lt_one, hzExit_le := by norm_num, zDotMax := 1,
    hzDotMax := zero_lt_one, phi := fun _ s => s, hphi_nonneg := fun _ _ hs => hs,
    hphi_convex := fun _ => convexOn_id (convex_Ici 0), hphi_mono := fun _ _ _ _ _ h => h,
    hphi_zero := fun _ => rfl,
    hphi_lip := fun _ => (LipschitzWith.id).locallyLipschitz.locallyLipschitzOn,
    psi := fun P => polishPsiScalar 1 (P 0),
    hpsi_nonneg := fun P hP => by
      have h0 := (polishPsiScalar_bounds (pStar := 1) (hP 0)).1
      have hosc : -1 ≤ polishOsc (-1) := by simpa using (abs_le.mp (abs_polishOsc_le (-1))).1
      have hpsi0 : 0 ≤ polishPsiScalar 1 0 := by dsimp [polishPsiScalar]; rw [zero_sub]; linarith
      linarith [hP 0],
    hpsi_cont := (polishPsiScalar_continuous 1).comp
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous |>.continuousOn,
    hpsi_lip := (LipschitzWith.of_dist_le_mul (K := 3) fun P Q => by
      rw [Real.dist_eq, dist_eq_norm, show ((3 : ℝ≥0) : ℝ) = 3 by norm_num]
      wlog h : P 0 ≤ Q 0 generalizing P Q
      · simpa only [abs_sub_comm, norm_sub_rev] using this Q P (not_le.mp h).le
      have hb := polishPsiScalar_bounds (pStar := 1) h
      have hPQ : Q 0 - P 0 ≤ ‖P - Q‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm (P 0),
          abs_of_nonneg (sub_nonneg.mpr h)] using PiLp.norm_apply_le (P - Q) 0
      rw [abs_sub_comm (polishPsiScalar 1 (P 0)), abs_of_nonneg (by linarith [hb.1])]
      linarith [hb.2, hPQ]).locallyLipschitz.locallyLipschitzOn,
    hpsi_mono := fun P Q _ hPQ => by
      linarith [(polishPsiScalar_bounds (pStar := 1) (hPQ 0)).1, hPQ 0] }

/-- Breathing pure oxygen is gas-feasible throughout `[0, Z_max]` for `polishCounterModel`. -/
theorem polishCounter_feas {z : ℝ} (hz : z ∈ Set.Icc 0 polishCounterModel.zMax) :
    polishCounterModel.IsFeasibleGas z () :=
  ⟨by rw [ppO2_eq, ambientPressure_eq]
      change (1 / 2 : ℝ) ≤ 1 * (1 + 1 * z - 1 / 2); linarith [hz.1],
   by rw [ppO2_eq, ambientPressure_eq]
      change (1 : ℝ) * (1 + 1 * z - 1 / 2) ≤ 3
      have hz2 : z ≤ 2 := hz.2; linarith,
   by rw [endDepth_eq, narFrac_eq, ambientPressure_eq]
      change ((0 + 0 * 1) / (79 / 100 : ℝ) * (1 + 1 * z - 1 / 2) + 1 / 2 - 1) / 1 ≤ 2
      norm_num⟩

/-- Breathing pure oxygen at the surface (`z = 0`) is gas-feasible for `polishCounterModel`. -/
theorem polishCounter_feas_zero : polishCounterModel.IsFeasibleGas 0 () :=
  polishCounter_feas ⟨le_rfl, polishCounterModel.hzMax⟩

/-- Single-stop fixed sequence at `z = z_exit = 1` for `polishCounterModel`. -/
@[expose] noncomputable def polishCounterSeq : FixedStopSequence polishCounterModel 1 where
  zStop _ := 1
  hzStop_ge_exit _ := le_rfl
  hzStop_le_start _ := le_rfl
  hzStop_anti _ _ _ := le_rfl
  gStop _ := ()
  hgStop_feas _ := polishCounter_feas ⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩
  gTrans _ _ := ()
  hgTrans_meas _ := measurable_const
  hgTrans_feas r z hz := by
    have hb : 0 ≤ stageBot (fun _ : Fin 1 => (1 : ℝ)) r := by
      rw [stageBot_def]; split_ifs <;> norm_num
    have ht : stageTop (1 : ℝ) (fun _ : Fin 1 => (1 : ℝ)) r ≤ polishCounterModel.zMax := by
      rw [stageTop_def]; change (if r.val = 0 then (1 : ℝ) else 1) ≤ 2; split_ifs <;> norm_num
    exact polishCounter_feas ⟨hb.trans hz.1, hz.2.trans ht⟩
private lemma polishCounterSeq_dwellRisk_eq {t : ℝ} (ht : 0 ≤ t) :
    dwellRisk polishCounterSeq (WithLp.toLp 2 fun _ : Fin 1 => t) =
      polishPsiScalar 1 (Real.exp (-t)) := by
  have hn : polishCounterModel.n = 1 := rfl
  let i₀ : Fin polishCounterModel.n := ⟨0, hn ▸ zero_lt_one⟩
  let τ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => t
  have hrk : polishCounterModel.rateConst i₀ = 1 := by
    rw [rateConst_eq]; exact div_self (Real.log_pos one_lt_two).ne'
  have htr_dur0 : polishCounterSeq.transitDur 0 = 0 := by
    rw [FixedStopSequence.transitDur_def, FixedStopSequence.arcBot_def,
      FixedStopSequence.arcTop_def, stageBot_def, stageTop_def]
    change ((if (0 : ℕ) = 0 then (1 : ℝ) else 1) - (if (0 : ℕ) < 1 then 1 else 0)) / 1 = 0
    norm_num
  have htr_dur1 : polishCounterSeq.transitDur 1 = 1 := by
    rw [FixedStopSequence.transitDur_def, FixedStopSequence.arcBot_def,
      FixedStopSequence.arcTop_def, stageBot_def, stageTop_def]
    change ((if (1 : ℕ) = 0 then (1 : ℝ) else 1) - (if (1 : ℕ) < 1 then 1 else 0)) / 1 = 1
    norm_num
  have htr_risk0 : ∀ P, polishCounterSeq.transitRisk 0 P = 0 := fun P => by
    rw [FixedStopSequence.transitRisk_def, htr_dur0, intervalIntegral.integral_same]
  have htr_exit0 : ∀ P, polishCounterSeq.transitExit 0 P = P := fun P => by
    ext i; rw [FixedStopSequence.transitExit_def, FixedStopSequence.transitFlow_apply, htr_dur0,
      tissueCoord_zero]
  have hhold_q : polishCounterSeq.holdInspired 0 = 0 := by
    rw [FixedStopSequence.holdInspired_def]; change polishCounterModel.inspiredInert () 1 = 0
    rw [inspiredInert_eq, inertFrac_eq]; change (0 + 0) * _ = 0; ring
  have hhold_val : ∀ s, polishCounterSeq.holdFlow 0 s (holdEntry polishCounterSeq τ 0) i₀ =
      Real.exp 1 * Real.exp (-s) := fun s => by
    rw [FixedStopSequence.holdFlow_apply, holdEntry_def, Fin.val_zero,
      segmentEntry_zero, Fin.castSucc_zero, htr_exit0, hhold_q, hrk]
    change 0 + (Real.exp 1 - 0) * Real.exp (-1 * s) = _; ring_nf
  have hi : ∀ i, i = i₀ := fun i => Fin.ext (by
    have hlt := lt_of_lt_of_eq i.isLt hn; change i.val = 0; omega)
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hhold_risk : polishCounterSeq.holdRisk 0 t (holdEntry polishCounterSeq τ 0) = 0 := by
    rw [FixedStopSequence.holdRisk_def]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ht] at hs
    have hle : polishCounterSeq.holdFlow 0 s (holdEntry polishCounterSeq τ 0) i₀ ≤
        polishCounterModel.ceiling i₀ (polishCounterSeq.zStop 0) := by
      rw [hhold_val s, ceiling_eq, ambientPressure_eq]
      change Real.exp 1 * Real.exp (-s) ≤ 3 + 1 * (1 + 1 * 1)
      have hes : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      nlinarith [Real.exp_pos 1, Real.exp_pos (-s)]
    rw [runningPenalty_eq, Finset.sum_eq_single i₀ (fun i _ hne => absurd (hi i) hne)
      (fun hm => absurd (Finset.mem_univ i₀) hm), normOversat_eq,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
        (polishCounterModel.ceiling_pos i₀ (polishCounterSeq.hzStop_nonneg 0)).le)]; rfl
  have htr_input1 : ∀ s, polishCounterSeq.transitInput 1 s = 0 := fun s => by
    rw [FixedStopSequence.transitInput_def]
    change polishCounterModel.inspiredInert () _ = 0
    rw [inspiredInert_eq, inertFrac_eq]; change (0 + 0) * _ = 0; ring
  have htr_flow1 : ∀ s, polishCounterSeq.transitFlow 1 s
      (polishCounterSeq.holdFlow 0 t (holdEntry polishCounterSeq τ 0)) i₀ =
      Real.exp (-s) * (Real.exp 1 * Real.exp (-t)) := fun s => by
    rw [FixedStopSequence.transitFlow_apply, tissueCoord_eq, hrk, hhold_val t]
    simp_rw [htr_input1]; simp [mul_comm]
  have htr_risk1 : polishCounterSeq.transitRisk 1
      (polishCounterSeq.holdFlow 0 t (holdEntry polishCounterSeq τ 0)) = 0 := by
    rw [FixedStopSequence.transitRisk_def, htr_dur1]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hdepth_nn : 0 ≤ polishCounterSeq.transitDepth 1 s := by
      rw [FixedStopSequence.transitDepth_def, FixedStopSequence.arcTop_def, stageTop_def]
      change 0 ≤ (if (1 : ℕ) = 0 then (1 : ℝ) else 1) - 1 * s
      split_ifs <;> linarith [hs.2]
    have hle : polishCounterSeq.transitFlow 1 s
        (polishCounterSeq.holdFlow 0 t (holdEntry polishCounterSeq τ 0)) i₀ ≤
        polishCounterModel.ceiling i₀ (polishCounterSeq.transitDepth 1 s) := by
      rw [htr_flow1 s, ceiling_eq, ambientPressure_eq]
      change Real.exp (-s) * (Real.exp 1 * Real.exp (-t)) ≤
        3 + 1 * (1 + 1 * polishCounterSeq.transitDepth 1 s)
      have hes : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      have het : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hm : Real.exp 1 * Real.exp (-t) ≤ 3 := by
        nlinarith [Real.exp_pos 1, Real.exp_pos (-t)]
      have hm_nn : 0 ≤ Real.exp 1 * Real.exp (-t) := by positivity
      have hprod : Real.exp (-s) * (Real.exp 1 * Real.exp (-t)) ≤ 1 * 3 :=
        mul_le_mul hes hm hm_nn zero_le_one
      linarith [hdepth_nn]
    rw [runningPenalty_eq, Finset.sum_eq_single i₀ (fun i _ hne => absurd (hi i) hne)
      (fun hm => absurd (Finset.mem_univ i₀) hm), normOversat_eq,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
        (polishCounterModel.ceiling_pos i₀ hdepth_nn).le)]; rfl
  have htr_exit1 : polishCounterSeq.transitExit 1
      (polishCounterSeq.holdFlow 0 t (holdEntry polishCounterSeq τ 0)) i₀ = Real.exp (-t) := by
    rw [FixedStopSequence.transitExit_def, htr_dur1, htr_flow1 1]
    rw [show Real.exp (-1) * (Real.exp 1 * Real.exp (-t)) =
        (Real.exp (-1) * Real.exp 1) * Real.exp (-t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hterm : polishCounterSeq.transitExit 1
      (polishCounterSeq.holdFlow 0 t (holdEntry polishCounterSeq τ 0)) ∈
      ODE.nonnegOrthant (Fin polishCounterModel.n) := fun i => by
    rw [hi i, htr_exit1]; exact (Real.exp_pos _).le
  rw [dwellRisk_def, transitSuffixRisk_lt polishCounterSeq τ (by norm_num : 0 < 1)]
  dsimp only; rw [transitSuffixRisk_eq]; dsimp only
  change polishCounterSeq.transitRisk 0 _ + polishCounterSeq.holdRisk 0 (τ 0) (holdEntry _ τ 0) +
      (polishCounterSeq.transitRisk 1 (polishCounterSeq.holdFlow 0 (τ 0) (holdEntry _ τ 0)) +
        polishCounterModel.psi (clampNonneg (polishCounterSeq.transitExit 1
          (polishCounterSeq.holdFlow 0 (τ 0) (holdEntry _ τ 0))))) = _
  rw [show τ 0 = t from rfl, htr_risk0, hhold_risk, htr_risk1, clampNonneg_eq_self hterm]
  change 0 + 0 + (0 + polishPsiScalar 1 (polishCounterSeq.transitExit 1 _ i₀)) = _
  rw [htr_exit1]; ring

/-- `τ^* = 0` is the unique global minimizer of `dwellScalarCost polishCounterSeq lam` for
`lam = 1 / 4` (`prop:polish` erratum counterexample). -/
theorem isStrictGlobalMin_polishCounterModel :
    ∀ τ ∈ ODE.nonnegOrthant (Fin 1), τ ≠ 0 →
      dwellScalarCost polishCounterSeq (1 / 4) 0 < dwellScalarCost polishCounterSeq (1 / 4) τ := by
  intro τ hτ hne
  have hpos : 0 < τ 0 := lt_of_le_of_ne (hτ 0) fun h0 =>
    hne (by ext i; rw [Subsingleton.elim i 0]; exact h0.symm)
  rw [show τ = WithLp.toLp 2 fun _ : Fin 1 => τ 0 from by ext i; rw [Subsingleton.elim i 0],
    dwellScalarCost_def, dwellScalarCost_def,
    show (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 fun _ : Fin 1 => (0 : ℝ) from rfl,
    polishCounterSeq_dwellRisk_eq le_rfl, polishCounterSeq_dwellRisk_eq hpos.le]
  simp only [Fin.sum_univ_one, neg_zero, Real.exp_zero]
  linarith [(polishPsiScalar_bounds (pStar := 1)
    (Real.exp_le_one_iff.mpr (by linarith : -τ 0 ≤ 0))).2, Real.add_one_le_exp (-τ 0)]

/-- Despite `φ(s) = s` being piecewise linear convex and `τ^* = 0` uniquely minimizing `J_λ`, the
right directional derivative of `dwellRisk polishCounterSeq` at `0` fails to exist
(`prop:polish` erratum counterexample). -/
theorem not_exists_rightDirDeriv_polishCounterModel :
    ¬ ∃ L : ℝ, HasRightDirDerivAt (dwellRisk polishCounterSeq)
      (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 (1 : ℝ)) L := by
  rintro ⟨L, hL⟩
  have heq : ∀ h > 0, (dwellRisk polishCounterSeq (0 + h • EuclideanSpace.single 0 (1 : ℝ)) -
      dwellRisk polishCounterSeq 0) / h =
      (polishPsiScalar 1 (Real.exp (-h)) - polishPsiScalar 1 1) / h := fun h hh => by
    rw [show (0 : EuclideanSpace ℝ (Fin 1)) + h • EuclideanSpace.single 0 (1 : ℝ) =
        WithLp.toLp 2 fun _ => h from by ext i; rw [Subsingleton.elim i 0]; simp,
      show (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 fun _ => (0 : ℝ) from rfl,
      polishCounterSeq_dwellRisk_eq hh.le, polishCounterSeq_dwellRisk_eq le_rfl]; simp
  have h_tend : Filter.Tendsto (fun h : ℝ => (Real.exp (-h) - 1) / h) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa only [zero_add, neg_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).neg).exp :
        HasDerivAt (fun h : ℝ => Real.exp (-h)) (-1) 0).tendsto_slope_zero_right
  have hseq (c : ℝ) (hc : c = Real.pi / 2 ∨ c = 3 * Real.pi / 2) :
      let θ : ℕ → ℝ := fun n => 2 * Real.pi * ((n + 1 : ℕ) : ℝ) + c
      let h : ℕ → ℝ := fun n => -Real.log (1 - Real.exp (-θ n))
      Filter.Tendsto h atTop (𝓝[>] 0) ∧ Filter.Tendsto (fun n =>
        (polishPsiScalar 1 (Real.exp (-h n)) - polishPsiScalar 1 1) / h n)
        atTop (𝓝 (-2 + (1 / 2) * Real.sin c)) := by
    intro θ h
    have hθ_ge : ∀ n : ℕ, 2 ≤ θ n := fun n => by
      have hmul := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Real.pi)
        (by norm_cast; omega : (1 : ℝ) ≤ (n + 1 : ℕ))
      dsimp only [θ]; rcases hc with rfl | rfl <;> linarith [Real.two_le_pi, Real.pi_pos]
    have hexp_lt : ∀ n : ℕ, Real.exp (-θ n) < 1 := fun n =>
      Real.exp_lt_one_iff.mpr (by linarith [hθ_ge n])
    have hh_pos : ∀ n : ℕ, 0 < h n := fun n => neg_pos.mpr
      (Real.log_neg (by linarith [hexp_lt n]) (by linarith [Real.exp_pos (-θ n)]))
    have hθ_top : Filter.Tendsto θ atTop atTop := tendsto_atTop_add_const_right _ _
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi)
        (by simpa only [Nat.cast_add_one] using
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hh_nhds : Filter.Tendsto h atTop (𝓝[>] 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hθ_top))
      rw [sub_zero] at hsub
      exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h, Function.comp_def, Real.log_one,
        neg_zero] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub).neg,
        Eventually.of_forall hh_pos⟩
    refine ⟨hh_nhds, ?_⟩
    have hquot : ∀ n : ℕ, (polishPsiScalar 1 (Real.exp (-h n)) - polishPsiScalar 1 1) / h n =
        ((Real.exp (-h n) - 1) / h n) * (2 + (1 / 2) * (-Real.sin c)) := fun n => by
      have hdiff : Real.exp (-h n) - 1 = -Real.exp (-θ n) := by
        dsimp only [h]; rw [neg_neg, Real.exp_log (by linarith [hexp_lt n])]; ring
      have hsin_val : Real.sin (Real.log |Real.exp (-h n) - 1|) = -Real.sin c := by
        rw [hdiff, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, Real.sin_neg]
        congr 1; rw [show θ n = c + ↑(n + 1) * (2 * Real.pi) by dsimp only [θ]; ring]
        exact Real.sin_periodic.nat_mul (n + 1) c
      dsimp only [polishPsiScalar]
      rw [sub_self, polishOsc_zero, show polishOsc (Real.exp (-h n) - 1) =
        (Real.exp (-h n) - 1) * Real.sin (Real.log |Real.exp (-h n) - 1|) by
        simp [polishOsc, hdiff ▸ neg_ne_zero.mpr (Real.exp_ne_zero _)], hsin_val]; ring
    simpa only [hquot, Function.comp_def,
      show (-1 : ℝ) * (2 + (1 / 2) * (-Real.sin c)) = -2 + (1 / 2) * Real.sin c by ring] using
      (h_tend.comp hh_nhds).mul_const (2 + (1 / 2) * (-Real.sin c))
  obtain ⟨h1_nhds, h1_lim⟩ := hseq (Real.pi / 2) (Or.inl rfl)
  obtain ⟨h2_nhds, h2_lim⟩ := hseq (3 * Real.pi / 2) (Or.inr rfl)
  have hL1 := tendsto_nhds_unique ((hL.comp h1_nhds).congr'
    ((tendsto_nhdsWithin_iff.mp h1_nhds).2.mono fun _ hn => heq _ hn)) h1_lim
  have hL2 := tendsto_nhds_unique ((hL.comp h2_nhds).congr'
    ((tendsto_nhdsWithin_iff.mp h2_nhds).2.mono fun _ hn => heq _ hn)) h2_lim
  rw [Real.sin_pi_div_two] at hL1
  rw [show Real.sin (3 * Real.pi / 2) = -1 by rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi
    by ring, Real.sin_add_pi, Real.sin_pi_div_two]] at hL2; linarith

/-- Consequently, the right directional derivative of the scalarized objective
`dwellScalarCost polishCounterSeq (1 / 4)` at its unique global minimizer `0` also fails to exist
(`prop:polish` erratum counterexample). -/
theorem not_exists_rightDirDeriv_dwellScalarCost_polishCounterModel :
    ¬ ∃ L : ℝ, HasRightDirDerivAt (dwellScalarCost polishCounterSeq (1 / 4))
      (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 (1 : ℝ)) L := by
  rintro ⟨L, hL⟩
  refine not_exists_rightDirDeriv_polishCounterModel ⟨4 * (L - 1), ?_⟩
  have heq : ∀ h > 0, (dwellRisk polishCounterSeq (0 + h • EuclideanSpace.single 0 (1 : ℝ)) -
      dwellRisk polishCounterSeq 0) / h =
      4 * ((dwellScalarCost polishCounterSeq (1 / 4) (0 + h • EuclideanSpace.single 0 (1 : ℝ)) -
        dwellScalarCost polishCounterSeq (1 / 4) 0) / h - 1) := fun h hh => by
    have hsum : ∑ i : Fin 1, ((0 : EuclideanSpace ℝ (Fin 1)) +
        h • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) i = h := by simp
    rw [dwellScalarCost_def, dwellScalarCost_def, hsum, Fin.sum_univ_one]
    simp only [PiLp.zero_apply, zero_add]
    field_simp [hh.ne']
    ring
  refine ((hL.sub_const (1 : ℝ)).const_mul 4).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (heq h hh).symm

end Papers.arxiv_2510_17551
