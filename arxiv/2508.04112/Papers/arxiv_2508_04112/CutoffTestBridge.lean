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

public import Papers.arxiv_2508_04112.PeriodicSpacetimeCutoff
public import Papers.arxiv_2508_04112.RelativeEnergyMaster

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Cutoff Approximation Bridges, Hybrid Relative Energy, and Scalar Flux Bounds

Bridges `PeriodicSpacetimeCutoff` with `RelativeEnergySmoothTest` and `RelativeEnergyMaster` for
Giesselmann and Ranocha (`arXiv:2508.04112v2`), providing `scalarEntropyFlux`, `burgersFlux`,
weak-derivative test-field bridges, componentwise-hybrid Dafermos relative-energy Grönwall bounds,
and time-cutoff periodic spatial integration by parts and scalar flux Taylor estimates.
Source: Section 2, Theorem 2.1, Remark 2.2,
Section 3, Theorem 3.3,
Theorem 3.7.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Scalar entropy flux, Burgers flux, and subquadratic flux integrability -/

/-- Canonical scalar entropy flux `ψ_f(a) = ∫_0^a s f'(s) ds` associated with `a^2 / 2`. -/
def scalarEntropyFlux (f : ℝ → ℝ) (a : ℝ) : ℝ := ∫ s in (0 : ℝ)..a, s * deriv f s
theorem scalarEntropyFlux_def (f : ℝ → ℝ) (a : ℝ) :
    scalarEntropyFlux f a = ∫ s in (0 : ℝ)..a, s * deriv f s := by rfl
@[simp] theorem scalarEntropyFlux_zero (f : ℝ → ℝ) : scalarEntropyFlux f 0 = 0 := by
  simp [scalarEntropyFlux]
theorem hasDerivAt_scalarEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    HasDerivAt (scalarEntropyFlux f) (a * deriv f a) a :=
  ((continuous_id.mul (hf.continuous_deriv le_rfl)).integral_hasStrictDerivAt 0 a).hasDerivAt
theorem deriv_scalarEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    deriv (scalarEntropyFlux f) a = a * deriv f a := (hasDerivAt_scalarEntropyFlux hf a).deriv
theorem contDiff_one_scalarEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (scalarEntropyFlux f) :=
  contDiff_one_iff_deriv.2 ⟨fun a ↦ (hasDerivAt_scalarEntropyFlux hf a).differentiableAt,
    (funext (deriv_scalarEntropyFlux hf)) ▸ (continuous_id.mul (hf.continuous_deriv le_rfl))⟩
/-- Canonical Burgers scalar flux `f(a) = a^2 / 2`. -/
def burgersFlux (a : ℝ) : ℝ := a ^ 2 / 2
theorem burgersFlux_def (a : ℝ) : burgersFlux a = a ^ 2 / 2 := by rfl
@[simp] theorem burgersFlux_apply (a : ℝ) : burgersFlux a = a ^ 2 / 2 := by rfl
theorem contDiff_burgersFlux {n : WithTop ℕ∞} : ContDiff ℝ n burgersFlux :=
  (contDiff_id.pow 2).div_const 2
theorem deriv_burgersFlux (a : ℝ) : deriv burgersFlux a = a :=
  ((((hasDerivAt_id a).pow 2).div_const 2).congr_deriv (by simp)).deriv
theorem memW2InftyLoc_burgersFlux : MemW2InftyLoc burgersFlux :=
  memW2InftyLoc_of_contDiff contDiff_burgersFlux
theorem hasBoundedSecondWeakDeriv_burgersFlux : HasBoundedSecondWeakDeriv burgersFlux := by
  refine hasBoundedSecondWeakDeriv_iff.2 ⟨fun _ ↦ 1, ?_,
    memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by norm_num)⟩
  rw [show deriv burgersFlux = id from funext deriv_burgersFlux]
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (continuous_id.locallyIntegrable.locallyIntegrableOn _)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    fun x _ ↦ by simpa using (hasDerivAt_id x).hasFDerivAt.hasLineDerivAt 1
theorem scalarEntropyFlux_burgersFlux (a : ℝ) : scalarEntropyFlux burgersFlux a = a ^ 3 / 3 := by
  rw [scalarEntropyFlux_def, show (fun s : ℝ ↦ s * deriv burgersFlux s) = fun s ↦ s ^ 2 by
    ext s; rw [deriv_burgersFlux]; ring]
  have hprim : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := fun x ↦
    (((hasDerivAt_id x).pow 3).div_const 3).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
    ((continuous_id.pow 2).intervalIntegrable 0 a)]; ring
theorem burgersFlux_taylor_sub (a b : ℝ) :
    burgersFlux b - burgersFlux a - deriv burgersFlux a * (b - a) = (b - a) ^ 2 / 2 := by
  rw [deriv_burgersFlux, burgersFlux_apply, burgersFlux_apply]; ring

/-- Subquadratic growth integrability: `f ∘ q₀ ∈ L^1` when `f ∈ W^{2,∞}_{\mathrm{loc}}`,
`f'' ∈ L^∞`, and `q₀ ∈ L^2`. -/
theorem integrable_comp_of_hasBoundedSecondWeakDeriv {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ} (hf :
    MemW2InftyLoc f) (hf₂ : HasBoundedSecondWeakDeriv f) {q₀ : ℝ → AddCircle L → ℝ} (hq₀ : MemLp
    (Function.uncurry q₀) 2 ((volume.restrict (Ioo 0 T)).prod volume)) : Integrable (fun z : ℝ ×
    AddCircle L ↦ f (q₀ z.1 z.2)) ((volume.restrict (Ioo 0 T)).prod volume) := by
  have := isFiniteMeasure_prod_slab L T
  obtain ⟨M, _, htaylor, -⟩ := hf.exists_taylor_sq_and_lipschitz_deriv hf₂
  refine (((integrable_const |f 0|).add ((hq₀.integrable one_le_two).norm.const_mul
      |deriv f 0|)).add (hq₀.integrable_sq.const_mul M)).mono'
    ((memW2InftyLoc_iff.1 hf).1.comp_aestronglyMeasurable hq₀.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  have ht := htaylor 0 (q₀ z.1 z.2); rw [sub_zero] at ht
  dsimp only [Pi.add_apply, Function.uncurry]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_add_le (f 0 + deriv f 0 * q₀ z.1 z.2) (f (q₀ z.1 z.2) - f 0 - deriv f 0 * q₀ z.1
    z.2)
  have h2 := abs_add_le (f 0) (deriv f 0 * q₀ z.1 z.2)
  rw [show f 0 + deriv f 0 * q₀ z.1 z.2 + (f (q₀ z.1 z.2) - f 0 - deriv f 0 * q₀ z.1 z.2) =
    f (q₀ z.1 z.2) by ring] at h1; rw [abs_mul] at h2; linarith

/-! ### Section 2: Bridges from `PeriodicSpacetimeCutoff` to `RelativeEnergySmoothTest` -/

private theorem periodicTestSpaceDeriv_eq_periodicSpaceDeriv {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t
    : ℝ) (x : AddCircle L) : periodicTestSpaceDeriv φ t x = periodicSpaceDeriv (φ t) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y => rw [periodicTestSpaceDeriv_coe, periodicSpaceDeriv_coe, spaceCover_def]
private theorem contDiff_lift_of_spacetimeCover {L : ℝ} {φ : ℝ → AddCircle L → ℝ} (hφ : ContDiff
    ℝ ∞ (spacetimeCover φ)) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2) := by
  rw [show (fun z : ℝ × ℝ ↦ φ z.1 z.2) =
      spacetimeCover φ ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm by
    ext ⟨t, x⟩; simp [spacetimeCover_apply]]
  exact hφ.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff

private theorem exists_sub_horizon_bump {T₁ T : ℝ} (hT₁ : 0 < T₁) (hT₁T : T₁ < T) : ∃ θ : ℝ → ℝ,
    ContDiff ℝ ∞ θ ∧ (∃ T₂ < T, ∀ t ≥ T₂, θ t = 0) ∧ θ 0 = 1 ∧ ∀ t ∈ Ioo 0 T₁, θ t = 1 ∧ deriv θ
    t = 0 := by
  let B : ContDiffBump (0 : ℝ) := ⟨T₁, (T₁ + T) / 2, hT₁, by linarith⟩
  refine ⟨fun t ↦ B t, B.contDiff, ⟨(T₁ + T) / 2, by linarith, fun t ht ↦ ?_⟩,
    B.one_of_mem_closedBall (by simp [Metric.mem_closedBall, B, hT₁.le]), fun t ht ↦ ?_⟩
  · rw [← Function.notMem_support, B.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact ht.trans (le_abs_self t)
  · have ht_ball : t ∈ Metric.ball (0 : ℝ) T₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    have hev : (fun s ↦ B s) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds ht_ball) fun _ hs ↦ B.one_of_mem_closedBall
      (Metric.ball_subset_closedBall hs)
    exact ⟨B.one_of_mem_closedBall (Metric.ball_subset_closedBall ht_ball),
      hev.deriv_eq.trans (by simp)⟩
private lemma prod_restrict_Ioo_le {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T) :
    ((volume.restrict (Ioo 0 T₁)).prod (volume : Measure (AddCircle L))) ≤ ((volume.restrict (Ioo
    0 T)).prod volume) :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT₁T) le_rfl) le_rfl
private theorem tendsto_restrict_Ioo_of_eq_on {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T) {f g :
    ℕ → ℝ × AddCircle L → ℝ} (heq : ∀ n, ∀ t ∈ Ioo 0 T₁, ∀ x : AddCircle L, f n (t, x) = g n (t,
    x)) (hlim : Tendsto (fun n ↦ eLpNorm (g n) 2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop
    (nhds 0)) : Tendsto (fun n ↦ eLpNorm (f n) 2 ((volume.restrict (Ioo 0 T₁)).prod volume))
    atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) ?_
  intro n; dsimp only; have hae : f n =ᵐ[(volume.restrict (Ioo 0 T₁)).prod volume] g n := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)]
      with ⟨t, x⟩ ht using heq n t ht x
  rw [eLpNorm_congr_ae hae]; exact eLpNorm_mono_measure (g n) (prod_restrict_Ioo_le hT₁T)

/-- Bridge from `PeriodicSpacetimeCutoff` to `IsSmoothApproxTestField`. -/
theorem isSmoothApproxTestField_of_weakDeriv {L T : ℝ} [Fact (0 < L)] {v vt vx : ℝ → AddCircle L
    → ℝ} {v₀ : AddCircle L → ℝ} (hT : 0 < T) (hv : MemLp (Function.uncurry v) 2 ((volume.restrict
    (Ioo 0 T)).prod volume)) (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0
    T)).prod volume)) (hvx : MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod
    volume)) (hd_t : HasPeriodicWeakTimeDeriv L T v vt) (hd_x : HasPeriodicWeakSpaceDeriv L T v
    vx) (hv₀ : HasInitialL2Trace L v v₀) : IsSmoothApproxTestField L T v vt vx v₀ := by
  refine (isSmoothApproxTestField_iff L T v vt vx v₀).2 ⟨hv, hvt, hvx, (hasInitialL2Trace_iff.1
    hv₀).1, fun T₁ hT₁ hT₁T ↦ ?_⟩
  obtain ⟨θ, hθ_smooth, hθ_supp, hθ0, hθ_on⟩ := exists_sub_horizon_bump hT₁ hT₁T
  obtain ⟨φ, hφ_smooth, -, hlim_v, hlim_vt, hlim_vx, hlim_0⟩ :=
    exists_smooth_periodic_cutoff_approx hT hv hvt hvx hd_t hd_x hv₀ hθ_smooth hθ_supp
  exact ⟨φ, fun n ↦ contDiff_lift_of_spacetimeCover (hφ_smooth n),
    tendsto_restrict_Ioo_of_eq_on hT₁T.le (fun _ t ht _ ↦ by simp [hθ_on t ht]) hlim_v,
    tendsto_restrict_Ioo_of_eq_on hT₁T.le (fun _ t ht _ ↦ by simp [hθ_on t ht]) hlim_vt,
    tendsto_restrict_Ioo_of_eq_on hT₁T.le (fun _ t ht _ ↦ by
      simp [periodicTestSpaceDeriv_eq_periodicSpaceDeriv, hθ_on t ht]) hlim_vx,
    by simpa [hθ0] using hlim_0⟩

/-- Bridge from `PeriodicSpacetimeCutoff` to `IsBoundedSmoothApproxTestField`. -/
theorem isBoundedSmoothApproxTestField_of_weakDeriv {L T : ℝ} [Fact (0 < L)] {v vt vx : ℝ →
    AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} (hT : 0 < T) (hv : MemLp (Function.uncurry v) ⊤
    ((volume.restrict (Ioo 0 T)).prod volume)) (hvt : MemLp (Function.uncurry vt) ⊤
    ((volume.restrict (Ioo 0 T)).prod volume)) (hvx : MemLp (Function.uncurry vx) ⊤
    ((volume.restrict (Ioo 0 T)).prod volume)) (hd_t : HasPeriodicWeakTimeDeriv L T v vt) (hd_x :
    HasPeriodicWeakSpaceDeriv L T v vx) (hv₀ : HasInitialL2Trace L v v₀) :
    IsBoundedSmoothApproxTestField L T v vt vx v₀ := by
  have := isFiniteMeasure_prod_slab L T
  have hsm := isSmoothApproxTestField_of_weakDeriv hT (hv.mono_exponent le_top)
    (hvt.mono_exponent le_top) (hvx.mono_exponent le_top) hd_t hd_x hv₀
  refine (isBoundedSmoothApproxTestField_iff L T v vt vx v₀).2 ⟨hsm, hv, hvt, hvx, fun T₁ hT₁
    hT₁T ↦ ?_⟩
  obtain ⟨θ, hθ_smooth, hθ_supp, hθ0, hθ_on⟩ := exists_sub_horizon_bump hT₁ hT₁T
  obtain ⟨φ, B, hB_nn, hφ_smooth, -, hφ_bdd, hlim_v, hlim_vt, hlim_vx, hlim_0⟩ :=
    exists_bounded_smooth_periodic_cutoff_approx hT hv hvt hvx hd_t hd_x hv₀ hθ_smooth hθ_supp
  refine ⟨φ, B, hB_nn, fun n ↦ contDiff_lift_of_spacetimeCover (hφ_smooth n),
    tendsto_restrict_Ioo_of_eq_on hT₁T.le (fun _ t ht _ ↦ by simp [hθ_on t ht]) hlim_v,
    tendsto_restrict_Ioo_of_eq_on hT₁T.le (fun _ t ht _ ↦ by simp [hθ_on t ht]) hlim_vt,
    tendsto_restrict_Ioo_of_eq_on hT₁T.le (fun _ t ht _ ↦ by
      simp [periodicTestSpaceDeriv_eq_periodicSpaceDeriv, hθ_on t ht]) hlim_vx,
    by simpa [hθ0] using hlim_0, fun n t ht x ↦ ?_⟩
  simpa only [periodicTestTimeDeriv_apply, periodicTimeDeriv_apply,
    periodicTestSpaceDeriv_eq_periodicSpaceDeriv] using hφ_bdd n t ⟨ht.1, ht.2.trans_le hT₁T.le⟩ x

/-- Any `L^2` periodic spacetime field with an `L^2` weak time derivative is in `MemLinfL2`. -/
theorem memLinfL2_of_hasPeriodicWeakTimeDeriv {L T : ℝ} [Fact (0 < L)] {v vt : ℝ → AddCircle L →
    ℝ} (hT : 0 < T) (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume)) (hd :
    HasPeriodicWeakTimeDeriv L T v vt) : MemLinfL2 T v :=
  (memLinfL2_iff T v).2 ⟨hv.aestronglyMeasurable, by
    rw [linfL2ENorm_def]; exact hd.essSup_eLpNorm_two_lt_top hT hv hvt⟩

/-- Almost-everywhere bound `|w t x| ≤ C` yields `MemLinfL2 T w` and `linfL2Norm T w ≤ √L * C`. -/
theorem memLinfL2_and_linfL2Norm_le_of_ae_bound {L T C : ℝ} [hL : Fact (0 < L)] {w : ℝ →
    AddCircle L → ℝ} (hw_meas : AEStronglyMeasurable (Function.uncurry w) ((volume.restrict (Ioo
    0 T)).prod volume)) (hC : 0 ≤ C) (h_ae : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0
    T)).prod volume), |w z.1 z.2| ≤ C) : MemLinfL2 T w ∧ linfL2Norm T w ≤ Real.sqrt L * C := by
  have hae_sq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x : AddCircle L ↦ (w t x) ^ 2) volume ∧
        ∫ x : AddCircle L, (w t x) ^ 2 ≤ (Real.sqrt L * C) ^ 2 := by
    filter_upwards [hw_meas.prodMk_left, Measure.ae_ae_of_ae_prod h_ae] with t hwm hwt
    have hsq_le : ∀ᵐ x : AddCircle L ∂volume, (w t x) ^ 2 ≤ C ^ 2 :=
      hwt.mono fun _ hx ↦ by nlinarith [abs_le.1 hx]
    have hint := (integrable_const (C ^ 2)).mono' (hwm.pow 2) (hsq_le.mono fun _ hx ↦ by
      dsimp only [Pi.pow_apply, Function.uncurry]; rwa [Real.norm_of_nonneg (sq_nonneg _)])
    refine ⟨hint, (integral_mono_ae hint (integrable_const (C ^ 2)) hsq_le).trans_eq ?_⟩
    rw [mul_pow, Real.sq_sqrt hL.out.le]
    simp [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le]
  have hB : 0 ≤ Real.sqrt L * C := mul_nonneg (Real.sqrt_nonneg L) hC
  exact ⟨memLinfL2_of_ae_integral_sq_le hw_meas hB hae_sq, linfL2Norm_le_of_ae_integral_sq_le
    hw_meas hB hae_sq⟩
private lemma exists_ae_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α →
    ℝ} (hu : MemLp u ⊤ μ) : ∃ R ≥ 0, ∀ᵐ z ∂μ, |u z| ≤ R := by
  have hne : eLpNormEssSup u μ ≠ ⊤ := by
    have h := hu.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hu.aestronglyMeasurable] at h
  refine ⟨(eLpNormEssSup u μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with z hz
  rw [← ENNReal.toReal_ofReal (abs_nonneg (u z)), ← Real.eNorm_eq_ofReal_abs]
  exact ENNReal.toReal_mono hne hz

/-- Every `L^∞((0, T) × AddCircle L)` periodic field belongs to `MemLinfL2 T w`. -/
theorem memLinfL2_of_memLp_top {L T : ℝ} [Fact (0 < L)] {w : ℝ → AddCircle L → ℝ} (hw : MemLp
    (Function.uncurry w) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)) : MemLinfL2 T w := by
  obtain ⟨R, hR, hae⟩ := exists_ae_le_of_memLp_top hw
  exact (memLinfL2_and_linfL2Norm_le_of_ae_bound hw.aestronglyMeasurable hR hae).1

/-! ### Section 3: Componentwise-hybrid Dafermos relative-energy Grönwall theorems -/

private lemma setIntegral_Ioo_integral_eq_prod {L T₁ T : ℝ} [Fact (0 < L)] (hT₁T : T₁ ≤ T) {g : ℝ
    → AddCircle L → ℝ} (hg : Integrable (Function.uncurry g) ((volume.restrict (Ioo 0 T₁)).prod
    volume)) (h0 : ∀ t ≥ T₁, ∀ x, g t x = 0) : (∫ t in Ioo 0 T, ∫ x : AddCircle L, g t x) = ∫ z :
    ℝ × AddCircle L, g z.1 z.2 ∂((volume.restrict (Ioo 0 T₁)).prod volume) :=
  (setIntegral_Ioo_eq_of_zero_ge hT₁T fun t ht ↦ by simp [h0 t ht]).trans (integral_prod _ hg).symm
private lemma integral_mul_weightedRelEntropyDensity {α : Type*} [MeasurableSpace α] {μ : Measure
    α} {N : ℕ} (w : Fin N → ℝ) {c : α → ℝ} {a b : Fin N → α → ℝ} (hη : Integrable (fun z ↦ c z *
    weightedQuadraticEntropy w (fun j ↦ a j z)) μ) (hab : ∀ j, Integrable (fun z ↦ w j * ((c z *
    b j z) * a j z)) μ) (hbb : ∀ j, Integrable (fun z ↦ w j * (c z * ((b j z) ^ 2 / 2))) μ) :
    Integrable (fun z ↦ c z * weightedRelEntropyDensity w (fun j ↦ a j z) (fun j ↦ b j z)) μ ∧ (∫
    z, c z * weightedRelEntropyDensity w (fun j ↦ a j z) (fun j ↦ b j z) ∂μ) = (∫ z, c z *
    weightedQuadraticEntropy w (fun j ↦ a j z) ∂μ) - (∑ j, ∫ z, w j * ((c z * b j z) * a j z) ∂μ)
    + (∑ j, ∫ z, w j * (c z * ((b j z) ^ 2 / 2)) ∂μ) := by
  have hpt : ∀ z, c z * weightedRelEntropyDensity w (fun j ↦ a j z) (fun j ↦ b j z) = (c z *
      weightedQuadraticEntropy w (fun j ↦ a j z) - ∑ j, w j * ((c z * b j z) * a j z)) +
      ∑ j, w j * (c z * ((b j z) ^ 2 / 2)) := fun z ↦ by
    rw [weightedRelEntropyDensity_polarization]; simp only [mul_sub, mul_add,
      weightedQuadraticEntropy_apply, Finset.mul_sum]
    congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1 := integrable_finsetSum Finset.univ fun j _ ↦ hab j
  have hs2 := integrable_finsetSum Finset.univ fun j _ ↦ hbb j
  refine ⟨((hη.sub hs1).add hs2).congr (.of_forall fun z ↦ (hpt z).symm), ?_⟩
  have h1 := integral_add (hη.sub hs1) hs2; simp only [Pi.sub_apply] at h1
  have h5 : (∫ z, c z * weightedRelEntropyDensity w (fun j ↦ a j z) (fun j ↦ b j z) ∂μ) = _ :=
    integral_congr_ae (.of_forall hpt)
  linarith [integral_sub hη hs1, integral_finsetSum Finset.univ fun j _ ↦ hab j,
    integral_finsetSum Finset.univ fun j _ ↦ hbb j]

/-- Master weighted relative-energy time-cutoff inequality in the componentwise-hybrid regime. -/
theorem weightedRelEntropy_time_cutoff_ineq_of_mixed {L T : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 <
    T) (w : Fin N → ℝ) {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N → ℝ) → ℝ} {qInit : Fin N →
    AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ} (hq : IsPeriodicEntropySolution L T F S
    (weightedQuadraticEntropy w) ψ D qInit q) {qBar qBart qBarx : Fin N → ℝ → AddCircle L → ℝ}
    {qBarInit : Fin N → AddCircle L → ℝ} (hqBar_reg : ∀ j : Fin N, (MemLp (fun z : ℝ × AddCircle
    L ↦ F j (fun i ↦ q i z.1 z.2)) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧ MemLp (fun z : ℝ
    × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
    IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j)) ∨
    IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j)) {G : ℝ → ℝ}
    (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ → (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle
    L, D (fun i ↦ q i t x))) - (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L, ((θ t *
    qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) + (θ t * qBar j t x) * S
    j (fun i ↦ q i t x)))) + (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t * (∫ x, qBar j t x * qBart
    j t x))) ≤ ∫ t in Ioo 0 T, θ t * G t) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) : - (∫ t in
    Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t) - θ 0 * weightedRelEntropyInit w
    qInit qBarInit ≤ ∫ t in Ioo 0 T, θ t * G t := by
  have hqBar : ∀ j, IsSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j) := fun
    j ↦ (hqBar_reg j).elim (fun h ↦ h.2.2) (fun h ↦ h.toIsSmoothApproxTestField)
  obtain ⟨T₁, _, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  have hθ'_zero : ∀ t ≥ T₁, deriv θ t = 0 := fun _ ht ↦ cutoff_deriv_eq_zero_of_ge hθ hθ_zero ht
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hsub := prod_restrict_Ioo_le (L := L) hT₁T.le; have hθ_cont := hθ.contDiff.continuous
  have hI {g : ℝ → AddCircle L → ℝ} (hg : Integrable (Function.uncurry g) μI) (h0 : ∀ t ≥ T₁, ∀
    x, g t x = 0) := setIntegral_Ioo_integral_eq_prod hT₁T.le hg h0
  have hθ'_cont : Continuous (deriv θ) := hθ.contDiff.continuous_deriv (by simp)
  have h_sum_bal : ∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x, (deriv θ t * qBar j t x) * q j t x) +
      ∑ j : Fin N, w j * (∫ x, (θ 0 * qBarInit j x) * qInit j x) =
      - (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x, ((θ t * qBart j t x) * q j t x +
        (θ t * qBarx j t x) * F j (fun i ↦ q i t x) +
        (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
    let g₁ := fun t x ↦ (deriv θ t * qBar j t x) * q j t x
    let g₂ := fun t x ↦ (θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x)
    let g₃ := fun t x ↦ (θ t * qBar j t x) * S j (fun i ↦ q i t x)
    let gL := fun t x ↦ (deriv θ t * qBar j t x + θ t * qBart j t x) * q j t x + (θ t * qBarx j t
      x) * F j (fun i ↦ q i t x)
    have hj_bal := (hqBar_reg j).elim (fun h ↦
      hq.toIsPeriodicWeakBalanceSolution.weak_balance_of_smoothApprox_l2 hT j h.1 h.2.1 h.2.2 hθ)
      (fun h ↦ hq.toIsPeriodicWeakBalanceSolution.weak_balance_of_boundedSmoothApprox hT j h hθ)
    obtain ⟨hi_F, hi_S⟩ : Integrable (Function.uncurry fun t x ↦ (θ t * qBarx j t x) * F j (fun i
      ↦ q i t x)) μI ∧ Integrable (Function.uncurry g₃) μI := (hqBar_reg j).elim (fun h ↦
      ⟨(memLp_prod_cutoff_mul hT₁T.le hθ_cont h.2.2.memLp_spaceDeriv).integrable_mul
      (h.1.mono_measure hsub), (memLp_prod_cutoff_mul hT₁T.le hθ_cont
      h.2.2.memLp_val).integrable_mul (h.2.1.mono_measure hsub)⟩) (fun h ↦
      ⟨integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont h.memLp_top_spaceDeriv (hq.integrable_flux
      j), integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont h.memLp_top_val (hq.integrable_source j)⟩)
    have hq_sub := (hq.memLinfL2 j).memLp_two_prod.mono_measure hsub
    have hi1 : Integrable (Function.uncurry g₁) μI := (memLp_prod_cutoff_mul hT₁T.le hθ'_cont
      (hqBar j).memLp_val).integrable_mul hq_sub
    have hiBC : Integrable (Function.uncurry g₂) μI := ((memLp_prod_cutoff_mul hT₁T.le hθ_cont
      (hqBar j).memLp_timeDeriv).integrable_mul hq_sub).add hi_F
    have hiLHS : Integrable (Function.uncurry gL) μI :=
      (hi1.add hiBC).congr (.of_forall fun _ ↦ by dsimp [Function.uncurry, gL, g₁, g₂]; ring)
    have hiRHS : Integrable (Function.uncurry fun t x ↦ g₂ t x + g₃ t x) μI := hiBC.add hi_S
    rw [hI hiLHS (fun t ht _ ↦ by simp [gL, hθ_zero t ht, hθ'_zero t ht]),
        hI hi_S (fun t ht _ ↦ by simp [g₃, hθ_zero t ht])] at hj_bal
    rw [hI hi1 (fun t ht _ ↦ by simp [g₁, hθ'_zero t ht]),
        hI hiRHS (fun t ht _ ↦ by simp [g₂, g₃, hθ_zero t ht])]
    have ha1 := integral_add hiLHS hi_S; have ha2 := integral_add hi1 hiRHS
    have hcg : (∫ z, (gL z.1 z.2 + g₃ z.1 z.2) ∂μI) = ∫ z, (g₁ z.1 z.2 + (g₂ z.1 z.2 + g₃ z.1 z.2))
        ∂μI := integral_congr_ae (.of_forall fun _ ↦ by dsimp [gL, g₁, g₂, g₃]; ring)
    dsimp only [Function.uncurry] at ha1 ha2
    linarith [congrArg (w j * ·) (by linarith : (∫ z, g₁ z.1 z.2 ∂μI) +
      ∫ x, (θ 0 * qBarInit j x) * qInit j x = -∫ z, (g₂ z.1 z.2 + g₃ z.1 z.2) ∂μI)]
  have hi_eta := integrable_prod_cutoff_mul hT₁T.le hθ'_cont hq.integrable_entropy
  have hi_cross : ∀ j, Integrable (fun z : ℝ × AddCircle L ↦ w j * ((deriv θ z.1 * qBar j z.1
    z.2) * q j z.1 z.2)) μI := fun j ↦ ((memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar
    j).memLp_val).integrable_mul ((hq.memLinfL2 j).memLp_two_prod.mono_measure hsub)).const_mul _
  have hi_bar : ∀ j, Integrable (fun z : ℝ × AddCircle L ↦ w j * (deriv θ z.1 *
      ((qBar j z.1 z.2) ^ 2 / 2))) μI := fun j ↦
    ((((memLp_prod_cutoff_mul hT₁T.le hθ'_cont (hqBar j).memLp_val).integrable_mul
      ((hqBar j).memLp_val.mono_measure hsub)).div_const 2).congr
      (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)).const_mul _
  obtain ⟨hi_rel, hpol_prod⟩ := integral_mul_weightedRelEntropyDensity (μ := μI) w (c := fun z ↦
    deriv θ z.1) (a := fun j z ↦ q j z.1 z.2) (b := fun j z ↦ qBar j z.1 z.2) hi_eta hi_cross
    hi_bar
  have ht1 : ∫ t in Ioo 0 T, deriv θ t * weightedRelEntropySpatial w q qBar t =
      ∫ z, deriv θ z.1 * weightedRelEntropyDensity w (fun j ↦ q j z.1 z.2)
        (fun j ↦ qBar j z.1 z.2) ∂μI := by
    simp_rw [weightedRelEntropySpatial_def, ← integral_const_mul]
    exact hI hi_rel fun t ht _ ↦ by simp [hθ'_zero t ht]
  have ht2 : ∫ t in Ioo 0 T, deriv θ t * (∫ x, weightedQuadraticEntropy w (fun j ↦ q j t x)) =
      ∫ z, deriv θ z.1 * weightedQuadraticEntropy w (fun j ↦ q j z.1 z.2) ∂μI := by
    simp_rw [← integral_const_mul]; exact hI hi_eta fun t ht _ ↦ by simp [hθ'_zero t ht]
  have ht3 : ∀ j, w j * (∫ t in Ioo 0 T, ∫ x, (deriv θ t * qBar j t x) * q j t x) =
      ∫ z, w j * ((deriv θ z.1 * qBar j z.1 z.2) * q j z.1 z.2) ∂μI := fun j ↦ by
    rw [← integral_const_mul]; simp_rw [← integral_const_mul]
    exact hI (hi_cross j) fun t ht _ ↦ by simp [hθ'_zero t ht]
  have ht4 : ∀ j, w j * (∫ t in Ioo 0 T, deriv θ t * (∫ x, (qBar j t x) ^ 2 / 2)) =
      ∫ z, w j * (deriv θ z.1 * ((qBar j z.1 z.2) ^ 2 / 2)) ∂μI := fun j ↦ by
    rw [← integral_const_mul]; simp_rw [← integral_const_mul]
    exact hI (hi_bar j) fun t ht _ ↦ by simp [hθ'_zero t ht]
  simp_rw [← ht1, ← ht2, ← ht3, ← ht4] at hpol_prod
  obtain ⟨-, hpol_0⟩ := integral_mul_weightedRelEntropyDensity (μ := (volume : Measure (AddCircle
    L))) w (c := fun _ ↦ θ 0) (a := qInit) (b := qBarInit) (hq.integrable_entropy_init.const_mul
    (θ 0)) (fun j ↦ ((((hqBar j).memLp_init.const_mul (θ 0)).integrable_mul (hq.memLp_init
    j)).congr (.of_forall fun _ ↦ rfl)).const_mul (w j)) (fun j ↦ ((((hqBar
    j).memLp_init.integrable_sq.div_const 2).const_mul (θ 0)).const_mul _))
  simp_rw [integral_const_mul] at hpol_0; rw [← weightedRelEntropyInit_def] at hpol_0
  have h_sum_qibp : - (∑ j : Fin N, w j * (∫ t in Ioo 0 T, deriv θ t * (∫ x, (qBar j t x) ^ 2 / 2)))
      - (∑ j : Fin N, w j * (θ 0 * (∫ x, (qBarInit j x) ^ 2 / 2))) =
      ∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t * (∫ x, qBar j t x * qBart j t x)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linarith [congrArg (w j * ·) ((hqBar j).time_cutoff_quadratic_ibp hT hθ)]
  linarith [hq.time_cutoff_entropy_ineq hθ, hflux_diss θ hθ]

/-- Master Dafermos weighted relative-energy Grönwall theorem in the componentwise-hybrid regime. -/
theorem weightedRelEntropy_gronwall_of_mixed {L T K : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0 < T) (hK
    : 0 ≤ K) (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D : (Fin N →
    ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ} (hq :
    IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q) {qBar qBart qBarx
    : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ} (hqBar_reg : ∀ j : Fin N,
    (MemLp (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2)) 2 ((volume.restrict (Ioo 0
    T)).prod volume) ∧ MemLp (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2
    ((volume.restrict (Ioo 0 T)).prod volume) ∧ IsSmoothApproxTestField L T (qBar j) (qBart j)
    (qBarx j) (qBarInit j)) ∨ IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j)
    (qBarInit j)) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤
    g t) (hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ → (∫ t in Ioo 0 T, θ t * (∫ x :
    AddCircle L, D (fun i ↦ q i t x))) - (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L,
    ((θ t * qBart j t x) * q j t x + (θ t * qBarx j t x) * F j (fun i ↦ q i t x) + (θ t * qBar j
    t x) * S j (fun i ↦ q i t x)))) + (∑ j : Fin N, w j * (∫ t in Ioo 0 T, θ t * (∫ x, qBar j t x
    * qBart j t x))) ≤ ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w q qBar t + g t)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), weightedRelEntropySpatial w q qBar t ≤
    (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) * Real.exp (K * T) := by
  have hqBar_l2 : ∀ j, MemLp (Function.uncurry (qBar j)) 2 ((volume.restrict (Ioo 0 T)).prod
    volume) := fun j ↦ (hqBar_reg j).elim (fun h ↦ h.2.2.memLp_val) (fun h ↦
    h.toIsSmoothApproxTestField.memLp_val)
  have hE_int : IntegrableOn (weightedRelEntropySpatial w q qBar) (Ioo 0 T) volume :=
    ((integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
      (((hq.memLinfL2 j).memLp_two_prod).sub (hqBar_l2 j)).integrable_sq.const_mul
        (w j / 2)).integral_prod_left).congr (.of_forall fun t ↦ by
      rw [weightedRelEntropySpatial_def]; exact integral_congr_ae (.of_forall fun _ ↦ by
        simp [weightedRelEntropyDensity_apply, Function.uncurry]))
  have h_ii {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T) volume) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      IntervalIntegrable f volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (by rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc])).mono_set
      (by rw [uIcc_of_le hT.le, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)
  have h_ae_int := ae_le_add_integral_of_time_cutoff_ineq hT hE_int ((hE_int.const_mul K).add hg)
    fun _ hθ ↦ weightedRelEntropy_time_cutoff_ineq_of_mixed hT w hq hqBar_reg hflux_diss hθ
  have h_gron : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), weightedRelEntropySpatial w q qBar t ≤
      (weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) +
        K * ∫ s in 0..t, weightedRelEntropySpatial w q qBar s := by
    filter_upwards [h_ae_int, self_mem_ae_restrict measurableSet_Ioo] with t ht htIoo
    have hsplit := intervalIntegral.integral_add ((h_ii hE_int htIoo).const_mul K) (h_ii hg htIoo)
    rw [intervalIntegral.integral_const_mul] at hsplit
    have hg_le : ∫ s in 0..t, g s ≤ ∫ s in Ioo 0 T, g s := by
      rw [intervalIntegral.integral_of_le htIoo.1.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact setIntegral_mono_set hg ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hg_nn))
        (.of_forall fun _ h ↦ Ioo_subset_Ioo_right htIoo.2.le h)
    dsimp at ht; linarith
  have h_exp := ae_le_mul_exp_of_ae_le_add_mul_integral hT.le hE_int hK h_gron
  have hC_nn : 0 ≤ weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s := add_nonneg
    (weightedRelEntropyInit_nonneg hw _ _) (setIntegral_nonneg measurableSet_Ioo hg_nn)
  filter_upwards [h_exp, self_mem_ae_restrict measurableSet_Ioo] with t ht htIoo
  exact ht.trans (by gcongr; linarith [htIoo.2])

/-- Componentwise `L^\infty(0, T; L^2(AddCircle L))` error bound in the hybrid regime. -/
theorem linfL2Norm_sub_le_of_weightedRelEntropy_mixed {L T K : ℝ} [Fact (0 < L)] {N : ℕ} (hT : 0
    < T) (hK : 0 ≤ K) (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) {F S : Fin N → (Fin N → ℝ) → ℝ} {ψ D :
    (Fin N → ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ} (hq :
    IsPeriodicEntropySolution L T F S (weightedQuadraticEntropy w) ψ D qInit q) {qBar qBart qBarx
    : Fin N → ℝ → AddCircle L → ℝ} {qBarInit : Fin N → AddCircle L → ℝ} (hqBar_reg : ∀ j : Fin N,
    (MemLp (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2)) 2 ((volume.restrict (Ioo 0
    T)).prod volume) ∧ MemLp (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2)) 2
    ((volume.restrict (Ioo 0 T)).prod volume) ∧ IsSmoothApproxTestField L T (qBar j) (qBart j)
    (qBarx j) (qBarInit j)) ∨ IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j)
    (qBarInit j)) (hqBar_linf : ∀ j : Fin N, MemLinfL2 T (qBar j)) {g : ℝ → ℝ} (hg : IntegrableOn
    g (Ioo 0 T) volume) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t) (hflux_diss : ∀ θ : ℝ → ℝ,
    IsNonnegTimeCutoff T θ → (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x))) -
    (∑ j : Fin N, w j * (∫ t in Ioo 0 T, ∫ x : AddCircle L, ((θ t * qBart j t x) * q j t x + (θ t
    * qBarx j t x) * F j (fun i ↦ q i t x) + (θ t * qBar j t x) * S j (fun i ↦ q i t x)))) + (∑ j
    : Fin N, w j * (∫ t in Ioo 0 T, θ t * (∫ x, qBar j t x * qBart j t x))) ≤ ∫ t in Ioo 0 T, θ t
    * (K * weightedRelEntropySpatial w q qBar t + g t)) {j : Fin N} (hwj : 0 < w j) : MemLinfL2 T
    (fun t x ↦ q j t x - qBar j t x) ∧ linfL2Norm T (fun t x ↦ q j t x - qBar j t x) ≤ Real.sqrt
    (2 * ((weightedRelEntropyInit w qInit qBarInit + ∫ s in Ioo 0 T, g s) * Real.exp (K * T)) / w
    j) :=
  linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le hw
    (mul_nonneg (add_nonneg (weightedRelEntropyInit_nonneg hw _ _)
      (setIntegral_nonneg measurableSet_Ioo hg_nn)) (Real.exp_pos _).le)
    (fun i ↦ hq.memLinfL2 i) hqBar_linf
    (weightedRelEntropy_gronwall_of_mixed hT hK w hw hq hqBar_reg hg hg_nn hflux_diss) hwj

/-! ### Section 4: Time-cutoff spatial integration by parts and relative scalar flux bounds -/

private theorem contDiff_one_spaceCover_slice {L : ℝ} {φ : ℝ → AddCircle L → ℝ} (hφ : ContDiff ℝ
    (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2)) (t : ℝ) : ContDiff ℝ 1 (spaceCover (φ t)) := by
  rw [spaceCover_def]
  exact (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp (contDiff_const.prodMk contDiff_id)
private theorem memLp_two_slice {L : ℝ} [Fact (0 < L)] {φ : ℝ → AddCircle L → ℝ} (hφ : ContDiff ℝ
    (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2)) (t : ℝ) : MemLp (φ t) 2 volume :=
  memLp_init_of_continuous ((continuous_uncurry_lift hφ.continuous).comp
    ((continuous_const (y := t)).prodMk continuous_id))
private theorem memLp_two_periodicSpaceDeriv_slice {L : ℝ} [Fact (0 < L)] {φ : ℝ → AddCircle L →
    ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2)) (t : ℝ) : MemLp (periodicSpaceDeriv
    (φ t)) 2 volume :=
  (memLp_init_of_continuous ((continuous_spaceDeriv_of_contDiff hφ).comp
    ((continuous_const (y := t)).prodMk continuous_id))).ae_eq
    (.of_forall fun x ↦ periodicTestSpaceDeriv_eq_periodicSpaceDeriv φ t x)

/-- Periodic spatial integration by parts under a smooth nonnegative time cutoff for two
`IsSmoothApproxTestField`s: `∫_0^T θ(t) (∫_Ω (u v_x + u_x v) dx) dt = 0`. -/
theorem IsSmoothApproxTestField.time_cutoff_space_ibp {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {u ut
    ux v vt vx : ℝ → AddCircle L → ℝ} {u₀ v₀ : AddCircle L → ℝ} (hu : IsSmoothApproxTestField L T
    u ut ux u₀) (hv : IsSmoothApproxTestField L T v vt vx v₀) {θ : ℝ → ℝ} (hθ :
    IsNonnegTimeCutoff T θ) : ∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, (u t x * vx t x + ux t x
    * v t x)) = 0 := by
  obtain ⟨T₁, hT₁, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  obtain ⟨ψ, hψ_smooth, hlim_u, -, hlim_ux, -⟩ := ((isSmoothApproxTestField_iff L T u ut ux u₀).1
    hu).2.2.2.2 T₁ hT₁ hT₁T
  obtain ⟨χ, hχ_smooth, hlim_v, -, hlim_vx, -⟩ := ((isSmoothApproxTestField_iff L T v vt vx v₀).1
    hv).2.2.2.2 T₁ hT₁ hT₁T
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hsub := prod_restrict_Ioo_le (L := L) hT₁T.le; have hθ_cont := hθ.contDiff.continuous
  have hψ_T := fun n ↦ memLp_prod_of_continuous (T₁ := T) (continuous_uncurry_lift (hψ_smooth
    n).continuous)
  have hψx_T := fun n ↦ memLp_prod_of_continuous (T₁ := T) (continuous_spaceDeriv_of_contDiff
    (hψ_smooth n))
  have hχ_I := fun n ↦ memLp_prod_of_continuous (T₁ := T₁) (continuous_uncurry_lift (hχ_smooth
    n).continuous)
  have hχx_I := fun n ↦ memLp_prod_of_continuous (T₁ := T₁) (continuous_spaceDeriv_of_contDiff
    (hχ_smooth n))
  have hscale {a : ℕ → ℝ × AddCircle L → ℝ} {b : ℝ × AddCircle L → ℝ}
      (ha : ∀ n, AEStronglyMeasurable (a n) μI) (hb : AEStronglyMeasurable b μI)
      (hl : Tendsto (fun n ↦ eLpNorm (fun z ↦ a n z - b z) 2 μI) atTop (𝓝 0)) :
      Tendsto (fun n ↦ eLpNorm (fun z : ℝ × AddCircle L ↦ θ z.1 * a n z - θ z.1 * b z) 2 μI)
        atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T₁)
      hθ_cont.continuousOn
    let M' : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
    have hmθ := (hθ_cont.comp continuous_fst).aestronglyMeasurable (μ := μI)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hl (a := (M' : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top))
      (fun _ ↦ bot_le) fun n ↦ ?_
    simpa [ENNReal.smul_def] using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M')
      (f := fun z : ℝ × AddCircle L ↦ θ z.1 * a n z - θ z.1 * b z) (g := fun z ↦ a n z - b z)
      ((hmθ.mul (ha n)).sub (hmθ.mul hb)) (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (self_mem_ae_restrict measurableSet_Ioo)] with z hz
        rw [show θ z.1 * a n z - θ z.1 * b z = θ z.1 * (a n z - b z) by ring, ← NNReal.coe_le_coe,
          NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hM z.1 (Ioo_subset_Icc_self hz)).trans (le_max_left M
          0)) (abs_nonneg _)) 2
  have h_zero_n : ∀ n, (∫ z, (θ z.1 * ψ n z.1 z.2) * periodicTestSpaceDeriv (χ n) z.1 z.2 ∂μI) +
        (∫ z, (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * χ n z.1 z.2 ∂μI) = 0 := fun n ↦ by
    have hi1 : Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * ψ n z.1 z.2) *
      periodicTestSpaceDeriv (χ n) z.1 z.2) μI := (memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψ_T
      n)).integrable_mul (hχx_I n)
    have hi2 : Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1
      z.2) * χ n z.1 z.2) μI := (memLp_prod_cutoff_mul hT₁T.le hθ_cont (hψx_T n)).integrable_mul
      (hχ_I n)
    have hi12 : Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * ψ n z.1 z.2) *
      periodicTestSpaceDeriv (χ n) z.1 z.2 + (θ z.1 * periodicTestSpaceDeriv (ψ n) z.1 z.2) * χ n
      z.1 z.2) μI := hi1.add hi2
    rw [← integral_add hi1 hi2, integral_prod _ hi12]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_); dsimp only [Pi.zero_apply]
    have hadd := integral_add ((memLp_two_slice (hψ_smooth n) t).integrable_mul
      (memLp_two_periodicSpaceDeriv_slice (hχ_smooth n) t)) ((memLp_two_periodicSpaceDeriv_slice
      (hψ_smooth n) t).integrable_mul (memLp_two_slice (hχ_smooth n) t))
    simp only [Pi.mul_apply] at hadd
    rw [show (fun x : AddCircle L ↦ (θ t * ψ n t x) * periodicTestSpaceDeriv (χ n) t x +
          (θ t * periodicTestSpaceDeriv (ψ n) t x) * χ n t x) =
        fun x ↦ θ t * (ψ n t x * periodicSpaceDeriv (χ n t) x +
          periodicSpaceDeriv (ψ n t) x * χ n t x) by
        ext x; simp only [periodicTestSpaceDeriv_eq_periodicSpaceDeriv]; ring,
      integral_const_mul, hadd,
      integral_mul_periodicSpaceDeriv_eq_neg (contDiff_one_spaceCover_slice (hψ_smooth n) t)
        (contDiff_one_spaceCover_slice (hχ_smooth n) t), neg_add_cancel, mul_zero]
  have hlim1 := tendsto_integral_mul_of_tendsto_prod_two (fun n ↦ memLp_prod_cutoff_mul hT₁T.le
    hθ_cont (hψ_T n)) (memLp_prod_cutoff_mul hT₁T.le hθ_cont hu.memLp_val) hχx_I
    (hv.memLp_spaceDeriv.mono_measure hsub) (hscale (fun n ↦ ((hψ_T n).mono_measure
    hsub).aestronglyMeasurable) (hu.memLp_val.mono_measure hsub).aestronglyMeasurable hlim_u)
    hlim_vx
  have hlim2 := tendsto_integral_mul_of_tendsto_prod_two (fun n ↦ memLp_prod_cutoff_mul hT₁T.le
    hθ_cont (hψx_T n)) (memLp_prod_cutoff_mul hT₁T.le hθ_cont hu.memLp_spaceDeriv) hχ_I
    (hv.memLp_val.mono_measure hsub) (hscale (fun n ↦ ((hψx_T n).mono_measure
    hsub).aestronglyMeasurable) (hu.memLp_spaceDeriv.mono_measure hsub).aestronglyMeasurable
    hlim_ux) hlim_v
  have hsum0 : (∫ z, (θ z.1 * u z.1 z.2) * vx z.1 z.2 ∂μI) + (∫ z, (θ z.1 * ux z.1 z.2) * v z.1
    z.2 ∂μI) = 0 := tendsto_nhds_unique ((hlim1.add hlim2).congr h_zero_n) tendsto_const_nhds
  have hi_u_vx : Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * u z.1 z.2) * vx z.1 z.2) μI :=
    (memLp_prod_cutoff_mul hT₁T.le hθ_cont hu.memLp_val).integrable_mul
    (hv.memLp_spaceDeriv.mono_measure hsub)
  have hi_ux_v : Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * ux z.1 z.2) * v z.1 z.2) μI :=
    (memLp_prod_cutoff_mul hT₁T.le hθ_cont hu.memLp_spaceDeriv).integrable_mul
    (hv.memLp_val.mono_measure hsub)
  simp_rw [← integral_const_mul]
  rw [setIntegral_Ioo_integral_eq_prod hT₁T.le
      ((hi_u_vx.add hi_ux_v).congr (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring))
      (fun t ht _ ↦ by simp [hθ_zero t ht]),
    show (∫ z : ℝ × AddCircle L, θ z.1 * (u z.1 z.2 * vx z.1 z.2 + ux z.1 z.2 * v z.1 z.2) ∂μI) =
      ∫ z : ℝ × AddCircle L, ((θ z.1 * u z.1 z.2) * vx z.1 z.2 +
        (θ z.1 * ux z.1 z.2) * v z.1 z.2) ∂μI from integral_congr_ae (.of_forall fun _ ↦ by ring),
    integral_add hi_u_vx hi_ux_v, hsum0]

/-- Self-pairing spatial integration by parts under a smooth nonnegative time cutoff. -/
theorem IsSmoothApproxTestField.time_cutoff_space_self_ibp {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u ut ux : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : IsSmoothApproxTestField L T u ut
    ux u₀) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) : ∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L,
    u t x * ux t x) = 0 := by
  have h2 := hu.time_cutoff_space_ibp hT hu hθ
  have heq : (fun t ↦ θ t * (∫ x : AddCircle L, (u t x * ux t x + ux t x * u t x))) =
      fun t ↦ 2 * (θ t * (∫ x : AddCircle L, u t x * ux t x)) := by
    ext t; rw [show (fun x : AddCircle L ↦ u t x * ux t x + ux t x * u t x) =
      fun x ↦ 2 * (u t x * ux t x) by ext x; ring, integral_const_mul]; ring
  rw [heq, integral_const_mul] at h2; linarith

private theorem memLp_top_comp_continuous {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℝ
    → ℝ} (hg : Continuous g) {u : α → ℝ} (hu : MemLp u ⊤ μ) : MemLp (fun z ↦ g (u z)) ⊤ μ := by
  obtain ⟨R, _, hae⟩ := exists_ae_le_of_memLp_top hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hg.continuousOn
  exact memLp_top_of_bound (hg.comp_aestronglyMeasurable hu.aestronglyMeasurable) M (hae.mono fun
    z hz ↦ hM (u z) (abs_le.1 hz))

/-- For any `IsBoundedSmoothApproxTestField`, continuous `g : ℝ → ℝ`, and smooth nonnegative time
cutoff `θ`, `∫_0^T θ(t) (∫_Ω g(v(t, x)) v_x(t, x) dx) dt = 0`. -/
theorem IsBoundedSmoothApproxTestField.time_cutoff_comp_mul_spaceDeriv_eq_zero {L T : ℝ} [Fact (0
    < L)] (hT : 0 < T) {v vt vx : ℝ → AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} (hv :
    IsBoundedSmoothApproxTestField L T v vt vx v₀) {g : ℝ → ℝ} (hg : Continuous g) {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) : ∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, g (v t x) * vx t x)
    = 0 := by
  obtain ⟨T₁, hT₁, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  obtain ⟨ψ, B, _, hψ_smooth, hlim_v, -, hlim_vx, -, hψ_bdd⟩ :=
    ((isBoundedSmoothApproxTestField_iff L T v vt vx v₀).1 hv).2.2.2.2 T₁ hT₁ hT₁T
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have := isFiniteMeasure_prod_slab L T₁; have hθ_cont := hθ.contDiff.continuous
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T₁)
    hθ_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-B) B) hg.continuousOn
  have h_zero_n : ∀ n, ∫ z : ℝ × AddCircle L,
      θ z.1 * (g (ψ n z.1 z.2) * periodicTestSpaceDeriv (ψ n) z.1 z.2) ∂μI = 0 := fun n ↦ by
    have hc_int : Integrable (fun z : ℝ × AddCircle L ↦ θ z.1 * (g (ψ n z.1 z.2) *
      periodicTestSpaceDeriv (ψ n) z.1 z.2)) μI := (memLp_prod_of_continuous (T₁ := T₁)
      ((hθ_cont.comp continuous_fst).mul ((hg.comp (continuous_uncurry_lift (hψ_smooth
      n).continuous)).mul (continuous_spaceDeriv_of_contDiff (hψ_smooth n))))).integrable
      one_le_two
    rw [integral_prod _ hc_int]; refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [integral_const_mul, integral_congr_ae (.of_forall fun _ ↦ by
        rw [periodicTestSpaceDeriv_eq_periodicSpaceDeriv]),
      (hasPeriodicSpaceWeakDeriv_of_contDiff (ψ n t)
        (contDiff_one_spaceCover_slice (hψ_smooth n) t)).integral_comp_mul_eq_zero hg
        (memLp_two_periodicSpaceDeriv_slice (hψ_smooth n) t), mul_zero]
  obtain ⟨n₁, hn₁_mono, hn₁_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    hlim_v).exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂_mono, hn₂_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((hlim_vx.comp hn₁_mono.tendsto_atTop).congr fun _ ↦ rfl)).exists_seq_tendsto_ae
  let m : ℕ → ℕ := fun k ↦ n₁ (n₂ k)
  have htend : Tendsto (fun k ↦ ∫ z : ℝ × AddCircle L,
      θ z.1 * (g (ψ (m k) z.1 z.2) * periodicTestSpaceDeriv (ψ (m k)) z.1 z.2) ∂μI) atTop
      (𝓝 (∫ z : ℝ × AddCircle L, θ z.1 * (g (v z.1 z.2) * vx z.1 z.2) ∂μI)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Mθ 0 * (max Mg 0 * B)) (fun k ↦
      ((hθ_cont.comp continuous_fst).mul ((hg.comp (continuous_uncurry_lift (hψ_smooth (m
      k)).continuous)).mul (continuous_spaceDeriv_of_contDiff (hψ_smooth (m
      k))))).aestronglyMeasurable) (integrable_const _) (fun k ↦ ?_) ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (self_mem_ae_restrict measurableSet_Ioo)] with z hz
      obtain ⟨h1, -, h3⟩ := hψ_bdd (m k) z.1 hz z.2
      have hg_le : |g (ψ (m k) z.1 z.2)| ≤ max Mg 0 :=
        le_trans (by simpa only [Real.norm_eq_abs] using hMg (ψ (m k) z.1 z.2) (abs_le.1 h1))
          (le_max_left Mg 0)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul ((hMθ z.1 (Ioo_subset_Icc_self hz)).trans (le_max_left Mθ 0)) (mul_le_mul
        hg_le h3 (abs_nonneg _) (le_max_right Mg 0)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (le_max_right Mθ 0)
    · filter_upwards [hn₁_ae, hn₂_ae] with z hz₁ hz₂
      exact (((hg.tendsto (v z.1 z.2)).comp (hz₁.comp hn₂_mono.tendsto_atTop)).mul hz₂).const_mul
        (θ z.1)
  have hint_gv_vx : Integrable (fun z : ℝ × AddCircle L ↦
      θ z.1 * (g (v z.1 z.2) * vx z.1 z.2)) μI :=
    (integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont (u := fun t x ↦ g (v t x))
      (memLp_top_comp_continuous hg hv.memLp_top_val)
      (hv.toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).congr
      (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
  simp_rw [← integral_const_mul]
  rw [setIntegral_Ioo_integral_eq_prod hT₁T.le hint_gv_vx (fun t ht _ ↦ by simp [hθ_zero t ht]),
    tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (h_zero_n (m k)).symm)]

/-- Time-cutoff relative scalar flux identity for `f ∈ C^1(ℝ)`, `q₀ ∈ L^2` with `f ∘ q₀ ∈ L^1`,
and a bounded smooth-approximable test field `v`. -/
theorem time_cutoff_relative_scalar_flux_eq {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ} (hf
    : ContDiff ℝ 1 f) {q₀ : ℝ → AddCircle L → ℝ} (hq₀ : MemLp (Function.uncurry q₀) 2
    ((volume.restrict (Ioo 0 T)).prod volume)) (hfq₀ : Integrable (fun z : ℝ × AddCircle L ↦ f
    (q₀ z.1 z.2)) ((volume.restrict (Ioo 0 T)).prod volume)) {v vt vx : ℝ → AddCircle L → ℝ} {v₀
    : AddCircle L → ℝ} (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀) {θ : ℝ → ℝ} (hθ :
    IsNonnegTimeCutoff T θ) : (∫ t in Ioo 0 T, ∫ x : AddCircle L, ((θ t * (deriv f (v t x) * vx t
    x)) * q₀ t x - (θ t * vx t x) * f (q₀ t x))) - (∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, v t
    x * (deriv f (v t x) * vx t x))) = - ∫ t in Ioo 0 T, ∫ x : AddCircle L, θ t * vx t x * (f (q₀
    t x) - f (v t x) - deriv f (v t x) * (q₀ t x - v t x)) := by
  have := isFiniteMeasure_prod_slab L T
  obtain ⟨T₁, _, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hθ_cont : Continuous θ := hθ.contDiff.continuous
  have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩
  have hdfvx_top : MemLp (Function.uncurry fun t x ↦ deriv f (v t x) * vx t x) ⊤
    ((volume.restrict (Ioo 0 T)).prod volume) := ((memLp_top_comp_continuous (hf.continuous_deriv
    le_rfl) hv.memLp_top_val).mul hv.memLp_top_spaceDeriv).ae_eq (.of_forall fun _ ↦ rfl)
  have hi_1a := integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hdfvx_top (hq₀.integrable one_le_two)
  have hi_1b := integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hv.memLp_top_spaceDeriv hfq₀
  have hi_2 : Integrable (Function.uncurry fun t x ↦
      θ t * (v t x * (deriv f (v t x) * vx t x))) μI :=
    (integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont hdfvx_top
      (hv.toIsSmoothApproxTestField.memLp_val.integrable one_le_two)).congr
      (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
  have hi_3 : Integrable (Function.uncurry fun t x ↦ θ t * (f (v t x) * vx t x)) μI :=
    (integrable_cutoff_top_mul_l1 hT₁T.le hθ_cont (u := fun t x ↦ f (v t x))
      (memLp_top_comp_continuous hf.continuous hv.memLp_top_val)
      (hv.toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).congr
      (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
  let rem := fun t x ↦ θ t * vx t x * (f (q₀ t x) - f (v t x) - deriv f (v t x) * (q₀ t x - v t x))
  have hi_rem : Integrable (Function.uncurry rem) μI :=
    (((hi_1a.sub hi_1b).sub hi_2).add hi_3).neg.congr
      (.of_forall fun _ ↦ by dsimp [Function.uncurry, rem]; ring)
  have hfv_zero := hv.time_cutoff_comp_mul_spaceDeriv_eq_zero hT hf.continuous hθ
  simp_rw [← integral_const_mul] at hfv_zero ⊢
  rw [setIntegral_Ioo_integral_eq_prod hT₁T.le hi_3 (fun t ht _ ↦ by simp [hθ_zero t ht])]
    at hfv_zero
  rw [setIntegral_Ioo_integral_eq_prod hT₁T.le (show Integrable (Function.uncurry fun t x ↦
          (θ t * (deriv f (v t x) * vx t x)) * q₀ t x - (θ t * vx t x) * f (q₀ t x)) μI from
          hi_1a.sub hi_1b) (fun t ht _ ↦ by simp [hθ_zero t ht]),
      setIntegral_Ioo_integral_eq_prod hT₁T.le hi_2 (fun t ht _ ↦ by simp [hθ_zero t ht]),
      setIntegral_Ioo_integral_eq_prod hT₁T.le hi_rem (fun t ht _ ↦ by simp [rem, hθ_zero t ht])]
  let lhs := fun z : ℝ × AddCircle L ↦ (((θ z.1 * (deriv f (v z.1 z.2) * vx z.1 z.2) * q₀ z.1 z.2
    - θ z.1 * vx z.1 z.2 * f (q₀ z.1 z.2)) - θ z.1 * (v z.1 z.2 * (deriv f (v z.1 z.2) * vx z.1
    z.2))) + θ z.1 * (f (v z.1 z.2) * vx z.1 z.2))
  have hs2 := integral_sub (hi_1a.sub hi_1b) hi_2
  have ha3 := integral_add ((hi_1a.sub hi_1b).sub hi_2) hi_3
  have hn := integral_neg (μ := μI) lhs
  simp only [Pi.sub_apply, Function.uncurry, lhs] at hs2 ha3 hn hfv_zero
  have hcg : (∫ z, rem z.1 z.2 ∂μI) = ∫ z, -lhs z ∂μI :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp [rem, lhs]; ring)
  linarith

/-- Quadratic Taylor upper bound on the time-cutoff relative scalar flux pairing. -/
theorem time_cutoff_relative_scalar_flux_le {L T M B : ℝ} [Fact (0 < L)] (hT : 0 < T) (hM : 0 ≤
    M) (hB : 0 ≤ B) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q₀ : ℝ → AddCircle L → ℝ} (hq₀ : MemLp
    (Function.uncurry q₀) 2 ((volume.restrict (Ioo 0 T)).prod volume)) (hfq₀ : Integrable (fun z
    : ℝ × AddCircle L ↦ f (q₀ z.1 z.2)) ((volume.restrict (Ioo 0 T)).prod volume)) {v vt vx : ℝ →
    AddCircle L → ℝ} {v₀ : AddCircle L → ℝ} (hv : IsBoundedSmoothApproxTestField L T v vt vx v₀)
    (hvx_bdd : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume), |vx z.1 z.2| ≤
    B) (htaylor : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume), |f (q₀ z.1
    z.2) - f (v z.1 z.2) - deriv f (v z.1 z.2) * (q₀ z.1 z.2 - v z.1 z.2)| ≤ M * (q₀ z.1 z.2 - v
    z.1 z.2) ^ 2) {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) : (∫ t in Ioo 0 T, ∫ x : AddCircle L,
    ((θ t * (deriv f (v t x) * vx t x)) * q₀ t x - (θ t * vx t x) * f (q₀ t x))) - (∫ t in Ioo 0
    T, θ t * (∫ x : AddCircle L, v t x * (deriv f (v t x) * vx t x))) ≤ ∫ t in Ioo 0 T, θ t * (M
    * B * ∫ x : AddCircle L, (q₀ t x - v t x) ^ 2) := by
  rw [time_cutoff_relative_scalar_flux_eq hT hf hq₀ hfq₀ hv hθ]
  obtain ⟨T₁, _, hT₁T, hθ_zero⟩ := exists_cutoff_sub_horizon hT hθ
  let μI : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T₁)).prod volume
  have hsub := prod_restrict_Ioo_le (L := L) hT₁T.le
  let rem := fun t x ↦ θ t * vx t x * (f (q₀ t x) - f (v t x) - deriv f (v t x) * (q₀ t x - v t x))
  have hi_rhs : Integrable (Function.uncurry fun t x ↦ θ t * (M * B * (q₀ t x - v t x) ^ 2)) μI
    := integrable_prod_cutoff_mul hT₁T.le hθ.contDiff.continuous (((hq₀.sub
    hv.toIsSmoothApproxTestField.memLp_val).integrable_sq).const_mul (M * B))
  have hae_abs : ∀ᵐ z : ℝ × AddCircle L ∂μI,
      |rem z.1 z.2| ≤ θ z.1 * (M * B * (q₀ z.1 z.2 - v z.1 z.2) ^ 2) := by
    filter_upwards [ae_mono hsub hvx_bdd, ae_mono hsub htaylor] with z hvxz htz
    dsimp only [rem]; rw [abs_mul, abs_mul, abs_of_nonneg (hθ.nonneg z.1), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hvxz htz (abs_nonneg _) hB) (hθ.nonneg
      z.1)).trans_eq (by ring)
  have hq_m := (hq₀.mono_measure hsub).aestronglyMeasurable
  have hv_m := (hv.toIsSmoothApproxTestField.memLp_val.mono_measure hsub).aestronglyMeasurable
  have hm_rem : AEStronglyMeasurable (Function.uncurry rem) μI := (((hθ.contDiff.continuous.comp
    continuous_fst).aestronglyMeasurable.mul
    (hv.toIsSmoothApproxTestField.memLp_spaceDeriv.mono_measure hsub).aestronglyMeasurable).mul
    (((hf.continuous.comp_aestronglyMeasurable hq_m).sub (hf.continuous.comp_aestronglyMeasurable
    hv_m)).sub (((hf.continuous_deriv le_rfl).comp_aestronglyMeasurable hv_m).mul (hq_m.sub
    hv_m))))
  have hi_rem : Integrable (Function.uncurry rem) μI :=
    hi_rhs.mono hm_rem (hae_abs.mono fun z hz ↦ by
      dsimp only [Function.uncurry]; rwa [Real.norm_eq_abs, Real.norm_of_nonneg
        (mul_nonneg (hθ.nonneg z.1) (mul_nonneg (mul_nonneg hM hB) (sq_nonneg _)))])
  rw [setIntegral_Ioo_integral_eq_prod hT₁T.le hi_rem (fun t ht _ ↦ by simp [rem, hθ_zero t ht]),
    ← integral_neg]; simp_rw [← integral_const_mul]
  rw [setIntegral_Ioo_integral_eq_prod hT₁T.le hi_rhs (fun t ht _ ↦ by simp [hθ_zero t ht])]
  exact integral_mono_ae hi_rem.neg hi_rhs (hae_abs.mono fun _ hz ↦ (neg_le_abs _).trans hz)

end Papers.arxiv_2508_04112
end
