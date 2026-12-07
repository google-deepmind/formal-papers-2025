module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingliang Du, Hua Wang, "Homogeneous
   fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces",
   arXiv:2510.00426v1, https://arxiv.org/abs/2510.00426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

/-!
# Function Spaces, Weight Classes, Dini Smoothness, and Homogeneous Fractional Integrals

Foundational definitions, function-space seminorms, weight classes, sphere-rotation smoothness
moduli, and preliminary remarks for homogeneous fractional integral operators on $\mathbb{R}^n$.

## Main declarations

* `sphereMeasure`, `weightMeasure`: $\mathbb{S}^{n-1}$ surface measure and $\omega(x)\,dx$.
* `IsWeight`, `weightedLpSeminorm`, `MemWeightedLp`, `weightedBMOSeminorm`, `MemWeightedBMO`:
  weights, $L^p(\omega)$, and $\mathrm{BMO}_\omega$.
* `muckenhouptApConst`, `IsApWeight`, `muckenhouptWheedenConst`, `IsMuckenhouptWheeden`,
  `muckenhouptWheedenInftyConst`, `IsMuckenhouptWheedenInfty`: $A_p$, $A(p, q)$, and $A(p, \infty)$.
* `weightedMorreySeminorm`, `MemWeightedMorrey`, `campanatoRespectWeightSeminorm`,
  `MemCampanatoRespectWeight`, `weightedCampanatoSeminorm`, `MemWeightedCampanato`:
  $\mathcal{M}^{p,\kappa}(\omega, \nu)$, $\mathcal{C}^{\gamma,\ell}_\omega$, and
  $\mathcal{C}^{\gamma,\ell}(\nu)$ (and $\mathrm{BMO}$ coincidences at $\gamma = 0$, $\ell = 1$).
* `IsHomogeneousDegZero`, `rotationDist`, `rotationModulus`, `SatisfiesLsBetaDini`,
  `SatisfiesLsDini`, `homogFracIntegral`, `modifiedHomogFracIntegral`: homogeneous kernels,
  $\omega_s(\delta)$, $\mathfrak{D}_{s;\beta}$, $T_{\Omega,\alpha}$, and
  $\widetilde{T}_{\Omega,\alpha}$.

## Source correspondence

* Section 1 (`Yang2.tex:61--196`): sphere/weighted measures, weights, $L^p(\omega)$,
  $\mathrm{BMO}$/$\mathrm{BMO}_\omega$ (Def. 1.1), $A_p$ (Def. 1.2), $A(p, q)$/$A(p, \infty)$
  (Def. 1.3), $\mathcal{M}^{p,\kappa}(\omega, \nu)$, $\mathcal{C}^{\gamma,\ell}_\omega$ (Def. 1.4),
  and $\mathcal{C}^{\gamma,\ell}(\nu)$ (Def. 1.5).
* Section 2 (`Yang2.tex:197--262`): $\mathfrak{D}_{s;\beta}$, $\mathfrak{D}_s$ (Def. 2.1,
  Remark 2.2), exponent remarks (Remarks 2.4, 2.6), $T_{\Omega,\alpha}$, and
  $\widetilde{T}_{\Omega,\alpha}$.

## Formalization Notes

* `Yang2.tex:151` and Defs. 1.4--1.5 (`Yang2.tex:174--190`) state global $L^1(\mathbb{R}^n)$
  integrability instead of $L^1_{\mathrm{loc}}(\mathbb{R}^n)$ (see `Examples.lean`
  `not_integrable_one_add_norm_inv`, `counterexample_homogFracIntegral_ball_not_integrable`, and
  `README.md#formalization-notes` Item 1); `MemWeightedMorrey`, `MemCampanatoRespectWeight`, and
  `MemWeightedCampanato` require `LocallyIntegrable · volume`.
* `sphereMeasure n` (`Yang2.tex:62`) uses unnormalized $(n - 1)$-dimensional Hausdorff measure on
  $\mathbb{S}^{n-1}$ (matching polar coordinates in `Yang2.tex:287--288`); `rotationModulus ⊤`
  (`Yang2.tex:219`) uses `eLpNorm _ ⊤ (sphereMeasure n)` (essential supremum); and `n ≥ 1`
  generalizes `n ≥ 2` (`Yang2.tex:62`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_00426

/-! ### 1. Ambient Surface and Weighted Measures -/

/-- Unnormalized $(n - 1)$-dimensional Euclidean Hausdorff surface measure restricted to
$\mathbb{S}^{n-1}$ (total mass $|\mathbb{S}^{n-1}|$, matching `Yang2.tex:287--288` and
equivalent to probability-normalized sphere measure up to the constant $|\mathbb{S}^{n-1}|$). -/
@[expose] noncomputable def sphereMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)

/-- Definitional unfolding of `sphereMeasure`. -/
theorem sphereMeasure_def (n : ℕ) :
    sphereMeasure n =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1) := rfl

/-- The surface measure `sphereMeasure n` on $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ is finite. -/
instance isFiniteMeasure_sphereMeasure (n : ℕ) : IsFiniteMeasure (sphereMeasure n) where
  measure_univ_lt_top := by
    rw [sphereMeasure_def, Measure.restrict_apply_univ]
    have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at h; rw [h]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top

/-- For $n \ge 1$, the total mass of `sphereMeasure n` is strictly positive. -/
theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereMeasure n Set.univ := by
  rw [sphereMeasure_def, Measure.restrict_apply_univ]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at h; rw [h]
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by omega))
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'

/-- Every linear isometric equivalence of $\mathbb{R}^n$ preserves `sphereMeasure n`. -/
theorem measurePreserving_sphereMeasure {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving ρ (sphereMeasure n) (sphereMeasure n) := by
  refine ⟨ρ.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply ρ.continuous.measurable hs, sphereMeasure_def, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.preimage ρ.continuous.measurable)]
  have hpre : ρ ⁻¹' s ∩ Metric.sphere 0 1 = ρ.symm '' (s ∩ Metric.sphere 0 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_sphere_zero_iff_norm, ρ.norm_map,
      ρ.symm.image_eq_preimage_symm, LinearIsometryEquiv.symm_symm]
  rw [hpre, ρ.symm.isometry.euclideanHausdorffMeasure_image]

/-- The weighted measure $\omega(x)\,dx$ on $\mathbb{R}^n$ with density `ω`. -/
@[expose] noncomputable def weightMeasure {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ω x))

/-- Definitional unfolding of `weightMeasure`. -/
theorem weightMeasure_def {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightMeasure ω = volume.withDensity (fun x ↦ ENNReal.ofReal (ω x)) := rfl

@[simp]
theorem weightMeasure_apply {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) :
    weightMeasure ω E = ∫⁻ x in E, ENNReal.ofReal (ω x) ∂volume :=
  withDensity_apply _ hE

@[simp]
theorem weightMeasure_const_one {n : ℕ} :
    weightMeasure (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) = volume := by
  simp [weightMeasure_def]

/-! ### 2. Weights, Weighted $L^p(\omega)$, and Weighted $\mathrm{BMO}_\omega$ -/

private lemma ball_setLIntegral_pos_of_ae_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf_meas : AEMeasurable f volume) (hf_pos : ∀ᵐ x ∂volume, 0 < f x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < ∫⁻ x in Metric.ball x₀ r, f x ∂volume := by
  rw [pos_iff_ne_zero]; intro hzero
  have hae0 := (lintegral_eq_zero_iff' hf_meas.restrict).mp hzero
  have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (measure_ball_pos volume x₀ hr).ne'
  have : NeBot (ae (volume.restrict (Metric.ball x₀ r))) := ae_neBot.mpr hne
  obtain ⟨x, hx0, hxpos⟩ := (hae0.and (ae_restrict_of_ae hf_pos)).exists
  exact hxpos.ne' hx0

private lemma ball_laverage_pos_of_ae_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf_meas : AEMeasurable f volume) (hf_pos : ∀ᵐ x ∂volume, 0 < f x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < ⨍⁻ x in Metric.ball x₀ r, f x ∂volume := by
  rw [setLAverage_eq]
  exact ENNReal.div_pos (ball_setLIntegral_pos_of_ae_pos hf_meas hf_pos x₀ hr).ne'
    measure_ball_lt_top.ne

private lemma ball_laverage_rpow_neg_rpow_pos {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω_meas : AEMeasurable ω volume) (hω_pos : ∀ᵐ x ∂volume, 0 < ω x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (q s : ℝ) (hs : 0 < s) :
    0 < (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-q) ∂volume) ^ s := by
  have havg_pos : 0 < ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-q) ∂volume := by
    refine ball_laverage_pos_of_ae_pos (hω_meas.ennreal_ofReal.pow_const _) ?_ x₀ hr
    filter_upwards [hω_pos] with x hx
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hx) ENNReal.ofReal_ne_top
  by_cases havg_top : ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-q) ∂volume = ∞
  · rw [havg_top, ENNReal.top_rpow_of_pos hs]; exact ENNReal.zero_lt_top
  · exact ENNReal.rpow_pos havg_pos havg_top

/-- A weight on $\mathbb{R}^n$ is a nonnegative, locally integrable function that is strictly
positive almost everywhere with respect to Lebesgue measure. -/
@[expose] def IsWeight {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, 0 ≤ ω x) ∧ LocallyIntegrable ω volume ∧ ∀ᵐ x ∂volume, 0 < ω x

/-- Definitional unfolding of `IsWeight`. -/
theorem isWeight_def {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeight ω = ((∀ x, 0 ≤ ω x) ∧ LocallyIntegrable ω volume ∧ ∀ᵐ x ∂volume, 0 < ω x) := rfl

@[simp, grind =]
theorem isWeight_iff {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeight ω ↔ (∀ x, 0 ≤ ω x) ∧ LocallyIntegrable ω volume ∧ ∀ᵐ x ∂volume, 0 < ω x := Iff.rfl

/-- Pointwise nonnegativity of a weight. -/
theorem IsWeight.nonneg {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ω x := hω.1 x

/-- Local integrability of a weight with respect to Lebesgue measure. -/
theorem IsWeight.locallyIntegrable {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω) :
    LocallyIntegrable ω volume := hω.2.1

/-- Almost-everywhere strict positivity of a weight with respect to Lebesgue measure. -/
theorem IsWeight.ae_pos {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω) :
    ∀ᵐ x ∂volume, 0 < ω x := hω.2.2

/-- Almost-everywhere measurability of a weight with respect to Lebesgue measure. -/
theorem IsWeight.aemeasurable {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω) :
    AEMeasurable ω volume := hω.locallyIntegrable.aestronglyMeasurable.aemeasurable

/-- Every positive constant defines a weight on $\mathbb{R}^n$. -/
theorem isWeight_const {n : ℕ} {c : ℝ} (hc : 0 < c) :
    IsWeight (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  ⟨fun _ ↦ hc.le, locallyIntegrable_const c, .of_forall fun _ ↦ hc⟩

/-- Any weight on $\mathbb{R}^n$ ($n \ge 1$) assigns positive measure to positive-radius balls. -/
theorem weightMeasure_ball_pos {n : ℕ} (hn : 1 ≤ n) {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω : IsWeight ω) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < weightMeasure ω (Metric.ball x₀ r) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [weightMeasure_apply ω measurableSet_ball]
  refine ball_setLIntegral_pos_of_ae_pos hω.aemeasurable.ennreal_ofReal ?_ x₀ hr
  filter_upwards [hω.ae_pos] with x hx using ENNReal.ofReal_pos.mpr hx

/-- Every weight assigns finite measure to every open ball in $\mathbb{R}^n$. -/
theorem weightMeasure_ball_lt_top {n : ℕ} {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω : IsWeight ω) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    weightMeasure ω (Metric.ball x₀ r) < ∞ := by
  rw [weightMeasure_apply ω measurableSet_ball]
  have hint : IntegrableOn ω (Metric.ball x₀ r) volume :=
    (hω.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  refine (lintegral_mono fun x ↦ ?_).trans_lt hint.2
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- The weighted $L^p(\omega)$ seminorm $\|f\|_{L^p(\omega)}$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def weightedLpSeminorm {n : ℕ} (p : ℝ)
    (ω f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  eLpNorm f (ENNReal.ofReal p) (weightMeasure ω)

/-- Definitional unfolding of `weightedLpSeminorm`. -/
theorem weightedLpSeminorm_def {n : ℕ} (p : ℝ) (ω f : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedLpSeminorm p ω f = eLpNorm f (ENNReal.ofReal p) (weightMeasure ω) := rfl

/-- Membership in the weighted Lebesgue space $L^p(\omega)$ on $\mathbb{R}^n$. -/
@[expose] def MemWeightedLp {n : ℕ} (p : ℝ) (ω f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp f (ENNReal.ofReal p) (weightMeasure ω)

/-- Definitional unfolding of `MemWeightedLp`. -/
theorem memWeightedLp_def {n : ℕ} (p : ℝ) (ω f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedLp p ω f = MemLp f (ENNReal.ofReal p) (weightMeasure ω) := rfl

@[simp, grind =]
theorem memWeightedLp_iff {n : ℕ} {p : ℝ} {ω f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWeightedLp p ω f ↔ MemLp f (ENNReal.ofReal p) (weightMeasure ω) := Iff.rfl

/-- Integral representation of `weightedLpSeminorm` for $1 \le p < \infty$. -/
theorem weightedLpSeminorm_eq_lintegral_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : AEMeasurable ω volume)
    (hf : AEStronglyMeasurable f (weightMeasure ω)) :
    weightedLpSeminorm p ω f =
      (∫⁻ x, ‖f x‖ₑ ^ p * ENNReal.ofReal (ω x) ∂volume) ^ (1 / p) := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  rw [weightedLpSeminorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le, weightMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀' hω.ennreal_ofReal (hf.eNorm.pow_const p)]
  congr 1; exact lintegral_congr fun x ↦ by simp [Pi.mul_apply, mul_comm]

@[simp]
theorem weightedLpSeminorm_const_one {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedLpSeminorm p (fun _ ↦ (1 : ℝ)) f = eLpNorm f (ENNReal.ofReal p) volume := by
  rw [weightedLpSeminorm_def, weightMeasure_const_one]

/-- On $\omega \equiv 1$, `MemWeightedLp p` coincides with unweighted `MemLp`. -/
theorem memWeightedLp_const_one {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedLp p (fun _ ↦ (1 : ℝ)) f ↔ MemLp f (ENNReal.ofReal p) volume := by
  rw [memWeightedLp_iff, weightMeasure_const_one]

/-- The weighted $\mathrm{BMO}_\omega$ seminorm on $\mathbb{R}^n$. -/
@[expose] noncomputable def weightedBMOSeminorm {n : ℕ} (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) *
      ⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ∂volume

/-- Definitional unfolding of `weightedBMOSeminorm`. -/
theorem weightedBMOSeminorm_def {n : ℕ} (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedBMOSeminorm ω h =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) *
          ⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ∂volume := rfl

/-- Membership in the weighted bounded mean oscillation space $\mathrm{BMO}_\omega$. -/
@[expose] def MemWeightedBMO {n : ℕ} (ω h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable h volume ∧ weightedBMOSeminorm ω h < ∞

/-- Definitional unfolding of `MemWeightedBMO`. -/
theorem memWeightedBMO_def {n : ℕ} (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedBMO ω h = (LocallyIntegrable h volume ∧ weightedBMOSeminorm ω h < ∞) := rfl

@[simp, grind =]
theorem memWeightedBMO_iff {n : ℕ} {ω h : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWeightedBMO ω h ↔ LocallyIntegrable h volume ∧ weightedBMOSeminorm ω h < ∞ := Iff.rfl

/-- Universal ball-oscillation bound characterization of `weightedBMOSeminorm`. -/
theorem weightedBMOSeminorm_le_iff {n : ℕ} {ω h : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ≥0∞} :
    weightedBMOSeminorm ω h ≤ C ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) *
          (⨍⁻ x in Metric.ball x₀ r,
            ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ∂volume) ≤ C := by
  simp only [weightedBMOSeminorm_def, iSup_le_iff]

@[simp]
theorem weightedBMOSeminorm_const {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    weightedBMOSeminorm ω (fun _ ↦ c) = 0 := by
  refine nonpos_iff_eq_zero.mp (weightedBMOSeminorm_le_iff.mpr fun x₀ {r} _ ↦ ?_)
  have hle := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm
    (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) volume x₀ r
  rw [TauCeti.bmoSeminorm_const, nonpos_iff_eq_zero] at hle; rw [hle, mul_zero]

/-- Adding a constant to an a.e. strongly measurable function preserves `weightedBMOSeminorm`. -/
theorem weightedBMOSeminorm_add_const {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : AEStronglyMeasurable h volume) (c : ℝ) :
    weightedBMOSeminorm ω (fun x ↦ h x + c) = weightedBMOSeminorm ω h := by
  simp only [weightedBMOSeminorm_def,
    fun x₀ r ↦ TauCeti.setLAverage_enorm_add_const_sub (s := Metric.ball x₀ r) hh.restrict c]

@[simp]
theorem weightedBMOSeminorm_const_one {n : ℕ} (hn : 1 ≤ n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedBMOSeminorm (fun _ ↦ (1 : ℝ)) h = TauCeti.bmoSeminorm h volume := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  refine le_antisymm (weightedBMOSeminorm_le_iff.mpr fun x₀ {r} hr ↦ ?_)
    (TauCeti.bmoSeminorm_le fun x₀ r ↦ ?_)
  · have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
      Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hr).ne'
    simp only [ENNReal.ofReal_one, essSup_const _ hne, one_mul]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm h volume x₀ r
  · rcases le_or_gt r 0 with hr | hr
    · simp [Metric.ball_eq_empty.mpr hr]
    · have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
        Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hr).ne'
      have hterm :
          ⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ∂volume =
            essSup (fun _ : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (1 : ℝ))
              (volume.restrict (Metric.ball x₀ r)) *
              ⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ∂volume := by
        simp [essSup_const _ hne]
      rw [hterm, weightedBMOSeminorm_def]
      exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- On $\omega \equiv 1$ ($n \ge 1$), `MemWeightedBMO` coincides with `TauCeti.MemBMO`. -/
theorem memWeightedBMO_const_one {n : ℕ} (hn : 1 ≤ n) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedBMO (fun _ ↦ (1 : ℝ)) h ↔ TauCeti.MemBMO h volume := by
  rw [memWeightedBMO_iff, TauCeti.memBMO_iff, weightedBMOSeminorm_const_one hn]

/-! ### 3. Weight Classes $A_p$, $A(p, q)$, and $A(p, \infty)$ -/

/-- The Muckenhoupt $A_p$ characteristic $[\omega]_{A_p}$ ($1 \le p < \infty$) on $\mathbb{R}^n$. -/
@[expose] noncomputable def muckenhouptApConst {n : ℕ} (p : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  if p = 1 then
    sInf { C : ℝ≥0∞ | ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) ≤
        C * essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) }
  else
    MeasureTheory.muckenhouptConst volume p (fun x ↦ ENNReal.ofReal (ω x))

/-- Definitional unfolding of `muckenhouptApConst`. -/
theorem muckenhouptApConst_def {n : ℕ} (p : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptApConst p ω =
      if p = 1 then
        sInf { C : ℝ≥0∞ | ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) ≤
            C * essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) }
      else
        MeasureTheory.muckenhouptConst volume p (fun x ↦ ENNReal.ofReal (ω x)) := rfl

/-- Membership in the Muckenhoupt weight class $A_p$ on $\mathbb{R}^n$. -/
@[expose] def IsApWeight {n : ℕ} (p : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsWeight ω ∧ muckenhouptApConst p ω < ∞

/-- Definitional unfolding of `IsApWeight`. -/
theorem isApWeight_def {n : ℕ} (p : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsApWeight p ω = (IsWeight ω ∧ muckenhouptApConst p ω < ∞) := rfl

@[simp, grind =]
theorem isApWeight_iff {n : ℕ} {p : ℝ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsApWeight p ω ↔ IsWeight ω ∧ muckenhouptApConst p ω < ∞ := Iff.rfl

/-- Formula for the Muckenhoupt $A_1$ characteristic `muckenhouptApConst 1 ω`. -/
theorem muckenhouptApConst_one {n : ℕ} (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptApConst 1 ω =
      sInf { C : ℝ≥0∞ | ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) ≤
          C * essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) } := by
  simp [muckenhouptApConst_def]

/-- Formula for `muckenhouptApConst p ω` when `p ≠ 1`. -/
theorem muckenhouptApConst_of_ne_one {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptApConst p ω =
      MeasureTheory.muckenhouptConst volume p (fun x ↦ ENNReal.ofReal (ω x)) := by
  simp [muckenhouptApConst_def, hp]

/-- Conjugate-exponent representation of `muckenhouptApConst p ω` for $1 < p < \infty$. -/
theorem muckenhouptApConst_eq_iSup_conjExponent {n : ℕ} {p : ℝ} (hp : 1 < p)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptApConst p ω =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) *
          (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (1 - p.conjExponent) ∂volume) ^
            (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : -(1 / (p - 1)) = 1 - p.conjExponent := by
    rw [Real.conjExponent]; field_simp [hp1.ne']; ring
  rw [muckenhouptApConst_of_ne_one hp.ne', MeasureTheory.muckenhouptConst_def]
  simp_rw [hexp]

/-- Attainment of the $A_1$ ball inequality at `muckenhouptApConst 1 ω`. -/
theorem setLAverage_le_muckenhouptApConst_one_mul_essInf {n : ℕ} (hn : 1 ≤ n)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsApWeight 1 ω)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) ≤
      muckenhouptApConst 1 ω *
        essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let S : Set ℝ≥0∞ := { C : ℝ≥0∞ | ∀ (y₀ : EuclideanSpace ℝ (Fin n)) {s : ℝ}, 0 < s →
    (⨍⁻ x in Metric.ball y₀ s, ENNReal.ofReal (ω x) ∂volume) ≤
      C * essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball y₀ s)) }
  have hS_eq : muckenhouptApConst 1 ω = sInf S := muckenhouptApConst_one ω
  have hfin : muckenhouptApConst 1 ω ≠ ∞ := hω.2.ne
  have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
    Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hr).ne'
  have hI_fin : essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) ≠ ∞ := by
    intro htop
    have hae := ae_essInf_le (μ := volume.restrict (Metric.ball x₀ r))
      (f := fun x ↦ ENNReal.ofReal (ω x))
    rw [htop] at hae
    have : NeBot (ae (volume.restrict (Metric.ball x₀ r))) := ae_neBot.mpr hne
    obtain ⟨_, hx⟩ := hae.exists
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)
  have hseq : ∀ k : ℕ, ∃ C ∈ S, C ≤ muckenhouptApConst 1 ω + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦ by
    have hlt : sInf S < muckenhouptApConst 1 ω + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← hS_eq]
      exact ENNReal.lt_add_right hfin (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (k + 1)))
    obtain ⟨C, hCS, hClt⟩ := sInf_lt_iff.mp hlt
    exact ⟨C, hCS, hClt.le⟩
  choose C hCS hCle using hseq
  have htend0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have htendC : Tendsto (fun k : ℕ ↦ muckenhouptApConst 1 ω + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 (muckenhouptApConst 1 ω)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htend0
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.Tendsto.mul_const htendC (.inr hI_fin))
    fun k ↦ (hCS k x₀ hr).trans (mul_le_mul_left (hCle k) _)

/-- Bridge from `IsApWeight p ω` ($1 < p$) to `MeasureTheory.IsMuckenhouptWeight`. -/
theorem IsApWeight.isMuckenhouptWeight {n : ℕ} {p : ℝ} (hp : 1 < p)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsApWeight p ω) :
    MeasureTheory.IsMuckenhouptWeight volume p (fun x ↦ ENNReal.ofReal (ω x)) := by
  refine ⟨hω.1.aemeasurable.ennreal_ofReal, ?_, ?_⟩
  · filter_upwards [hω.1.ae_pos] with x hx
    exact ⟨ENNReal.ofReal_pos.mpr hx, ENNReal.ofReal_lt_top⟩
  · have h := hω.2; rwa [muckenhouptApConst_of_ne_one hp.ne'] at h

private lemma locallyIntegrable_of_ball_lintegral_lt_top {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_meas : AEMeasurable g volume)
    (hball : ∀ r : ℝ, 0 < r →
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ENNReal.ofReal (g x) ∂volume < ∞) :
    LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hRsub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  refine IntegrableOn.mono_set ⟨hg_meas.aestronglyMeasurable.restrict, ?_⟩
    (hRsub.trans (Metric.ball_subset_ball (le_max_left R 1)))
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_mono fun x ↦ by rw [Real.eNorm_eq_ofReal (hg_nonneg x)]).trans_lt
    (hball (max R 1) (lt_max_of_lt_right zero_lt_one))

/-- Nonnegative a.e.-measurable a.e.-positive functions on $\mathbb{R}^n$ ($n \ge 1$) with finite
Muckenhoupt $A_p$ characteristic ($1 \le p$) are locally integrable and belong to `IsApWeight`. -/
theorem isApWeight_of_muckenhouptApConst_lt_top {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω_nonneg : ∀ x, 0 ≤ ω x)
    (hω_meas : AEMeasurable ω volume) (hω_pos : ∀ᵐ x ∂volume, 0 < ω x)
    (hconst : muckenhouptApConst p ω < ∞) :
    IsApWeight p ω := by
  let x₀ : EuclideanSpace ℝ (Fin n) := 0
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨⟨hω_nonneg, ?_, hω_pos⟩, hconst⟩
  refine locallyIntegrable_of_ball_lintegral_lt_top hω_nonneg hω_meas fun r hr ↦ ?_
  rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne]
  refine ENNReal.mul_lt_top measure_ball_lt_top ?_
  rcases hp.eq_or_lt with rfl | hp1
  · rw [muckenhouptApConst_one] at hconst
    obtain ⟨C, hCS, hClt⟩ := sInf_lt_iff.mp hconst
    have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
      Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hr).ne'
    have hI_lt :
        essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) < ∞ := by
      by_contra hge; rw [not_lt, top_le_iff] at hge
      have hae := ae_essInf_le (μ := volume.restrict (Metric.ball x₀ r))
        (f := fun x ↦ ENNReal.ofReal (ω x))
      rw [hge] at hae
      have : NeBot (ae (volume.restrict (Metric.ball x₀ r))) := ae_neBot.mpr hne
      obtain ⟨_, hx⟩ := hae.exists
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)
    exact (hCS x₀ hr).trans_lt (ENNReal.mul_lt_top hClt hI_lt)
  · rw [muckenhouptApConst_of_ne_one hp1.ne'] at hconst
    have hprod := (MeasureTheory.mul_rpow_setLAverage_le_muckenhouptConst volume p
      (fun x ↦ ENNReal.ofReal (ω x)) x₀ hr).trans_lt hconst
    have hdual_pos := ball_laverage_rpow_neg_rpow_pos hω_meas hω_pos x₀ hr (1 / (p - 1)) (p - 1)
      (sub_pos.mpr hp1)
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_mul hdual_pos.ne'] at hprod; exact lt_irrefl ∞ hprod

/-- The Muckenhoupt--Wheeden $A(p, q)$ characteristic of $\omega$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def muckenhouptWheedenConst {n : ℕ} (p q : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  if p = 1 then
    ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
      (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
        essSup (fun x ↦ (ENNReal.ofReal (ω x))⁻¹) (volume.restrict (Metric.ball x₀ r))
  else
    ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
      (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
          (1 / p.conjExponent)

/-- Definitional unfolding of `muckenhouptWheedenConst`. -/
theorem muckenhouptWheedenConst_def {n : ℕ} (p q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptWheedenConst p q ω =
      if p = 1 then
        ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
          (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
            essSup (fun x ↦ (ENNReal.ofReal (ω x))⁻¹) (volume.restrict (Metric.ball x₀ r))
      else
        ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
          (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
            (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
              (1 / p.conjExponent) := rfl

/-- Membership in the Muckenhoupt--Wheeden weight class $A(p, q)$ on $\mathbb{R}^n$. -/
@[expose] def IsMuckenhouptWheeden {n : ℕ} (p q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsWeight ω ∧ muckenhouptWheedenConst p q ω < ∞

/-- Definitional unfolding of `IsMuckenhouptWheeden`. -/
theorem isMuckenhouptWheeden_def {n : ℕ} (p q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMuckenhouptWheeden p q ω = (IsWeight ω ∧ muckenhouptWheedenConst p q ω < ∞) := rfl

@[simp, grind =]
theorem isMuckenhouptWheeden_iff {n : ℕ} {p q : ℝ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMuckenhouptWheeden p q ω ↔ IsWeight ω ∧ muckenhouptWheedenConst p q ω < ∞ := Iff.rfl

/-- Formula for `muckenhouptWheedenConst 1 q ω`. -/
theorem muckenhouptWheedenConst_one {n : ℕ} (q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptWheedenConst 1 q ω =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
          essSup (fun x ↦ (ENNReal.ofReal (ω x))⁻¹) (volume.restrict (Metric.ball x₀ r)) := by
  simp [muckenhouptWheedenConst_def]

/-- Formula for `muckenhouptWheedenConst p q ω` when `p ≠ 1`. -/
theorem muckenhouptWheedenConst_of_ne_one {n : ℕ} {p : ℝ} (hp : p ≠ 1) (q : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptWheedenConst p q ω =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
          (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
            (1 / p.conjExponent) := by
  simp [muckenhouptWheedenConst_def, hp]

/-- Ball-product bound for `muckenhouptWheedenConst 1 q ω`. -/
theorem mul_essSup_inv_le_muckenhouptWheedenConst_one {n : ℕ} (q : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
        essSup (fun x ↦ (ENNReal.ofReal (ω x))⁻¹) (volume.restrict (Metric.ball x₀ r)) ≤
      muckenhouptWheedenConst 1 q ω := by
  rw [muckenhouptWheedenConst_one]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- Ball-product bound for `muckenhouptWheedenConst p q ω` when `p ≠ 1`. -/
theorem mul_rpow_setLAverage_le_muckenhouptWheedenConst_of_ne_one {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    (q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) *
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
          (1 / p.conjExponent) ≤
      muckenhouptWheedenConst p q ω := by
  rw [muckenhouptWheedenConst_of_ne_one hp]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- If $1 \le n$, $1 \le p$, $1 < q$, and $\omega$ is nonnegative, a.e.-measurable, and
a.e.-positive with `muckenhouptWheedenConst p q ω < ∞`, then $\omega$ and $\omega^q$ are weights. -/
theorem isWeight_and_rpow_of_muckenhouptWheedenConst_lt_top {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q) {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω_nonneg : ∀ x, 0 ≤ ω x) (hω_meas : AEMeasurable ω volume)
    (hω_pos : ∀ᵐ x ∂volume, 0 < ω x) (hconst : muckenhouptWheedenConst p q ω < ∞) :
    IsWeight ω ∧ IsWeight (fun x ↦ ω x ^ q) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := 0
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hωq_lt_top : ∀ r : ℝ, 0 < r →
      ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x ^ q) ∂volume < ∞ := fun r hr ↦ by
    have hcongr : ∀ x, ENNReal.ofReal (ω x ^ q) = ENNReal.ofReal (ω x) ^ q := fun x ↦
      (ENNReal.ofReal_rpow_of_nonneg (hω_nonneg x) hq0.le).symm
    simp_rw [hcongr]; rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne]
    refine ENNReal.mul_lt_top measure_ball_lt_top ?_
    have hrpow_lt : (⨍⁻ x in Metric.ball x₀ r,
        ENNReal.ofReal (ω x) ^ q ∂volume) ^ (1 / q) < ∞ := by
      rcases hp.eq_or_lt with rfl | hp1
      · have hprod := (mul_essSup_inv_le_muckenhouptWheedenConst_one q ω x₀ hr).trans_lt hconst
        have hess_pos : 0 < essSup (fun x ↦ (ENNReal.ofReal (ω x))⁻¹)
            (volume.restrict (Metric.ball x₀ r)) := by
          rw [pos_iff_ne_zero, Ne, ENNReal.essSup_eq_zero_iff]; intro hzero
          have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
            Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hr).ne'
          have : NeBot (ae (volume.restrict (Metric.ball x₀ r))) := ae_neBot.mpr hne
          obtain ⟨_, hx⟩ := hzero.exists
          exact (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hx
        by_contra hge; rw [not_lt, top_le_iff] at hge
        rw [hge, ENNReal.top_mul hess_pos.ne'] at hprod; exact lt_irrefl ∞ hprod
      · have hprod := (mul_rpow_setLAverage_le_muckenhouptWheedenConst_of_ne_one hp1.ne' q ω x₀
          hr).trans_lt hconst
        have hp' : 0 < p.conjExponent :=
          (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl |>.symm.pos
        have hdual_pos := ball_laverage_rpow_neg_rpow_pos hω_meas hω_pos x₀ hr
          p.conjExponent (1 / p.conjExponent) (one_div_pos.mpr hp')
        by_contra hge; rw [not_lt, top_le_iff] at hge
        rw [hge, ENNReal.top_mul hdual_pos.ne'] at hprod; exact lt_irrefl ∞ hprod
    have hq_pow := ENNReal.rpow_lt_top_of_nonneg hq0.le hrpow_lt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hq_pow
  have hloc_q : LocallyIntegrable (fun x ↦ ω x ^ q) volume :=
    locallyIntegrable_of_ball_lintegral_lt_top
      (fun x ↦ Real.rpow_nonneg (hω_nonneg x) q) (hω_meas.pow_const q) hωq_lt_top
  have hloc_ω : LocallyIntegrable ω volume := by
    refine locallyIntegrable_of_ball_lintegral_lt_top hω_nonneg hω_meas fun r hr ↦ ?_
    have hbound : ∀ x, ENNReal.ofReal (ω x) ≤ 1 + ENNReal.ofReal (ω x ^ q) := fun x ↦ by
      rcases le_or_gt (ω x) 1 with hx | hx
      · exact (ENNReal.ofReal_le_one.mpr hx).trans le_self_add
      · exact (ENNReal.ofReal_le_ofReal
          ((Real.rpow_le_rpow_of_exponent_le hx.le hq.le).trans_eq'
            (Real.rpow_one _))).trans le_add_self
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, hωq_lt_top r hr⟩
  refine ⟨⟨hω_nonneg, hloc_ω, hω_pos⟩,
    ⟨fun x ↦ Real.rpow_nonneg (hω_nonneg x) q, hloc_q, ?_⟩⟩
  filter_upwards [hω_pos] with x hx using Real.rpow_pos_of_pos hx q

/-- The Muckenhoupt--Wheeden $A(p, \infty)$ characteristic of $\omega$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def muckenhouptWheedenInftyConst {n : ℕ} (p : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) *
      (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
        (1 / p.conjExponent)

/-- Definitional unfolding of `muckenhouptWheedenInftyConst`. -/
theorem muckenhouptWheedenInftyConst_def {n : ℕ} (p : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    muckenhouptWheedenInftyConst p ω =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) *
          (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
            (1 / p.conjExponent) := rfl

/-- Membership in the Muckenhoupt--Wheeden weight class $A(p, \infty)$ on $\mathbb{R}^n$. -/
@[expose] def IsMuckenhouptWheedenInfty {n : ℕ} (p : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsWeight ω ∧ muckenhouptWheedenInftyConst p ω < ∞

/-- Definitional unfolding of `IsMuckenhouptWheedenInfty`. -/
theorem isMuckenhouptWheedenInfty_def {n : ℕ} (p : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMuckenhouptWheedenInfty p ω = (IsWeight ω ∧ muckenhouptWheedenInftyConst p ω < ∞) := rfl

@[simp, grind =]
theorem isMuckenhouptWheedenInfty_iff {n : ℕ} {p : ℝ} {ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMuckenhouptWheedenInfty p ω ↔ IsWeight ω ∧ muckenhouptWheedenInftyConst p ω < ∞ := Iff.rfl

/-- Ball-product bound for `muckenhouptWheedenInftyConst p ω`. -/
theorem mul_rpow_setLAverage_le_muckenhouptWheedenInftyConst {n : ℕ} (p : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) *
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ (-p.conjExponent) ∂volume) ^
          (1 / p.conjExponent) ≤
      muckenhouptWheedenInftyConst p ω := by
  rw [muckenhouptWheedenInftyConst_def]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- Local essential boundedness on balls from `muckenhouptWheedenInftyConst p ω < ∞` ($1 < p$). -/
theorem essSup_ball_lt_top_of_muckenhouptWheedenInftyConst_lt_top {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 1 < p) {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω_meas : AEMeasurable ω volume) (hω_pos : ∀ᵐ x ∂volume, 0 < ω x)
    (hconst : muckenhouptWheedenInftyConst p ω < ∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    essSup (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) < ∞ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hprod := (mul_rpow_setLAverage_le_muckenhouptWheedenInftyConst p ω x₀ hr).trans_lt hconst
  have hp' : 0 < p.conjExponent :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl |>.symm.pos
  have hdual_pos := ball_laverage_rpow_neg_rpow_pos hω_meas hω_pos x₀ hr
    p.conjExponent (1 / p.conjExponent) (one_div_pos.mpr hp')
  by_contra hge; rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.top_mul hdual_pos.ne'] at hprod; exact lt_irrefl ∞ hprod

/-- Nonnegative a.e.-measurable a.e.-positive functions on $\mathbb{R}^n$ ($n \ge 1$) with finite
$A(p, \infty)$ characteristic ($1 < p$) are locally integrable and belong to `IsWeight`. -/
theorem isWeight_of_muckenhouptWheedenInftyConst_lt_top {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 1 < p) {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω_nonneg : ∀ x, 0 ≤ ω x) (hω_meas : AEMeasurable ω volume)
    (hω_pos : ∀ᵐ x ∂volume, 0 < ω x) (hconst : muckenhouptWheedenInftyConst p ω < ∞) :
    IsWeight ω := by
  refine ⟨hω_nonneg, ?_, hω_pos⟩
  refine locallyIntegrable_of_ball_lintegral_lt_top hω_nonneg hω_meas fun r hr ↦ ?_
  have hess := essSup_ball_lt_top_of_muckenhouptWheedenInftyConst_lt_top hn hp hω_meas hω_pos
    hconst (0 : EuclideanSpace ℝ (Fin n)) hr
  refine (lintegral_mono_ae
    (ENNReal.ae_le_essSup (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
      (fun x ↦ ENNReal.ofReal (ω x)))).trans_lt ?_
  rw [setLIntegral_const]; exact ENNReal.mul_lt_top hess measure_ball_lt_top

/-! ### 4. Weighted Morrey and Campanato Spaces -/

/-- The two-weight Morrey seminorm $\|f\|_{\mathcal{M}^{p,\kappa}(\omega, \nu)}$ on $\mathbb{R}^n$.
-/
@[expose] noncomputable def weightedMorreySeminorm {n : ℕ} (p κ : ℝ)
    (ω ν f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (Metric.ball x₀ r)) /
      (weightMeasure ν (Metric.ball x₀ r)) ^ (κ / p)

/-- Definitional unfolding of `weightedMorreySeminorm`. -/
theorem weightedMorreySeminorm_def {n : ℕ} (p κ : ℝ) (ω ν f : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedMorreySeminorm p κ ω ν f =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (Metric.ball x₀ r)) /
          (weightMeasure ν (Metric.ball x₀ r)) ^ (κ / p) := rfl

/-- Membership in the two-weight Morrey space $\mathcal{M}^{p,\kappa}(\omega, \nu)$ on
$\mathbb{R}^n$. -/
@[expose] def MemWeightedMorrey {n : ℕ} (p κ : ℝ) (ω ν f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ weightedMorreySeminorm p κ ω ν f < ∞

/-- Definitional unfolding of `MemWeightedMorrey`. -/
theorem memWeightedMorrey_def {n : ℕ} (p κ : ℝ) (ω ν f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedMorrey p κ ω ν f =
      (LocallyIntegrable f volume ∧ weightedMorreySeminorm p κ ω ν f < ∞) := rfl

@[simp, grind =]
theorem memWeightedMorrey_iff {n : ℕ} {p κ : ℝ} {ω ν f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWeightedMorrey p κ ω ν f ↔
      LocallyIntegrable f volume ∧ weightedMorreySeminorm p κ ω ν f < ∞ := Iff.rfl

/-- Universal ball-ratio bound characterization of `weightedMorreySeminorm`. -/
theorem weightedMorreySeminorm_le_iff {n : ℕ} {p κ : ℝ} {ω ν f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : ℝ≥0∞} :
    weightedMorreySeminorm p κ ω ν f ≤ C ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (Metric.ball x₀ r)) /
          (weightMeasure ν (Metric.ball x₀ r)) ^ (κ / p) ≤ C := by
  simp only [weightedMorreySeminorm_def, iSup_le_iff]

/-- Ball $L^p(\omega)$ bound controlled by `weightedMorreySeminorm` when the $\nu$-measure of the
ball is positive and finite. -/
theorem eLpNorm_restrict_ball_le_weightedMorreySeminorm_mul {n : ℕ} (p κ : ℝ)
    (ω ν f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hν_pos : 0 < weightMeasure ν (Metric.ball x₀ r))
    (hν_top : weightMeasure ν (Metric.ball x₀ r) < ∞) :
    eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (Metric.ball x₀ r)) ≤
      weightedMorreySeminorm p κ ω ν f * (weightMeasure ν (Metric.ball x₀ r)) ^ (κ / p) := by
  have hpow0 : (weightMeasure ν (Metric.ball x₀ r)) ^ (κ / p) ≠ 0 :=
    (ENNReal.rpow_pos hν_pos hν_top.ne).ne'
  have hpow_top : (weightMeasure ν (Metric.ball x₀ r)) ^ (κ / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne
  refine (ENNReal.div_le_iff hpow0 hpow_top).mp ?_
  rw [weightedMorreySeminorm_def]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- At $\kappa = 0$, the weighted Morrey seminorm coincides with `weightedLpSeminorm p ω f`. -/
theorem weightedMorreySeminorm_zero_kappa {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n) → ℝ} (hν : IsWeight ν) {p : ℝ} (hp : 1 ≤ p)
    (ω f : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedMorreySeminorm p 0 ω ν f = weightedLpSeminorm p ω f := by
  have _ := weightMeasure_ball_pos hn hν (0 : EuclideanSpace ℝ (Fin n)) one_pos
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hof0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
  have hcov : (⋃ k : ℕ, B k) = Set.univ :=
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨⌊‖x‖⌋₊, by simpa [B] using Nat.lt_floor_add_one ‖x‖⟩
  refine le_antisymm (weightedMorreySeminorm_le_iff.mpr fun x₀ {r} _ ↦ ?_) ?_
  · rw [zero_div, ENNReal.rpow_zero, div_one, weightedLpSeminorm_def]
    exact eLpNorm_restrict_le f (ENNReal.ofReal p) (weightMeasure ω) (Metric.ball x₀ r)
  · by_cases hf : AEStronglyMeasurable f (weightMeasure ω)
    · rw [weightedLpSeminorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal hp0.le]
      let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
        fun k ↦ (B k).indicator (fun x ↦ ‖f x‖ₑ ^ p)
      have hg_meas : ∀ k, AEMeasurable (g k) (weightMeasure ω) :=
        fun k ↦ (hf.eNorm.pow_const p).indicator measurableSet_ball
      have hg_mono : Monotone g := fun i j hij x ↦
        Set.indicator_le_indicator_of_subset
          (Metric.ball_subset_ball (by gcongr)) (fun _ ↦ zero_le) x
      have hg_sup : ∀ x, (⨆ k, g k x) = ‖f x‖ₑ ^ p := fun x ↦ by
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
        exact le_antisymm (iSup_le fun k ↦ indicator_le_self _ _ x)
          (le_iSup_of_le k₀ (by simp [g, hk₀]))
      have hl : ∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure ω =
          ⨆ k : ℕ, ∫⁻ x in B k, ‖f x‖ₑ ^ p ∂weightMeasure ω := by
        calc ∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure ω
            = ∫⁻ x, (⨆ k, g k x) ∂weightMeasure ω := lintegral_congr fun x ↦ (hg_sup x).symm
          _ = ⨆ k, ∫⁻ x, g k x ∂weightMeasure ω :=
              lintegral_iSup' hg_meas (.of_forall fun _ _ _ hij ↦ hg_mono hij _)
          _ = ⨆ k, ∫⁻ x in B k, ‖f x‖ₑ ^ p ∂weightMeasure ω :=
              iSup_congr fun k ↦ lintegral_indicator measurableSet_ball _
      rw [hl, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hp0)]
      refine iSup_le fun k ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hterm : (∫⁻ x in B k, ‖f x‖ₑ ^ p ∂weightMeasure ω) ^ (1 / p) =
          eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (B k)) /
            (weightMeasure ν (B k)) ^ ((0 : ℝ) / p) := by
        rw [zero_div, ENNReal.rpow_zero, div_one,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 ENNReal.ofReal_ne_top hf.restrict,
          ENNReal.toReal_ofReal hp0.le]
      rw [hterm, weightedMorreySeminorm_def]
      exact le_iSup₂_of_le 0 ((k : ℝ) + 1) (le_iSup_of_le hk_pos le_rfl)
    · rw [weightedLpSeminorm_def, eLpNorm_of_not_aestronglyMeasurable hf, top_le_iff]
      by_contra hne
      have hlt : weightedMorreySeminorm p 0 ω ν f < ∞ := lt_top_iff_ne_top.mpr hne
      apply hf
      rw [← Measure.restrict_univ (μ := weightMeasure ω), ← hcov,
        aestronglyMeasurable_iUnion_iff]
      intro k
      refine aestronglyMeasurable_of_eLpNorm_ne_top (p := ENNReal.ofReal p) ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle : eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (B k)) ≤
          weightedMorreySeminorm p 0 ω ν f := by
        have h1 :
            eLpNorm f (ENNReal.ofReal p) ((weightMeasure ω).restrict (B k)) /
              (weightMeasure ν (B k)) ^ ((0 : ℝ) / p) ≤
            weightedMorreySeminorm p 0 ω ν f := by
          rw [weightedMorreySeminorm_def]
          exact le_iSup₂_of_le (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
            (le_iSup_of_le hk le_rfl)
        rwa [zero_div, ENNReal.rpow_zero, div_one] at h1
      exact (hle.trans_lt hlt).ne

/-- The Campanato seminorm $\|h\|_{\mathcal{C}^{\gamma,\ell}_\omega}$ with respect to $\omega$ on
$\mathbb{R}^n$. -/
@[expose] noncomputable def campanatoRespectWeightSeminorm {n : ℕ} (γ ℓ : ℝ)
    (ω h : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict (Metric.ball x₀ r)) /
      (volume (Metric.ball x₀ r)) ^ (γ / (n : ℝ)) *
      (⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume) ^
        (1 / ℓ)

/-- Definitional unfolding of `campanatoRespectWeightSeminorm`. -/
theorem campanatoRespectWeightSeminorm_def {n : ℕ} (γ ℓ : ℝ)
    (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    campanatoRespectWeightSeminorm γ ℓ ω h =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict (Metric.ball x₀ r)) /
          (volume (Metric.ball x₀ r)) ^ (γ / (n : ℝ)) *
          (⨍⁻ x in Metric.ball x₀ r,
            ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := rfl

/-- Membership in the Campanato space $\mathcal{C}^{\gamma,\ell}_\omega$ with respect to $\omega$
on $\mathbb{R}^n$. -/
@[expose] def MemCampanatoRespectWeight {n : ℕ} (γ ℓ : ℝ)
    (ω h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable h volume ∧ campanatoRespectWeightSeminorm γ ℓ ω h < ∞

/-- Definitional unfolding of `MemCampanatoRespectWeight`. -/
theorem memCampanatoRespectWeight_def {n : ℕ} (γ ℓ : ℝ)
    (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemCampanatoRespectWeight γ ℓ ω h =
      (LocallyIntegrable h volume ∧ campanatoRespectWeightSeminorm γ ℓ ω h < ∞) := rfl

@[simp, grind =]
theorem memCampanatoRespectWeight_iff {n : ℕ} {γ ℓ : ℝ}
    {ω h : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemCampanatoRespectWeight γ ℓ ω h ↔
      LocallyIntegrable h volume ∧ campanatoRespectWeightSeminorm γ ℓ ω h < ∞ := Iff.rfl

/-- Universal ball bound characterization of `campanatoRespectWeightSeminorm`. -/
theorem campanatoRespectWeightSeminorm_le_iff {n : ℕ} {γ ℓ : ℝ}
    {ω h : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ≥0∞} :
    campanatoRespectWeightSeminorm γ ℓ ω h ≤ C ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict (Metric.ball x₀ r)) /
          (volume (Metric.ball x₀ r)) ^ (γ / (n : ℝ)) *
          (⨍⁻ x in Metric.ball x₀ r,
            ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤ C := by
  simp only [campanatoRespectWeightSeminorm_def, iSup_le_iff]

/-- The weighted Campanato seminorm $\|h\|_{\mathcal{C}^{\gamma,\ell}(\nu)}$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def weightedCampanatoSeminorm {n : ℕ} (γ ℓ : ℝ)
    (ν h : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
    (⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume) ^
      (1 / ℓ) / (weightMeasure ν (Metric.ball x₀ r)) ^ (γ / (n : ℝ))

/-- Definitional unfolding of `weightedCampanatoSeminorm`. -/
theorem weightedCampanatoSeminorm_def {n : ℕ} (γ ℓ : ℝ)
    (ν h : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedCampanatoSeminorm γ ℓ ν h =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ x in Metric.ball x₀ r,
          ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) /
          (weightMeasure ν (Metric.ball x₀ r)) ^ (γ / (n : ℝ)) := rfl

/-- Membership in the weighted Campanato space $\mathcal{C}^{\gamma,\ell}(\nu)$ on $\mathbb{R}^n$.
-/
@[expose] def MemWeightedCampanato {n : ℕ} (γ ℓ : ℝ) (ν h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable h volume ∧ weightedCampanatoSeminorm γ ℓ ν h < ∞

/-- Definitional unfolding of `MemWeightedCampanato`. -/
theorem memWeightedCampanato_def {n : ℕ} (γ ℓ : ℝ) (ν h : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedCampanato γ ℓ ν h =
      (LocallyIntegrable h volume ∧ weightedCampanatoSeminorm γ ℓ ν h < ∞) := rfl

@[simp, grind =]
theorem memWeightedCampanato_iff {n : ℕ} {γ ℓ : ℝ} {ν h : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWeightedCampanato γ ℓ ν h ↔
      LocallyIntegrable h volume ∧ weightedCampanatoSeminorm γ ℓ ν h < ∞ := Iff.rfl

/-- Universal ball bound characterization of `weightedCampanatoSeminorm`. -/
theorem weightedCampanatoSeminorm_le_iff {n : ℕ} {γ ℓ : ℝ}
    {ν h : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ≥0∞} :
    weightedCampanatoSeminorm γ ℓ ν h ≤ C ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        (⨍⁻ x in Metric.ball x₀ r,
          ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) /
          (weightMeasure ν (Metric.ball x₀ r)) ^ (γ / (n : ℝ)) ≤ C := by
  simp only [weightedCampanatoSeminorm_def, iSup_le_iff]

private lemma setLAverage_enorm_add_const_sub_rpow {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : LocallyIntegrable h volume)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (ℓ c : ℝ) :
    (⨍⁻ x in Metric.ball x₀ r,
      ‖(h x + c) - ⨍ y in Metric.ball x₀ r, (h y + c) ∂volume‖ₑ ^ ℓ ∂volume) =
    ⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ ℓ ∂volume := by
  have h0 : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have htop : volume (Metric.ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
  have hint : IntegrableOn h (Metric.ball x₀ r) volume :=
    (hh.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) (Metric.ball x₀ r) volume :=
    integrableOn_const (C := c) htop
  have havg : ⨍ y in Metric.ball x₀ r, (h y + c) ∂volume =
      (⨍ y in Metric.ball x₀ r, h y ∂volume) + c := by
    have hadd := average_add hint hconst
    simp only [Pi.add_apply] at hadd
    rw [hadd, setAverage_const h0 htop]
  simp_rw [havg, add_sub_add_right_eq_sub]

/-- Adding a constant to a locally integrable function leaves `campanatoRespectWeightSeminorm`
unchanged. -/
theorem campanatoRespectWeightSeminorm_add_const {n : ℕ} (γ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LocallyIntegrable h volume) (c : ℝ) :
    campanatoRespectWeightSeminorm γ ℓ ω (fun x ↦ h x + c) =
      campanatoRespectWeightSeminorm γ ℓ ω h := by
  have hinv_pos : 0 < 1 / ℓ := one_div_pos.mpr hℓ
  rw [campanatoRespectWeightSeminorm_def, campanatoRespectWeightSeminorm_def]
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  rw [setLAverage_enorm_add_const_sub_rpow hh x₀ hr ℓ c]

/-- Adding a constant to a locally integrable function leaves `weightedCampanatoSeminorm`
unchanged. -/
theorem weightedCampanatoSeminorm_add_const {n : ℕ} (γ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ν : EuclideanSpace ℝ (Fin n) → ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LocallyIntegrable h volume) (c : ℝ) :
    weightedCampanatoSeminorm γ ℓ ν (fun x ↦ h x + c) =
      weightedCampanatoSeminorm γ ℓ ν h := by
  have hinv_pos : 0 < 1 / ℓ := one_div_pos.mpr hℓ
  rw [weightedCampanatoSeminorm_def, weightedCampanatoSeminorm_def]
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  rw [setLAverage_enorm_add_const_sub_rpow hh x₀ hr ℓ c]

/-- At $\gamma = 0$ and $\ell = 1$, `campanatoRespectWeightSeminorm` coincides with
`weightedBMOSeminorm`. -/
theorem campanatoRespectWeightSeminorm_zero_one {n : ℕ} (hn : 1 ≤ n)
    (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    campanatoRespectWeightSeminorm 0 1 ω h = weightedBMOSeminorm ω h := by
  have _ : (0 : ℝ) < n := by exact_mod_cast hn
  rw [campanatoRespectWeightSeminorm_def, weightedBMOSeminorm_def]
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  simp [zero_div]

/-- At $\gamma = 0$ and $\ell = 1$, `MemCampanatoRespectWeight` coincides with `MemWeightedBMO`. -/
theorem memCampanatoRespectWeight_zero_one {n : ℕ} (hn : 1 ≤ n)
    (ω h : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemCampanatoRespectWeight 0 1 ω h ↔ MemWeightedBMO ω h := by
  rw [memCampanatoRespectWeight_iff, memWeightedBMO_iff,
    campanatoRespectWeightSeminorm_zero_one hn]

/-- At $\gamma = 0$ and $\ell = 1$, `weightedCampanatoSeminorm` coincides with
`TauCeti.bmoSeminorm h volume`. -/
theorem weightedCampanatoSeminorm_zero_one {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n) → ℝ} (hν : IsWeight ν) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedCampanatoSeminorm 0 1 ν h = TauCeti.bmoSeminorm h volume := by
  have _ := weightMeasure_ball_pos hn hν (0 : EuclideanSpace ℝ (Fin n)) one_pos
  refine le_antisymm (weightedCampanatoSeminorm_le_iff.mpr fun x₀ {r} _ ↦ ?_)
    (TauCeti.bmoSeminorm_le fun x₀ r ↦ ?_)
  · simp only [zero_div, ENNReal.rpow_zero, div_one, ENNReal.rpow_one]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm h volume x₀ r
  · rcases le_or_gt r 0 with hr | hr
    · simp [Metric.ball_eq_empty.mpr hr]
    · have hterm :
          ⨍⁻ x in Metric.ball x₀ r, ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ∂volume =
            (⨍⁻ x in Metric.ball x₀ r,
              ‖h x - ⨍ y in Metric.ball x₀ r, h y ∂volume‖ₑ ^ (1 : ℝ) ∂volume) ^ (1 / (1 : ℝ)) /
              (weightMeasure ν (Metric.ball x₀ r)) ^ ((0 : ℝ) / (n : ℝ)) := by
        simp [zero_div]
      rw [hterm, weightedCampanatoSeminorm_def]
      exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

/-- At $\gamma = 0$ and $\ell = 1$, `MemWeightedCampanato` coincides with `TauCeti.MemBMO h volume`.
-/
theorem memWeightedCampanato_zero_one {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n) → ℝ} (hν : IsWeight ν) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedCampanato 0 1 ν h ↔ TauCeti.MemBMO h volume := by
  rw [memWeightedCampanato_iff, TauCeti.memBMO_iff, weightedCampanatoSeminorm_zero_one hn hν]

/-! ### 5. Homogeneous Kernels, Rotation Modulus, $\mathfrak{D}_{s;\beta}$, and Operators -/

/-- A function $\Omega : \mathbb{R}^n \to \mathbb{R}$ is homogeneous of degree zero if
$\Omega(t \cdot x) = \Omega(x)$ for all $t > 0$ and $x \in \mathbb{R}^n$. -/
@[expose] def IsHomogeneousDegZero {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin n), Ω (t • x) = Ω x

/-- Definitional unfolding of `IsHomogeneousDegZero`. -/
theorem isHomogeneousDegZero_def {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHomogeneousDegZero Ω =
      ∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin n), Ω (t • x) = Ω x := rfl

@[simp, grind =]
theorem isHomogeneousDegZero_iff {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHomogeneousDegZero Ω ↔
      ∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin n), Ω (t • x) = Ω x := Iff.rfl

/-- Radial projection onto the unit sphere preserves a degree-zero homogeneous function at every
nonzero point. -/
theorem IsHomogeneousDegZero.apply_norm_inv_smul {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsHomogeneousDegZero Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Ω (‖x‖⁻¹ • x) = Ω x :=
  hΩ ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hx)) x

/-- Constant functions on $\mathbb{R}^n$ are homogeneous of degree zero. -/
theorem isHomogeneousDegZero_const {n : ℕ} (c : ℝ) :
    IsHomogeneousDegZero (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Given an almost-everywhere strongly measurable degree-zero homogeneous function on
$\mathbb{S}^{n-1}$ ($n \ge 1$), radial extension produces a Borel-measurable degree-zero homogeneous
representative agreeing almost everywhere with respect to both `sphereMeasure n` and `volume`. -/
theorem IsHomogeneousDegZero.exists_measurable_ae_eq {n : ℕ} (hn : 1 ≤ n)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable Ω (sphereMeasure n)) :
    ∃ Ω₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable Ω₀ ∧ IsHomogeneousDegZero Ω₀ ∧ Ω₀ =ᵐ[sphereMeasure n] Ω ∧ Ω₀ =ᵐ[volume] Ω := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let g : E → ℝ := hmeas.aemeasurable.mk Ω
  have hg_meas : Measurable g := hmeas.aemeasurable.measurable_mk
  let Ω₀ : E → ℝ := fun x ↦ if x = 0 then Ω 0 else g (‖x‖⁻¹ • x)
  have hΩ₀_meas : Measurable Ω₀ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (hg_meas.comp (measurable_norm.inv.smul measurable_id))
  have hΩ₀_homog : IsHomogeneousDegZero Ω₀ := fun t ht x ↦ by
    by_cases hx : x = 0
    · simp [Ω₀, hx]
    · have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
      have hscale : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]; congr 1; field_simp [ht.ne']
      simp [Ω₀, hx, htx, hscale]
  have hΩ₀_sphere : Ω₀ =ᵐ[sphereMeasure n] Ω := by
    have hsphere_mem : ∀ᵐ x ∂sphereMeasure n, x ∈ Metric.sphere (0 : E) 1 := by
      rw [sphereMeasure_def]; exact ae_restrict_mem isClosed_sphere.measurableSet
    have hmk : g =ᵐ[sphereMeasure n] Ω := hmeas.aemeasurable.ae_eq_mk.symm
    filter_upwards [hsphere_mem, hmk] with x hx hgx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
    simp [Ω₀, hx0, hx_norm, hgx]
  have hΩ₀_vol : Ω₀ =ᵐ[volume] Ω := by
    have hpush : sphereMeasure n = (volume : Measure E).toSphere.map (↑) := by
      have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
      rw [finrank_euclideanSpace_fin] at h; exact h
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null
      (ae_iff.mp hΩ₀_sphere)
    let N_sph : Set (Metric.sphere (0 : E) 1) := ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' N
    have hN_sph_null : (volume : Measure E).toSphere N_sph = 0 := by
      rw [← Measure.map_apply measurable_subtype_coe hN_meas, ← hpush]; exact hN_null
    let Mp : Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) := N_sph ×ˢ Set.univ
    have hMp_meas : MeasurableSet Mp :=
      (hN_meas.preimage measurable_subtype_coe).prod MeasurableSet.univ
    have hpre_null :
        (volume : Measure E).comap ((↑) : ({0}ᶜ : Set E) → E)
          (homeomorphUnitSphereProd E ⁻¹' Mp) = 0 := by
      rw [(volume : Measure E).measurePreserving_homeomorphUnitSphereProd.measure_preimage
          hMp_meas.nullMeasurableSet,
        Measure.prod_prod, hN_sph_null, zero_mul]
    let C : Set E := ((↑) : ({0}ᶜ : Set E) → E) '' (homeomorphUnitSphereProd E ⁻¹' Mp)
    have hC_null : volume C = 0 := by
      rwa [(MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comap_apply]
        at hpre_null
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton (0 : E)) hC_null)
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · refine Or.inr ⟨⟨x, hx0⟩, ?_, rfl⟩
      refine ⟨hN_sub ?_, trivial⟩
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, homeomorphUnitSphereProd_apply_fst_coe,
        hΩ₀_homog.apply_norm_inv_smul hx0, hΩ.apply_norm_inv_smul hx0] using hx
  exact ⟨Ω₀, hΩ₀_meas, hΩ₀_homog, hΩ₀_sphere, hΩ₀_vol⟩

/-- A degree-zero homogeneous function on $\mathbb{R}^n$ ($n \ge 1$) that is almost everywhere
strongly measurable with respect to `sphereMeasure n` is also almost everywhere strongly measurable
with respect to Lebesgue measure. -/
theorem AEStronglyMeasurable.aestronglyMeasurable_volume_of_isHomogeneousDegZero {n : ℕ}
    (hn : 1 ≤ n) {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable Ω (sphereMeasure n)) :
    AEStronglyMeasurable Ω volume := by
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ := hΩ.exists_measurable_ae_eq hn hmeas
  exact hΩ₀_meas.aestronglyMeasurable.congr hΩ₀_vol

/-- The operator-norm rotation distance $|\rho| = \|\rho - I\|$ for
$\rho \in \mathrm{SO}(\mathbb{R}^n)$. -/
@[expose] noncomputable def rotationDist {n : ℕ}
    (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ‖((ρ : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖

/-- Definitional unfolding of `rotationDist`. -/
theorem rotationDist_def {n : ℕ}
    (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
    rotationDist ρ =
      ‖((ρ : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ := rfl

@[simp]
theorem rotationDist_one {n : ℕ} :
    rotationDist (1 : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [rotationDist_def]
  change ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ = 0
  simp

/-- Nonnegativity of `rotationDist`. -/
theorem rotationDist_nonneg {n : ℕ}
    (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) : 0 ≤ rotationDist ρ := by
  rw [rotationDist_def]; exact norm_nonneg _

/-- Inversion symmetry $|\rho^{-1}| = |\rho|$ on $\mathrm{SO}(\mathbb{R}^n)$. -/
theorem rotationDist_inv {n : ℕ}
    (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
    rotationDist ρ⁻¹ = rotationDist ρ := by
  rw [rotationDist_def, rotationDist_def]
  let E := EuclideanSpace ℝ (Fin n)
  let e : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv (ρ : unitary (E →L[ℝ] E))
  refine ContinuousLinearMap.opNorm_ext _ _ fun x ↦ ?_
  change ‖e.symm x - x‖ = ‖e x - x‖
  calc ‖e.symm x - x‖ = ‖e.symm x - e.symm (e x)‖ := by simp
    _ = ‖x - e x‖ := by rw [← map_sub, e.symm.norm_map]
    _ = ‖e x - x‖ := norm_sub_rev x (e x)

/-- Submultiplicative triangle inequality $|\rho_1 \rho_2| \le |\rho_1| + |\rho_2|$ on
$\mathrm{SO}(\mathbb{R}^n)$. -/
theorem rotationDist_mul_le {n : ℕ}
    (ρ₁ ρ₂ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
    rotationDist (ρ₁ * ρ₂) ≤ rotationDist ρ₁ + rotationDist ρ₂ := by
  rw [rotationDist_def, rotationDist_def, rotationDist_def]
  let E := EuclideanSpace ℝ (Fin n)
  let u₁ : unitary (E →L[ℝ] E) := ρ₁; let u₂ : unitary (E →L[ℝ] E) := ρ₂
  let T₁ : E →L[ℝ] E := u₁; let T₂ : E →L[ℝ] E := u₂
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun x ↦ ?_
  change ‖T₁ (T₂ x) - x‖ ≤
    (‖T₁ - ContinuousLinearMap.id ℝ E‖ + ‖T₂ - ContinuousLinearMap.id ℝ E‖) * ‖x‖
  calc ‖T₁ (T₂ x) - x‖ = ‖(T₁ (T₂ x) - T₂ x) + (T₂ x - x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(T₁ - ContinuousLinearMap.id ℝ E) (T₂ x)‖ +
          ‖(T₂ - ContinuousLinearMap.id ℝ E) x‖ := norm_add_le _ _
    _ ≤ ‖T₁ - ContinuousLinearMap.id ℝ E‖ * ‖T₂ x‖ +
          ‖T₂ - ContinuousLinearMap.id ℝ E‖ * ‖x‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ = (‖T₁ - ContinuousLinearMap.id ℝ E‖ + ‖T₂ - ContinuousLinearMap.id ℝ E‖) * ‖x‖ := by
        rw [Unitary.norm_map u₂ x, add_mul]

/-- Unit-sphere supremum representation of `rotationDist`: for $n \ge 1$,
$|\rho| = \sup_{x' \in \mathbb{S}^{n-1}} |\rho x' - x'|$. -/
theorem rotationDist_eq_sSup_sphere {n : ℕ} (hn : 1 ≤ n)
    (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
    rotationDist ρ =
      sSup ((fun x' ↦
        ‖((ρ : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x' - x'‖) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let T : E →L[ℝ] E := ((ρ : unitary (E →L[ℝ] E)) : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E
  let S := (fun x' ↦ ‖T x'‖) '' Metric.sphere (0 : E) 1
  have hS_def : S = (fun x' ↦
      ‖((ρ : unitary (E →L[ℝ] E)) : E →L[ℝ] E) x' - x'‖) '' Metric.sphere (0 : E) 1 := rfl
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  have hS_ne : S.Nonempty := ⟨‖T v₀‖, v₀, mem_sphere_zero_iff_norm.mpr hv₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖T‖, by
    rintro _ ⟨x', hx', rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp hx'] using T.le_opNorm x'⟩
  rw [← hS_def]
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · refine T.opNorm_le_bound'
      ((norm_nonneg (T v₀)).trans (le_csSup hS_bdd ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀, rfl⟩))
      fun x hx ↦ ?_
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    let u := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]
    have hTu : ‖T u‖ ≤ sSup S := le_csSup hS_bdd ⟨u, hu, rfl⟩
    rw [map_smul T ‖x‖⁻¹ x, norm_smul, norm_inv, norm_norm] at hTu
    rw [mul_comm]; exact (inv_mul_le_iff₀ hpos).mp hTu
  · rintro _ ⟨x', hx', rfl⟩
    simpa [rotationDist_def, T, mem_sphere_zero_iff_norm.mp hx'] using T.le_opNorm x'

/-- The integral modulus of continuity $\omega_s(\delta)$ of order $s \in [0, \infty]$ of a kernel
$\Omega$ on $\mathbb{S}^{n-1}$ under rotations $\rho \in \mathrm{SO}(\mathbb{R}^n)$ with
$|\rho| < \delta$. At $s = \infty$, `eLpNorm _ ⊤ (sphereMeasure n)` gives the essential supremum
on $\mathbb{S}^{n-1}$, which is invariant on `sphereMeasure n`-null sets and bounded above by the
pointwise supremum in Eq. (2.2) (`Yang2.tex:219`). -/
@[expose] noncomputable def rotationModulus {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) (_ : rotationDist ρ < δ),
    eLpNorm
      (fun x' ↦
        Ω (((ρ : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x') - Ω x')
      s (sphereMeasure n)

/-- Definitional unfolding of `rotationModulus`. -/
theorem rotationModulus_def {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) :
    rotationModulus s Ω δ =
      ⨆ (ρ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) (_ : rotationDist ρ < δ),
        eLpNorm
          (fun x' ↦
            Ω (((ρ : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
                EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x') - Ω x')
          s (sphereMeasure n) := rfl

/-- Monotonicity of `rotationModulus` in the threshold $\delta$. -/
theorem rotationModulus_mono {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    rotationModulus s Ω δ₁ ≤ rotationModulus s Ω δ₂ := by
  rw [rotationModulus_def, rotationModulus_def]
  exact iSup₂_le fun ρ hρ ↦ le_iSup₂_of_le ρ (hρ.trans_le hδ) le_rfl

/-- For $\delta \le 0$, `rotationModulus s Ω δ = 0` since $|\rho| \ge 0$ for every rotation. -/
theorem rotationModulus_of_nonpos {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : δ ≤ 0) :
    rotationModulus s Ω δ = 0 := by
  rw [rotationModulus_def]
  exact nonpos_iff_eq_zero.mp (iSup₂_le fun ρ hρ ↦
    absurd (hρ.trans_le hδ) (not_lt.mpr (rotationDist_nonneg ρ)))

/-- Uniform upper bound $\omega_s(\delta) \le 2 \|\Omega\|_{L^s(\mathbb{S}^{n-1})}$ for $s \ge 1$.
-/
theorem rotationModulus_le_two_mul_eLpNorm {n : ℕ} {s : ℝ≥0∞} (hs : 1 ≤ s)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : AEStronglyMeasurable Ω (sphereMeasure n)) (δ : ℝ) :
    rotationModulus s Ω δ ≤ 2 * eLpNorm Ω s (sphereMeasure n) := by
  rw [rotationModulus_def]; refine iSup₂_le fun ρ _ ↦ ?_
  let E := EuclideanSpace ℝ (Fin n)
  let e : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv (ρ : unitary (E →L[ℝ] E))
  have hmp : MeasurePreserving e (sphereMeasure n) (sphereMeasure n) :=
    measurePreserving_sphereMeasure e
  have heq : (fun x' ↦
      Ω (((ρ : unitary (E →L[ℝ] E)) : E →L[ℝ] E) x') - Ω x') = (Ω ∘ e) - Ω := rfl
  rw [heq]
  calc eLpNorm ((Ω ∘ e) - Ω) s (sphereMeasure n)
      ≤ eLpNorm (Ω ∘ e) s (sphereMeasure n) + eLpNorm Ω s (sphereMeasure n) := eLpNorm_sub_le hs
    _ = 2 * eLpNorm Ω s (sphereMeasure n) := by
        rw [eLpNorm_comp_measurePreserving hΩ hmp, two_mul]

/-- Almost-everywhere congruence of `rotationModulus` with respect to `sphereMeasure n`. -/
theorem rotationModulus_congr_ae {n : ℕ} (s : ℝ≥0∞) {Ω₁ Ω₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : Ω₁ =ᵐ[sphereMeasure n] Ω₂) (δ : ℝ) :
    rotationModulus s Ω₁ δ = rotationModulus s Ω₂ δ := by
  rw [rotationModulus_def, rotationModulus_def]
  refine iSup_congr fun ρ ↦ iSup_congr fun _ ↦ eLpNorm_congr_ae ?_
  let E := EuclideanSpace ℝ (Fin n)
  let e : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv (ρ : unitary (E →L[ℝ] E))
  have hmp : MeasurePreserving e (sphereMeasure n) (sphereMeasure n) :=
    measurePreserving_sphereMeasure e
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp h, h] with x' hx₁ hx₂
  change (Ω₁ ∘ e) x' - Ω₁ x' = (Ω₂ ∘ e) x' - Ω₂ x'
  rw [hx₁, hx₂]

/-- Almost-everywhere measurability of `rotationModulus s Ω` with respect to any measure on
$\mathbb{R}$ (by monotonicity). -/
theorem aemeasurable_rotationModulus {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {μ : Measure ℝ} : AEMeasurable (rotationModulus s Ω) μ :=
  (show Monotone (rotationModulus s Ω) from
    fun _ _ hδ ↦ rotationModulus_mono s Ω hδ).measurable.aemeasurable

/-- The $L^{s;\beta}$-Dini smoothness condition $\mathfrak{D}_{s;\beta}$ for a kernel $\Omega$ on
$\mathbb{R}^n$: $\Omega$ is homogeneous of degree zero, belongs to $L^s(\mathbb{S}^{n-1})$, and
satisfies $\int_0^1 \omega_s(\delta) \delta^{-(1+\beta)}\,d\delta < \infty$. -/
@[expose] def SatisfiesLsBetaDini {n : ℕ} (s : ℝ≥0∞) (β : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsHomogeneousDegZero Ω ∧ MemLp Ω s (sphereMeasure n) ∧
    ∫⁻ δ in Set.Ioo (0 : ℝ) 1, rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume < ∞

/-- Definitional unfolding of `SatisfiesLsBetaDini`. -/
theorem satisfiesLsBetaDini_def {n : ℕ} (s : ℝ≥0∞) (β : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesLsBetaDini s β Ω =
      (IsHomogeneousDegZero Ω ∧ MemLp Ω s (sphereMeasure n) ∧
        ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
          rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume < ∞) := rfl

@[simp, grind =]
theorem satisfiesLsBetaDini_iff {n : ℕ} {s : ℝ≥0∞} {β : ℝ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    SatisfiesLsBetaDini s β Ω ↔
      IsHomogeneousDegZero Ω ∧ MemLp Ω s (sphereMeasure n) ∧
        ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
          rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume < ∞ := Iff.rfl

/-- The $L^s$-Dini smoothness condition $\mathfrak{D}_s$, defined as $\mathfrak{D}_{s;0}$. -/
abbrev SatisfiesLsDini {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  SatisfiesLsBetaDini s 0 Ω

/-- Characterization of `SatisfiesLsDini` with simplified denominator $\delta$. -/
theorem satisfiesLsDini_iff {n : ℕ} {s : ℝ≥0∞} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    SatisfiesLsDini s Ω ↔
      IsHomogeneousDegZero Ω ∧ MemLp Ω s (sphereMeasure n) ∧
        ∫⁻ δ in Set.Ioo (0 : ℝ) 1, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume < ∞ := by
  change SatisfiesLsBetaDini s 0 Ω ↔ _
  rw [satisfiesLsBetaDini_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcongr :
      ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
          rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + (0 : ℝ))) ∂volume =
        ∫⁻ δ in Set.Ioo (0 : ℝ) 1, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioo fun δ _ ↦ by rw [add_zero, Real.rpow_one]
  rw [hcongr]

/-! ### 6. Preliminary Remarks and Operators -/

/-- Monotonicity of the Dini integral on $(0, 1)$ for $\beta \ge 0$. -/
theorem lintegral_rotationModulus_div_le {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∫⁻ δ in Set.Ioo (0 : ℝ) 1, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume ≤
      ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
        rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume := by
  refine setLIntegral_mono' measurableSet_Ioo fun δ hδ ↦ ?_
  have hpow : δ ^ (1 + β) ≤ δ :=
    (Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le (by linarith)).trans_eq (Real.rpow_one δ)
  exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hpow) _

/-- Strict inequality between the $\mathfrak{D}_s$ and $\mathfrak{D}_{s;\beta}$ integrals on
$(0, 1)$ when $\beta > 0$, the $\mathfrak{D}_s$ integral is strictly positive, and the
$\mathfrak{D}_{s;\beta}$ integral is finite. -/
theorem lintegral_rotationModulus_div_lt {n : ℕ} (s : ℝ≥0∞) (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < ∫⁻ δ in Set.Ioo (0 : ℝ) 1, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume)
    (hfin : ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
      rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume < ∞) :
    ∫⁻ δ in Set.Ioo (0 : ℝ) 1, rotationModulus s Ω δ / ENNReal.ofReal δ ∂volume <
      ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
        rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume := by
  let f : ℝ → ℝ≥0∞ := fun δ ↦ rotationModulus s Ω δ / ENNReal.ofReal δ
  let g : ℝ → ℝ≥0∞ := fun δ ↦ rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β))
  have hg_meas : AEMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aemeasurable_rotationModulus s Ω).div
      (measurable_id.pow_const (1 + β)).ennreal_ofReal.aemeasurable
  have hle : f ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
    have hpow : δ ^ (1 + β) ≤ δ :=
      (Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le (by linarith)).trans_eq (Real.rpow_one δ)
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hpow) _
  by_contra hnotlt
  have heq : ∫⁻ δ in Set.Ioo (0 : ℝ) 1, f δ ∂volume =
      ∫⁻ δ in Set.Ioo (0 : ℝ) 1, g δ ∂volume :=
    le_antisymm (lintegral_rotationModulus_div_le s Ω hβ.le) (not_lt.mp hnotlt)
  have hae_eq : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g :=
    ae_eq_of_ae_le_of_lintegral_le hle (heq.trans_lt hfin).ne hg_meas heq.ge
  have hae_zero : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    have hg_lt : ∀ᵐ δ ∂volume.restrict (Set.Ioo (0 : ℝ) 1), g δ < ∞ := ae_lt_top' hg_meas hfin.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_eq, hg_lt] with δ hδ hfg hgt
    dsimp [f, g] at hfg hgt ⊢
    by_contra hne0
    have hmod0 : rotationModulus s Ω δ ≠ 0 := fun hm ↦ by simp [hm] at hne0
    have hmod_top : rotationModulus s Ω δ ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hgt; exact lt_irrefl ∞ hgt
    have hpow_lt : δ ^ (1 + β) < δ :=
      (Real.rpow_lt_rpow_of_exponent_gt hδ.1 hδ.2 (by linarith : 1 < 1 + β)).trans_eq
        (Real.rpow_one δ)
    have hlt_denom : ENNReal.ofReal (δ ^ (1 + β)) < ENNReal.ofReal δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ.1).mpr hpow_lt
    have hstrict : rotationModulus s Ω δ / ENNReal.ofReal δ <
        rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      exact ENNReal.mul_lt_mul_left hmod0 hmod_top (ENNReal.inv_lt_inv.mpr hlt_denom)
    exact hstrict.ne hfg
  have hzero : ∫⁻ δ in Set.Ioo (0 : ℝ) 1, f δ ∂volume = 0 := by
    rw [lintegral_congr_ae hae_zero]; simp
  exact hpos.ne' hzero

/-- Inclusion $\mathfrak{D}_{s;\beta} \subseteq \mathfrak{D}_s$ for $\beta \ge 0$. -/
theorem SatisfiesLsBetaDini.satisfiesLsDini {n : ℕ} {s : ℝ≥0∞} {β : ℝ}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hβ : 0 ≤ β) (h : SatisfiesLsBetaDini s β Ω) :
    SatisfiesLsDini s Ω :=
  satisfiesLsDini_iff.mpr ⟨h.1, h.2.1, (lintegral_rotationModulus_div_le s Ω hβ).trans_lt h.2.2⟩

/-- Exponent inequality $1 \le s' \le n / \alpha < p$ when $0 < \alpha < n$,
$n / (n - \alpha) \le s \le \infty$, and $n / \alpha < p$. -/
theorem conjExponent_toReal_le_and_lt {n : ℕ} {α p : ℝ} {s : ℝ≥0∞}
    (hα0 : 0 < α) (hαn : α < n) (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s)
    (hp : (n : ℝ) / α < p) :
    1 ≤ s.conjExponent.toReal ∧ s.conjExponent.toReal ≤ (n : ℝ) / α ∧ (n : ℝ) / α < p := by
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  have hsub_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hq0_gt1 : 1 < (n : ℝ) / ((n : ℝ) - α) := (one_lt_div hsub_pos).mpr (by linarith)
  have hs_gt1 : (1 : ℝ≥0∞) < s := (ENNReal.one_lt_ofReal.mpr hq0_gt1).trans_le hs
  have hs'_ne_top : s.conjExponent ≠ ∞ := by
    rw [ENNReal.conjExponent]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hs_gt1).ne'⟩
  have hs'_ge1 : (1 : ℝ≥0∞) ≤ s.conjExponent := by rw [ENNReal.conjExponent]; exact le_self_add
  refine ⟨by simpa using ENNReal.toReal_mono hs'_ne_top hs'_ge1, ?_, hp⟩
  have hanti : s.conjExponent ≤ (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))).conjExponent := by
    rw [ENNReal.conjExponent, ENNReal.conjExponent]; gcongr
  have hconj_val : (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))).conjExponent =
      ENNReal.ofReal ((n : ℝ) / α) := by
    have hhc : Real.HolderConjugate ((n : ℝ) / ((n : ℝ) - α)) ((n : ℝ) / α) := by
      rw [Real.holderConjugate_iff]
      exact ⟨hq0_gt1, by field_simp [hn_pos.ne', hsub_pos.ne', hα0.ne']; ring⟩
    exact hhc.ennrealOfReal.conjExponent_eq
  rw [hconj_val] at hanti
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hanti).trans_eq
    (ENNReal.toReal_ofReal (div_pos hn_pos hα0).le)

/-- Sobolev exponent inequalities $0 < q$, $1 \le p / s'$, and $1 < q / s'$ when $0 < \alpha < n$,
$1 \le s' \le p < n / \alpha$, and $1 / q = 1 / p - \alpha / n$. -/
theorem one_le_div_and_one_lt_div_of_sobolev {n : ℕ} {α p q s' : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hs'1 : 1 ≤ s') (hs'p : s' ≤ p)
    (hpnα : p < (n : ℝ) / α) (hq : 1 / q = 1 / p - α / (n : ℝ)) :
    0 < q ∧ 1 ≤ p / s' ∧ 1 < q / s' := by
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  have hp_pos : 0 < p := (zero_lt_one.trans_le hs'1).trans_le hs'p
  have hs'_pos : 0 < s' := zero_lt_one.trans_le hs'1
  have h1q_pos : 0 < 1 / q := by
    rw [hq, sub_pos]
    exact (div_lt_div_iff₀ hn_pos hp_pos).mpr (by have := (lt_div_iff₀ hα0).mp hpnα; linarith)
  have hq_pos : 0 < q := one_div_pos.mp h1q_pos
  have hp_lt_q : p < q :=
    (one_div_lt_one_div hq_pos hp_pos).mp (hq ▸ sub_lt_self _ (div_pos hα0 hn_pos))
  exact ⟨hq_pos, (one_le_div hs'_pos).mpr hs'p, (one_lt_div hs'_pos).mpr (hs'p.trans_lt hp_lt_q)⟩

/-- The homogeneous fractional integral operator $T_{\Omega,\alpha}$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def homogFracIntegral {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y ∂volume

/-- Definitional unfolding of `homogFracIntegral`. -/
theorem homogFracIntegral_def {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    homogFracIntegral Ω α f x =
      ∫ y, Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y ∂volume := rfl

/-- The Ding--Lu modified homogeneous fractional integral operator $\widetilde{T}_{\Omega,\alpha}$.
-/
@[expose] noncomputable def modifiedHomogFracIntegral {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y ∂volume

/-- Definitional unfolding of `modifiedHomogFracIntegral`. -/
theorem modifiedHomogFracIntegral_def {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    modifiedHomogFracIntegral Ω α f x =
      ∫ y, (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
          (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y ∂volume := rfl

end Papers.arxiv_2510_00426

end
