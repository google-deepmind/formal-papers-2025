module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicMaximal

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Weights, Hardy Kernel Operators, and Dyadic Box Operators on the Unit Disk

Foundational definitions and analytic APIs for one-weight $L^p(\omega)$ inequalities of integral
operators induced by Hardy kernels on $\mathbb{D} = \mathrm{ball}(0, 1) \subseteq \mathbb{C}$:
disk weights (`IsDiskWeight`), weighted measures (`weightedDiskMeasure`), dual
weights (`dualDiskWeight`), Euclidean doubling and reverse-doubling conditions
(`IsDoublingDiskMeasure`, `IsDoublingDiskWeight`, `HasReverseDoubling`), the
characteristic $[\omega]_{p,\alpha}$ (`hardyKernelWeightChar`), Hardy-kernel operators
(`hardyKernel`, `hardyKernelOp`, `weightedHardyKernelOp`), dyadic box and
maximal operators (`dyadicBoxOp`, `weightedDyadicBoxOp`,
`dyadicWeightedMaximalOp`), Sawyer's two-weight duality equivalences, and the Banach-space
`MeasureTheory.Lp` operator equivalence.

## Main declarations

* `IsDiskWeight`, `weightedDiskMeasure`, `dualDiskWeight`,
  `diskArea_carlesonSquare_rpow_le_weightedDiskMeasure_mul_dual`,
  `integrable_diskArea_of_memLp_weightedDiskMeasure`.
* `IsDoublingDiskMeasure`, `IsDoublingDiskWeight`,
  `isDoublingDiskMeasure_diskArea`, `quadraticDiskWeight`,
  `carlesonBottomHalf`, `HasReverseDoubling`,
  `hasReverseDoubling_iff_exists_topHalf_ge`.
* `hardyKernelWeightChar`, `weightedDiskMeasure_mul_dual_le_hardyKernelWeightChar`,
  `integrable_dualDiskWeight_of_hardyKernelWeightChar_lt_top`.
* `hardyKernel`, `hardyKernelOp`, `weightedHardyKernelOp`,
  `continuousOn_hardyKernelOp_ball`, `measurable_hardyKernelOp`.
* `dyadicBoxOp`, `weightedDyadicBoxOp`, `dyadicWeightedMaximalOp`,
  `ofReal_dyadicWeightedMaximalOp`.
* `IsBoundedHardyKernelOp`, `IsBoundedWeightedHardyKernelOp`,
  `IsBoundedDyadicBoxOp`, `IsBoundedWeightedDyadicBoxOp`,
  `isBoundedHardyKernelOp_iff_weighted`, `isBoundedDyadicBoxOp_iff_weighted`,
  `isBoundedHardyKernelOp_iff_exists_continuousLinearMap`.

## Source correspondence

* Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy
  kernels*, `arXiv:2504.09992v1`: Section 1 (Theorem 1.1), Section 2.1 (Sawyer's duality), and
  Section 2.2 (reverse doubling).
-/

public section

namespace Papers.arxiv_2504_09992

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Disk weights, weighted disk measures, and dual weights -/

private lemma ae_mem_ball_diskArea : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  simpa using ae_mem_ball_diskArea_restrict Set.univ

/-- A weight on the open unit disk `ball (0 : ℂ) 1` is a measurable function `ω : ℂ → ℝ` that is
strictly positive on `ball (0 : ℂ) 1` and integrable with respect to normalized area `diskArea`. -/
@[nolint defsWithUnderscore] def IsDiskWeight (ω : ℂ → ℝ) : Prop :=
  Measurable ω ∧ (∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) ∧ Integrable ω diskArea
lemma isDiskWeight_def (ω : ℂ → ℝ) :
    IsDiskWeight ω = (Measurable ω ∧ (∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) ∧ Integrable ω diskArea) :=
  by rfl
lemma isDiskWeight_iff {ω : ℂ → ℝ} :
    IsDiskWeight ω ↔ Measurable ω ∧ (∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) ∧ Integrable ω diskArea := by
  rfl

lemma IsDiskWeight.measurable {ω : ℂ → ℝ} (hω : IsDiskWeight ω) : Measurable ω := hω.1
lemma IsDiskWeight.forall_pos {ω : ℂ → ℝ} (hω : IsDiskWeight ω) :
    ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z := hω.2.1
lemma IsDiskWeight.pos {ω : ℂ → ℝ} (hω : IsDiskWeight ω) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ω z := hω.2.1 z hz
lemma IsDiskWeight.integrable {ω : ℂ → ℝ} (hω : IsDiskWeight ω) : Integrable ω diskArea := hω.2.2
lemma IsDiskWeight.ae_pos {ω : ℂ → ℝ} (hω : IsDiskWeight ω) : ∀ᵐ z ∂diskArea, 0 < ω z :=
  ae_mem_ball_diskArea.mono fun _ hz ↦ hω.pos hz
lemma IsDiskWeight.nonneg_ae {ω : ℂ → ℝ} (hω : IsDiskWeight ω) : 0 ≤ᵐ[diskArea] ω :=
  hω.ae_pos.mono fun _ hz ↦ hz.le

/-- The weighted area measure $|E|_\omega = \int_E \omega(z)\,dA(z)$ on the unit disk, defined as
`diskArea.withDensity (fun z ↦ ENNReal.ofReal (ω z))`. -/
@[nolint defsWithUnderscore] noncomputable def weightedDiskMeasure (ω : ℂ → ℝ) : Measure ℂ :=
  diskArea.withDensity (fun z ↦ ENNReal.ofReal (ω z))
lemma weightedDiskMeasure_def (ω : ℂ → ℝ) :
    weightedDiskMeasure ω = diskArea.withDensity (fun z ↦ ENNReal.ofReal (ω z)) := by rfl
lemma weightedDiskMeasure_apply (ω : ℂ → ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    weightedDiskMeasure ω s = ∫⁻ z in s, ENNReal.ofReal (ω z) ∂diskArea :=
  withDensity_apply _ hs

@[simp, grind =] lemma weightedDiskMeasure_restrict_ball (ω : ℂ → ℝ) :
    (weightedDiskMeasure ω).restrict (ball (0 : ℂ) 1) = weightedDiskMeasure ω := by
  rw [weightedDiskMeasure_def, restrict_withDensity isOpen_ball.measurableSet,
    diskArea_restrict_ball]

lemma ae_mem_ball_weightedDiskMeasure (ω : ℂ → ℝ) :
    ∀ᵐ z ∂weightedDiskMeasure ω, z ∈ ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le ae_mem_ball_diskArea

lemma weightedDiskMeasure_univ_eq {ω : ℂ → ℝ} (hω : IsDiskWeight ω) :
    weightedDiskMeasure ω Set.univ = ENNReal.ofReal (∫ z, ω z ∂diskArea) := by
  rw [weightedDiskMeasure_apply ω MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hω.integrable hω.nonneg_ae]

/-- For `IsDiskWeight ω`, `weightedDiskMeasure ω (ball 0 1)` is finite. -/
theorem weightedDiskMeasure_ball_lt_top {ω : ℂ → ℝ} (hω : IsDiskWeight ω) :
    weightedDiskMeasure ω (ball (0 : ℂ) 1) < ∞ :=
  (measure_mono (Set.subset_univ _)).trans_lt
    (weightedDiskMeasure_univ_eq hω ▸ ENNReal.ofReal_lt_top)

/-- Every disk weight induces a finite measure `weightedDiskMeasure ω` on `ℂ`. -/
theorem isFiniteMeasure_weightedDiskMeasure {ω : ℂ → ℝ} (hω : IsDiskWeight ω) :
    IsFiniteMeasure (weightedDiskMeasure ω) :=
  ⟨weightedDiskMeasure_univ_eq hω ▸ ENNReal.ofReal_lt_top⟩

/-- For any measurable `ω : ℂ → ℝ`, `weightedDiskMeasure ω` is `SigmaFinite`. -/
theorem sigmaFinite_weightedDiskMeasure {ω : ℂ → ℝ} (hω : Measurable ω) :
    SigmaFinite (weightedDiskMeasure ω) := by
  refine ⟨⟨{
    set := fun n ↦ {z : ℂ | ω z ≤ n}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hmeas : MeasurableSet {z : ℂ | ω z ≤ n} := measurableSet_le hω measurable_const
      rw [weightedDiskMeasure_apply ω hmeas]
      refine ((setLIntegral_mono' hmeas fun z (hz : ω z ≤ n) ↦
        ENNReal.ofReal_le_ofReal hz).trans_lt ?_)
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    spanning := Set.eq_univ_iff_forall.mpr fun z ↦
      let ⟨n, hn⟩ := exists_nat_ge (ω z); Set.mem_iUnion.mpr ⟨n, hn⟩ }⟩⟩

lemma toReal_weightedDiskMeasure_apply {ω : ℂ → ℝ} (hω : IsDiskWeight ω) {s : Set ℂ}
    (hs : MeasurableSet s) :
    (weightedDiskMeasure ω s).toReal = ∫ z in s, ω z ∂diskArea := by
  have hnn : 0 ≤ᵐ[diskArea.restrict s] ω := ae_mono Measure.restrict_le_self hω.nonneg_ae
  rw [weightedDiskMeasure_apply ω hs, ← ofReal_integral_eq_lintegral_ofReal
    hω.integrable.integrableOn hnn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Mutual absolute continuity of `weightedDiskMeasure ω` and `diskArea`: their `ae` filters
coincide whenever `ω` is measurable and strictly positive on `ball (0 : ℂ) 1`. -/
theorem ae_weightedDiskMeasure_eq {ω : ℂ → ℝ} (hω_meas : Measurable ω)
    (hω_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) :
    ae (weightedDiskMeasure ω) = ae diskArea := by
  refine Filter.ext fun s ↦ ?_
  change (∀ᵐ z ∂weightedDiskMeasure ω, z ∈ s) ↔ (∀ᵐ z ∂diskArea, z ∈ s)
  rw [weightedDiskMeasure_def, ae_withDensity_iff hω_meas.ennreal_ofReal]
  exact ⟨fun h ↦ (h.and ae_mem_ball_diskArea).mono fun z ⟨hz, hzb⟩ ↦
      hz (ENNReal.ofReal_pos.mpr (hω_pos z hzb)).ne',
    fun h ↦ h.mono fun _ hz _ ↦ hz⟩

/-- For any measurable `ω` strictly positive on `ball (0 : ℂ) 1`, `weightedDiskMeasure ω s = 0` iff
`diskArea s = 0`. -/
theorem weightedDiskMeasure_eq_zero_iff {ω : ℂ → ℝ} (hω_meas : Measurable ω)
    (hω_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {s : Set ℂ} :
    weightedDiskMeasure ω s = 0 ↔ diskArea s = 0 := by
  rw [← compl_mem_ae_iff, ae_weightedDiskMeasure_eq hω_meas hω_pos, compl_mem_ae_iff]

/-- Any set of positive `diskArea` has positive `weightedDiskMeasure ω` whenever `ω` is measurable
and strictly positive on `ball (0 : ℂ) 1`. -/
theorem weightedDiskMeasure_pos_of_diskArea_pos {ω : ℂ → ℝ} (hω_meas : Measurable ω)
    (hω_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {s : Set ℂ} (hs : 0 < diskArea s) :
    0 < weightedDiskMeasure ω s :=
  pos_iff_ne_zero.mpr ((weightedDiskMeasure_eq_zero_iff hω_meas hω_pos).not.mpr hs.ne')

/-- Every Carleson square of normalized arc length `0 < len ≤ 1` has strictly positive
`weightedDiskMeasure ω`. -/
theorem weightedDiskMeasure_carlesonSquare_pos {ω : ℂ → ℝ} (hω_meas : Measurable ω)
    (hω_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    0 < weightedDiskMeasure ω (carlesonSquare a len) :=
  weightedDiskMeasure_pos_of_diskArea_pos hω_meas hω_pos (diskArea_carlesonSquare_pos hlen0 hlen1)

lemma diskArea_carlesonTopHalf_pos {ρ a len : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    0 < diskArea (carlesonTopHalf ρ a len) := by
  rw [diskArea_carlesonTopHalf hρ0.le hρ1 hlen0.le hlen1, ENNReal.ofReal_pos,
    show len * ((1 - (1 - ρ) * len) ^ 2 - (1 - len) ^ 2) =
      ρ * len ^ 2 * (2 - (2 - ρ) * len) by ring]
  have : 0 < 2 - (2 - ρ) * len := by nlinarith
  positivity

/-- Every Carleson `ρ`-top half with `0 < ρ ≤ 1` and `0 < len ≤ 1` has strictly positive
`weightedDiskMeasure ω`. -/
theorem weightedDiskMeasure_carlesonTopHalf_pos {ω : ℂ → ℝ} (hω_meas : Measurable ω)
    (hω_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {ρ a len : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    0 < weightedDiskMeasure ω (carlesonTopHalf ρ a len) :=
  weightedDiskMeasure_pos_of_diskArea_pos hω_meas hω_pos
    (diskArea_carlesonTopHalf_pos hρ0 hρ1 hlen0 hlen1)

lemma aestronglyMeasurable_weightedDiskMeasure_iff {E : Type*} [TopologicalSpace E]
    {ω : ℂ → ℝ} (hω_meas : Measurable ω) (hω_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {f : ℂ → E} :
    AEStronglyMeasurable f (weightedDiskMeasure ω) ↔ AEStronglyMeasurable f diskArea := by
  have hae := ae_weightedDiskMeasure_eq hω_meas hω_pos
  exact ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, by rwa [EventuallyEq, ← hae]⟩,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, by rwa [EventuallyEq, hae]⟩⟩

lemma integral_weightedDiskMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : ℂ → ℝ} (hω_meas : Measurable ω) (hω_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ ω z) (g : ℂ → E) :
    ∫ z, g z ∂weightedDiskMeasure ω = ∫ z, ω z • g z ∂diskArea := by
  rw [weightedDiskMeasure_def, integral_withDensity_eq_integral_toReal_smul hω_meas.ennreal_ofReal
    (ae_mem_ball_diskArea.mono fun _ _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_mem_ball_diskArea.mono fun z hz ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hω_nn z hz)]

/-- The dual weight $\sigma(z) = \omega(z)^{1 - p'}$ associated with conjugate exponent `p'`. -/
@[nolint defsWithUnderscore]
noncomputable def dualDiskWeight (p' : ℝ) (ω : ℂ → ℝ) (z : ℂ) : ℝ := ω z ^ (1 - p')
lemma dualDiskWeight_def (p' : ℝ) (ω : ℂ → ℝ) (z : ℂ) :
    dualDiskWeight p' ω z = ω z ^ (1 - p') := by rfl
@[simp, grind =] lemma dualDiskWeight_apply (p' : ℝ) (ω : ℂ → ℝ) (z : ℂ) :
    dualDiskWeight p' ω z = ω z ^ (1 - p') := by rfl

lemma measurable_dualDiskWeight {p' : ℝ} {ω : ℂ → ℝ} (hω : Measurable ω) :
    Measurable (dualDiskWeight p' ω) := hω.pow_const (1 - p')

lemma dualDiskWeight_pos {p' : ℝ} {ω : ℂ → ℝ} (hω : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < dualDiskWeight p' ω z :=
  Real.rpow_pos_of_pos (hω z hz) (1 - p')

/-- Pointwise Sawyer conjugate-exponent identity `(ω^{1 - p'})^p * ω = ω^{1 - p'}` on `ball 0 1`. -/
theorem dualDiskWeight_rpow_mul {p p' : ℝ} (hp : p.HolderConjugate p') {ω : ℂ → ℝ}
    (hω : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (dualDiskWeight p' ω z) ^ p * ω z = dualDiskWeight p' ω z := by
  have hpos := hω z hz
  have hexp : (1 - p') * p + 1 = 1 - p' := by linarith [hp.symm.sub_one_mul_conj]
  rw [dualDiskWeight_def, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne', hexp]

/-- Pointwise Hölder factorization `ω(z)^{1/p} * σ(z)^{1/p'} = 1` on `ball 0 1`. -/
theorem rpow_mul_dualDiskWeight_rpow {p p' : ℝ} (hp : p.HolderConjugate p') {ω : ℂ → ℝ}
    (hω : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ω z ^ (1 / p) * (dualDiskWeight p' ω z) ^ (1 / p') = 1 := by
  have hpos := hω z hz
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp'0 : p' ≠ 0 := hp.symm.ne_zero
  have hexp : 1 / p + (1 - p') * (1 / p') = 0 := by
    have hinv := hp.inv_add_inv_eq_one; field_simp at hinv ⊢; linarith
  rw [dualDiskWeight_def, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, hexp, Real.rpow_zero]

/-- Involution of `dualDiskWeight` under Hölder conjugate exponents on `ball 0 1`:
`dualDiskWeight p (dualDiskWeight p' ω) z = ω z`. -/
theorem dualDiskWeight_dualDiskWeight {p p' : ℝ} (hp : p.HolderConjugate p') {ω : ℂ → ℝ}
    (hω : ∀ z ∈ ball (0 : ℂ) 1, 0 < ω z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dualDiskWeight p (dualDiskWeight p' ω) z = ω z := by
  have hpos := hω z hz
  have hexp : (1 - p') * (1 - p) = 1 := by
    nlinarith [hp.sub_one_mul_conj, hp.symm.sub_one_mul_conj, hp.inv_add_inv_eq_one,
      mul_inv_cancel₀ hp.ne_zero, mul_inv_cancel₀ hp.symm.ne_zero]
  rw [dualDiskWeight_def, dualDiskWeight_def, ← Real.rpow_mul hpos.le, hexp, Real.rpow_one]

/-- If `IsDiskWeight ω` and `dualDiskWeight p' ω` is `diskArea`-integrable, then
`IsDiskWeight (dualDiskWeight p' ω)`. -/
theorem IsDiskWeight.dualDiskWeight {p' : ℝ} {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hσ : Integrable (dualDiskWeight p' ω) diskArea) : IsDiskWeight (dualDiskWeight p' ω) :=
  ⟨measurable_dualDiskWeight hω.measurable, fun _ hz ↦ dualDiskWeight_pos hω.forall_pos hz, hσ⟩

/-- Hölder Carleson-box lower bound in `ℝ≥0∞`: for `IsDiskWeight ω` and `p.HolderConjugate p'`,
`(diskArea Q)^p ≤ |Q|_ω * |Q|_σ^{p - 1}` where `Q = carlesonSquare a len`. -/
theorem diskArea_carlesonSquare_rpow_le_weightedDiskMeasure_mul_dual {p p' : ℝ}
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (a len : ℝ) :
    (diskArea (carlesonSquare a len)) ^ p ≤
      weightedDiskMeasure ω (carlesonSquare a len) *
        (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) := by
  set Q := carlesonSquare a len
  have hp0 : 0 < p := hp.pos; have hp'0 : 0 < p' := hp.symm.pos
  let μ := diskArea.restrict Q
  let u : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ω z) ^ (1 / p)
  let v : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dualDiskWeight p' ω z) ^ (1 / p')
  have huv_eq : ∫⁻ _ in Q, (1 : ℝ≥0∞) ∂diskArea = ∫⁻ z, u z * v z ∂μ := by
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_carlesonSquare).mono fun z hz ↦ ?_)
    have hzb : z ∈ ball (0 : ℂ) 1 := carlesonSquare_subset_ball hz
    dsimp only [u, v]
    rw [ENNReal.ofReal_rpow_of_pos (hω.pos hzb),
      ENNReal.ofReal_rpow_of_pos (dualDiskWeight_pos hω.forall_pos hzb),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hω.pos hzb) _).le,
      rpow_mul_dualDiskWeight_rpow hp hω.forall_pos hzb, ENNReal.ofReal_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp (f := u) (g := v)
    (hω.measurable.ennreal_ofReal.pow_const (1 / p)).aemeasurable
    ((measurable_dualDiskWeight (p' := p') hω.measurable).ennreal_ofReal.pow_const
      (1 / p')).aemeasurable
  have hQ_le : diskArea Q ≤ (weightedDiskMeasure ω Q) ^ (1 / p) *
      (weightedDiskMeasure (dualDiskWeight p' ω) Q) ^ (1 / p') := by
    calc diskArea Q = ∫⁻ _ in Q, (1 : ℝ≥0∞) ∂diskArea := (setLIntegral_one Q).symm
      _ = ∫⁻ z, u z * v z ∂μ := huv_eq
      _ ≤ (∫⁻ z, u z ^ p ∂μ) ^ (1 / p) * (∫⁻ z, v z ^ p' ∂μ) ^ (1 / p') := hhold
      _ = (weightedDiskMeasure ω Q) ^ (1 / p) *
            (weightedDiskMeasure (dualDiskWeight p' ω) Q) ^ (1 / p') := by
        dsimp only [u, v, μ]
        simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
        rw [weightedDiskMeasure_apply _ measurableSet_carlesonSquare,
          weightedDiskMeasure_apply _ measurableSet_carlesonSquare]
  have hrpow := ENNReal.rpow_le_rpow hQ_le hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div, hp.div_conj_eq_sub_one]
    at hrpow

/-- If `IsDiskWeight ω`, `p.HolderConjugate p'`, and `Integrable (dualDiskWeight p' ω) diskArea`,
then every `f` in `L^p(weightedDiskMeasure ω)` is integrable with respect to `diskArea`. -/
theorem integrable_diskArea_of_memLp_weightedDiskMeasure {p p' : ℝ} (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (hσ : Integrable (dualDiskWeight p' ω) diskArea)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω)) :
    Integrable f diskArea := by
  have hp0 : 0 < p := hp.pos; have hp'0 : 0 < p' := hp.symm.pos
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hf_asm : AEStronglyMeasurable f diskArea :=
    (aestronglyMeasurable_weightedDiskMeasure_iff hω.measurable hω.forall_pos).mp
      hf.aestronglyMeasurable
  refine ⟨hf_asm, ?_⟩
  let u : ℂ → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ * ENNReal.ofReal (ω z) ^ (1 / p)
  let v : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dualDiskWeight p' ω z) ^ (1 / p')
  have heq : ∫⁻ z, ‖f z‖ₑ ∂diskArea = ∫⁻ z, u z * v z ∂diskArea := by
    refine lintegral_congr_ae (ae_mem_ball_diskArea.mono fun z hz ↦ ?_)
    dsimp only [u, v]
    rw [mul_assoc, ENNReal.ofReal_rpow_of_pos (hω.pos hz),
      ENNReal.ofReal_rpow_of_pos (dualDiskWeight_pos hω.forall_pos hz),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hω.pos hz) _).le,
      rpow_mul_dualDiskWeight_rpow hp hω.forall_pos hz, ENNReal.ofReal_one, mul_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq diskArea hp (f := u) (g := v)
    (hf_asm.eNorm.mul (hω.measurable.ennreal_ofReal.pow_const (1 / p)).aemeasurable)
    ((measurable_dualDiskWeight (p' := p') hω.measurable).ennreal_ofReal.pow_const
      (1 / p')).aemeasurable
  have hu_lt : ∫⁻ z, u z ^ p ∂diskArea < ∞ := by
    have hu_eq : ∫⁻ z, u z ^ p ∂diskArea = ∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskMeasure ω := by
      rw [weightedDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
        hω.measurable.ennreal_ofReal.aemeasurable (hf_asm.eNorm.pow_const p)]
      refine lintegral_congr fun z ↦ ?_
      dsimp [u]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
    have hl := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hl
    rw [hu_eq]; by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hl
    exact lt_irrefl _ hl
  have hv_lt : ∫⁻ z, v z ^ p' ∂diskArea < ∞ := by
    simp_rw [v, ← ENNReal.rpow_mul, one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
    exact (hasFiniteIntegral_iff_ofReal (hω.dualDiskWeight hσ).nonneg_ae).mp hσ.hasFiniteIntegral
  exact (heq.trans_le hhold).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_lt.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hv_lt.ne))

/-! ### 2. Doubling measures, doubling weights, and reverse doubling -/

/-- A measure `μ` on `ℂ` satisfies the Euclidean doubling condition on the unit disk if there exists
`C > 0` such that `μ (ball z (2 * r)) ≤ ENNReal.ofReal C * μ (ball z r)` for all `z ∈ ball 0 1`
and `r > 0`. -/
@[nolint defsWithUnderscore] def IsDoublingDiskMeasure (μ : Measure ℂ) : Prop :=
  ∃ C > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ∀ r > 0,
    μ (ball z (2 * r)) ≤ ENNReal.ofReal C * μ (ball z r)
lemma isDoublingDiskMeasure_def (μ : Measure ℂ) :
    IsDoublingDiskMeasure μ = (∃ C > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ∀ r > 0,
      μ (ball z (2 * r)) ≤ ENNReal.ofReal C * μ (ball z r)) := by rfl
lemma isDoublingDiskMeasure_iff {μ : Measure ℂ} :
    IsDoublingDiskMeasure μ ↔ ∃ C > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ∀ r > 0,
      μ (ball z (2 * r)) ≤ ENNReal.ofReal C * μ (ball z r) := by rfl

/-- A disk weight `ω` is a doubling weight if `IsDiskWeight ω` and `weightedDiskMeasure ω` satisfies
`IsDoublingDiskMeasure`. -/
@[nolint defsWithUnderscore] def IsDoublingDiskWeight (ω : ℂ → ℝ) : Prop :=
  IsDiskWeight ω ∧ IsDoublingDiskMeasure (weightedDiskMeasure ω)
lemma isDoublingDiskWeight_def (ω : ℂ → ℝ) :
    IsDoublingDiskWeight ω = (IsDiskWeight ω ∧ IsDoublingDiskMeasure (weightedDiskMeasure ω)) :=
  by rfl
lemma isDoublingDiskWeight_iff {ω : ℂ → ℝ} :
    IsDoublingDiskWeight ω ↔ IsDiskWeight ω ∧ IsDoublingDiskMeasure (weightedDiskMeasure ω) := by
  rfl

private lemma pi_inv_mul_volume_ball (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal Real.pi⁻¹ * volume (ball w r) = ENNReal.ofReal (r ^ 2) := by
  rw [_root_.Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, mul_comm (ENNReal.ofReal (r ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_pos.ne',
    ENNReal.ofReal_one, one_mul]

/-- Normalized area measure `diskArea` on `ball (0 : ℂ) 1` satisfies `IsDoublingDiskMeasure` (with
doubling constant `16`). -/
theorem isDoublingDiskMeasure_diskArea : IsDoublingDiskMeasure diskArea := by
  refine ⟨16, by norm_num, fun z hz r hr ↦ ?_⟩
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set ρ : ℝ := min (r / 2) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ_le_r : 2 * ρ ≤ r := by linarith [min_le_left (r / 2) (1 / 2)]
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_right (r / 2) (1 / 2)
  let w : ℂ := if ‖z‖ ≤ 1 - ρ then z else (((1 - ρ) / ‖z‖ : ℝ) : ℂ) * z
  have hsub : ball w ρ ⊆ ball z r ∧ ball w ρ ⊆ ball (0 : ℂ) 1 := by
    dsimp [w]; split_ifs with hle
    · refine ⟨ball_subset_ball (by linarith), fun u hu ↦ mem_ball_zero_iff.mpr ?_⟩
      exact (norm_le_insert' u z).trans_lt
        ((add_lt_add_of_le_of_lt hle (mem_ball_iff_norm.mp hu)).trans_eq (by ring))
    · push Not at hle
      have hzn0 : 0 < ‖z‖ := by linarith
      have h1ρ : 0 < 1 - ρ := by linarith
      have hwnorm : ‖(((1 - ρ) / ‖z‖ : ℝ) : ℂ) * z‖ = 1 - ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hzn0.ne']
      have hwz : ‖(((1 - ρ) / ‖z‖ : ℝ) : ℂ) * z - z‖ < ρ := by
        have hdiff : (((1 - ρ) / ‖z‖ : ℝ) : ℂ) * z - z =
            (((1 - ρ - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hzn0.ne']
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hzn0,
          div_mul_cancel₀ _ hzn0.ne', abs_of_neg (by linarith)]
        linarith
      refine ⟨fun u hu ↦ mem_ball_iff_norm.mpr ?_, fun u hu ↦ mem_ball_zero_iff.mpr ?_⟩
      · exact (norm_sub_le_norm_sub_add_norm_sub u _ z).trans_lt
          ((add_lt_add (mem_ball_iff_norm.mp hu) hwz).trans_le (by linarith))
      · exact (norm_le_insert' u _).trans_lt
          ((add_lt_add_of_le_of_lt hwnorm.le (mem_ball_iff_norm.mp hu)).trans_eq (by ring))
  have hlower : ENNReal.ofReal (ρ ^ 2) ≤ diskArea (ball z r) := by
    have hvol_w : diskArea (ball w ρ) = ENNReal.ofReal (ρ ^ 2) := by
      rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hsub.2, pi_inv_mul_volume_ball w hρ_pos.le]
    exact hvol_w ▸ measure_mono hsub.1
  rcases le_or_gt r 1 with hr1 | hr1
  · have hρ_eq : ρ = r / 2 := min_eq_left (by linarith)
    have hupper : diskArea (ball z (2 * r)) ≤ ENNReal.ofReal ((2 * r) ^ 2) := by
      rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet]
      exact (mul_le_mul_right (measure_mono Set.inter_subset_left) _).trans_eq
        (pi_inv_mul_volume_ball z (by positivity))
    calc diskArea (ball z (2 * r)) ≤ ENNReal.ofReal ((2 * r) ^ 2) := hupper
      _ = ENNReal.ofReal 16 * ENNReal.ofReal (ρ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num), hρ_eq]; congr 1; ring
      _ ≤ ENNReal.ofReal 16 * diskArea (ball z r) := mul_le_mul_right hlower _
  · have hρ_eq : ρ = 1 / 2 := min_eq_right (by linarith)
    calc diskArea (ball z (2 * r)) ≤ diskArea Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal (ρ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num), hρ_eq, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ ≤ ENNReal.ofReal 16 * diskArea (ball z r) := mul_le_mul_right hlower _

/-- Any measurable function pinched between two positive constants `0 < m ≤ ω z ≤ M` on `ball 0 1`
is a doubling disk weight. -/
theorem isDoublingDiskWeight_of_bdd {ω : ℂ → ℝ} (hω_meas : Measurable ω) {m M : ℝ}
    (hm : 0 < m) (hbdd : ∀ z ∈ ball (0 : ℂ) 1, m ≤ ω z ∧ ω z ≤ M) :
    IsDoublingDiskWeight ω := by
  have hM_pos : 0 < M := hm.trans_le ((hbdd 0 (mem_ball_self one_pos)).1.trans
    (hbdd 0 (mem_ball_self one_pos)).2)
  have hω : IsDiskWeight ω := ⟨hω_meas, fun z hz ↦ hm.trans_le (hbdd z hz).1,
    Integrable.of_bound hω_meas.aestronglyMeasurable M (ae_mem_ball_diskArea.mono fun z hz ↦ by
      rw [Real.norm_of_nonneg (hm.le.trans (hbdd z hz).1)]; exact (hbdd z hz).2)⟩
  obtain ⟨C, hC_pos, hC⟩ := isDoublingDiskMeasure_diskArea
  refine ⟨hω, ⟨M * C / m, by positivity, fun z hz r hr ↦ ?_⟩⟩
  have hpinch : ∀ s : Set ℂ, MeasurableSet s →
      ENNReal.ofReal m * diskArea s ≤ weightedDiskMeasure ω s ∧
        weightedDiskMeasure ω s ≤ ENNReal.ofReal M * diskArea s := fun s hs ↦ by
    rw [weightedDiskMeasure_apply ω hs, ← setLIntegral_const, ← setLIntegral_const]
    have hae_s : ∀ᵐ u ∂diskArea.restrict s, u ∈ ball (0 : ℂ) 1 :=
      ae_mono Measure.restrict_le_self ae_mem_ball_diskArea
    exact ⟨lintegral_mono_ae (hae_s.mono fun u hu ↦ ENNReal.ofReal_le_ofReal (hbdd u hu).1),
      lintegral_mono_ae (hae_s.mono fun u hu ↦ ENNReal.ofReal_le_ofReal (hbdd u hu).2)⟩
  calc weightedDiskMeasure ω (ball z (2 * r))
      ≤ ENNReal.ofReal M * diskArea (ball z (2 * r)) := (hpinch _ isOpen_ball.measurableSet).2
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * diskArea (ball z r)) :=
        mul_le_mul_right (hC z hz r hr) _
    _ = ENNReal.ofReal (M * C / m) * (ENNReal.ofReal m * diskArea (ball z r)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hM_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
    _ ≤ ENNReal.ofReal (M * C / m) * weightedDiskMeasure ω (ball z r) :=
        mul_le_mul_right (hpinch _ isOpen_ball.measurableSet).1 _

/-- Concrete non-constant radial weight $\omega_{\mathrm{quad}}(z) = 1 + \|z\|^2$ on the disk. -/
@[nolint defsWithUnderscore] noncomputable def quadraticDiskWeight (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2
lemma quadraticDiskWeight_def (z : ℂ) : quadraticDiskWeight z = 1 + ‖z‖ ^ 2 := by rfl
@[simp, grind =] lemma quadraticDiskWeight_apply (z : ℂ) :
    quadraticDiskWeight z = 1 + ‖z‖ ^ 2 := by rfl

/-- `quadraticDiskWeight` is genuinely non-constant on `ball (0 : ℂ) 1`. -/
theorem quadraticDiskWeight_zero_ne_half :
    quadraticDiskWeight 0 ≠ quadraticDiskWeight (1 / 2 : ℂ) := by simp

/-- `quadraticDiskWeight` is a doubling weight on `ball (0 : ℂ) 1`. -/
theorem isDoublingDiskWeight_quadraticDiskWeight : IsDoublingDiskWeight quadraticDiskWeight := by
  refine isDoublingDiskWeight_of_bdd (measurable_const.add (measurable_norm.pow_const 2))
    (m := 1) (M := 2) one_pos fun z hz ↦ ?_
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact ⟨by dsimp [quadraticDiskWeight]; linarith [sq_nonneg ‖z‖],
    by dsimp [quadraticDiskWeight]; nlinarith [norm_nonneg z]⟩

/-- For every `1 < p'`, the dual weight `dualDiskWeight p' quadraticDiskWeight` is also a doubling
weight on `ball (0 : ℂ) 1`. -/
theorem isDoublingDiskWeight_dualDiskWeight_quadraticDiskWeight {p' : ℝ} (hp' : 1 < p') :
    IsDoublingDiskWeight (dualDiskWeight p' quadraticDiskWeight) := by
  refine isDoublingDiskWeight_of_bdd
    (measurable_dualDiskWeight (measurable_const.add (measurable_norm.pow_const 2)))
    (m := (2 : ℝ) ^ (1 - p')) (M := 1) (by positivity) fun z hz ↦ ?_
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlo : 1 ≤ quadraticDiskWeight z := by dsimp [quadraticDiskWeight]; linarith [sq_nonneg ‖z‖]
  have hhi : quadraticDiskWeight z ≤ 2 := by dsimp [quadraticDiskWeight]; nlinarith [norm_nonneg z]
  rw [dualDiskWeight_def]
  exact ⟨Real.rpow_le_rpow_of_nonpos (by positivity) hhi (by linarith),
    (Real.rpow_le_rpow_of_nonpos zero_lt_one hlo (by linarith)).trans_eq (Real.one_rpow _)⟩

/-- The Carleson bottom half $B_I = \{z \in \mathbb{D} : z / |z| \in I,\; 1 - |I| / 2 < |z| < 1\}$
associated with `circleArc a len`. -/
@[nolint defsWithUnderscore] def carlesonBottomHalf (a len : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - len / 2 < ‖z‖}
lemma carlesonBottomHalf_def (a len : ℝ) :
    carlesonBottomHalf a len =
      {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - len / 2 < ‖z‖} := by rfl
@[simp, grind =] lemma mem_carlesonBottomHalf_iff {a len : ℝ} {z : ℂ} :
    z ∈ carlesonBottomHalf a len ↔
      z ∈ ball (0 : ℂ) 1 ∧ argProj z ∈ circleArc a len ∧ 1 - len / 2 < ‖z‖ := by rfl

lemma measurableSet_carlesonBottomHalf {a len : ℝ} : MeasurableSet (carlesonBottomHalf a len) :=
  isOpen_ball.measurableSet.inter <| (measurable_argProj measurableSet_circleArc).inter
    (measurableSet_lt measurable_const measurable_norm)

lemma carlesonBottomHalf_subset_carlesonSquare {a len : ℝ} :
    carlesonBottomHalf a len ⊆ carlesonSquare a len := by
  intro z ⟨hzb, hza, hzr⟩
  rcases le_or_gt len 0 with hlen | hlen
  · rw [circleArc_empty_of_nonpos hlen] at hza; exact hza.elim
  · exact ⟨hzb, hza, by linarith⟩

lemma disjoint_carlesonBottomHalf_carlesonTopHalf_half (a len : ℝ) :
    Disjoint (carlesonBottomHalf a len) (carlesonTopHalf (1 / 2) a len) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, hb⟩ ⟨_, _, ht, _⟩ ↦ by linarith

/-- Measure decomposition of `carlesonSquare a len` into `carlesonBottomHalf a len` and
`carlesonTopHalf (1 / 2) a len` under `weightedDiskMeasure ω`. -/
theorem weightedDiskMeasure_carlesonSquare_eq_bottom_add_top (ω : ℂ → ℝ) (a len : ℝ) :
    weightedDiskMeasure ω (carlesonSquare a len) =
      weightedDiskMeasure ω (carlesonBottomHalf a len) +
        weightedDiskMeasure ω (carlesonTopHalf (1 / 2) a len) := by
  rw [← measure_union (disjoint_carlesonBottomHalf_carlesonTopHalf_half a len)
    measurableSet_carlesonTopHalf]
  refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine (withDensity_absolutelyContinuous _ _) (measure_mono_null
      (t := {z ∈ ball (0 : ℂ) 1 | 1 - ‖z‖ = len / 2}) (fun z ⟨hzQ, hnot⟩ ↦ ?_)
      (diskArea_one_sub_norm_eq_zero (len / 2)))
    simp only [Set.mem_union, mem_carlesonBottomHalf_iff, mem_carlesonTopHalf_iff, not_or,
      not_and] at hnot
    have h1 := hnot.1 hzQ.1 hzQ.2.1
    have h2 : ¬ ((1 - 1 / 2 : ℝ) * len < 1 - ‖z‖) := fun hlt ↦ hnot.2 hzQ.1 hzQ.2.1 hlt hzQ.2.2
    exact ⟨hzQ.1, by linarith⟩
  · exact measure_mono_null (t := ∅)
      (fun _ ⟨hBT, hnotQ⟩ ↦ (hnotQ (Set.union_subset carlesonBottomHalf_subset_carlesonSquare
        carlesonTopHalf_subset_carlesonSquare hBT)).elim) measure_empty

/-- A disk weight `ω` satisfies the reverse doubling condition on the unit disk if there exists
`δ < 1` such that `|B_I|_ω / |Q_I|_ω < δ` for all circle arcs of normalized length `0 < len ≤ 1`. -/
@[nolint defsWithUnderscore] def HasReverseDoubling (ω : ℂ → ℝ) : Prop :=
  IsDiskWeight ω ∧ ∃ δ < (1 : ℝ), ∀ a len : ℝ, 0 < len → len ≤ 1 →
    (weightedDiskMeasure ω (carlesonBottomHalf a len)).toReal /
      (weightedDiskMeasure ω (carlesonSquare a len)).toReal < δ
lemma hasReverseDoubling_def (ω : ℂ → ℝ) :
    HasReverseDoubling ω = (IsDiskWeight ω ∧ ∃ δ < (1 : ℝ), ∀ a len : ℝ, 0 < len → len ≤ 1 →
      (weightedDiskMeasure ω (carlesonBottomHalf a len)).toReal /
        (weightedDiskMeasure ω (carlesonSquare a len)).toReal < δ) := by rfl
lemma hasReverseDoubling_iff {ω : ℂ → ℝ} :
    HasReverseDoubling ω ↔ IsDiskWeight ω ∧ ∃ δ < (1 : ℝ), ∀ a len : ℝ, 0 < len → len ≤ 1 →
      (weightedDiskMeasure ω (carlesonBottomHalf a len)).toReal /
        (weightedDiskMeasure ω (carlesonSquare a len)).toReal < δ := by rfl

/-- Equivalent `ℝ≥0∞` top-half characterization of `HasReverseDoubling`: `HasReverseDoubling ω`
holds if and only if `IsDiskWeight ω` and there exists `c > 0` with
`ENNReal.ofReal c * |Q_I|_ω ≤ |T_{1/2}(I)|_ω` for all `a` and `0 < len ≤ 1`. -/
theorem hasReverseDoubling_iff_exists_topHalf_ge {ω : ℂ → ℝ} :
    HasReverseDoubling ω ↔ IsDiskWeight ω ∧ ∃ c > (0 : ℝ), ∀ a len : ℝ, 0 < len → len ≤ 1 →
      ENNReal.ofReal c * weightedDiskMeasure ω (carlesonSquare a len) ≤
        weightedDiskMeasure ω (carlesonTopHalf (1 / 2) a len) := by
  refine and_congr_right fun hω ↦ ?_
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have hQ_tr : ∀ {a len : ℝ}, 0 < len → len ≤ 1 →
      0 < (weightedDiskMeasure ω (carlesonSquare a len)).toReal ∧
        (weightedDiskMeasure ω (carlesonSquare a len)).toReal =
          (weightedDiskMeasure ω (carlesonBottomHalf a len)).toReal +
            (weightedDiskMeasure ω (carlesonTopHalf (1 / 2) a len)).toReal :=
    fun {a len} hlen0 hlen1 ↦
      ⟨ENNReal.toReal_pos (weightedDiskMeasure_carlesonSquare_pos hω.measurable hω.forall_pos
        hlen0 hlen1).ne' (measure_ne_top _ _), by
        rw [weightedDiskMeasure_carlesonSquare_eq_bottom_add_top ω a len,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]⟩
  constructor
  · rintro ⟨δ, hδ, hbd⟩
    refine ⟨1 - δ, sub_pos.mpr hδ, fun a len hlen0 hlen1 ↦ ?_⟩
    obtain ⟨hQ_pos, hdecomp⟩ := hQ_tr (a := a) hlen0 hlen1
    have hB_lt := (div_lt_iff₀ hQ_pos).mp (hbd a len hlen0 hlen1)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (weightedDiskMeasure ω) (carlesonSquare a len)),
      ← ENNReal.ofReal_toReal (measure_ne_top (weightedDiskMeasure ω)
        (carlesonTopHalf (1 / 2) a len)), ← ENNReal.ofReal_mul (sub_pos.mpr hδ).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rintro ⟨c, hc_pos, htop⟩
    refine ⟨1 - c / 2, by linarith, fun a len hlen0 hlen1 ↦ ?_⟩
    obtain ⟨hQ_pos, hdecomp⟩ := hQ_tr (a := a) hlen0 hlen1
    have hm := ENNReal.toReal_mono (measure_ne_top _ _) (htop a len hlen0 hlen1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at hm
    rw [div_lt_iff₀ hQ_pos]; nlinarith

/-! ### 3. The one-weight Hardy-kernel characteristic $[\omega]_{p,\alpha}$ -/

/-- The one-weight Hardy-kernel characteristic
$[\omega]_{p,\alpha} = \sup_{I \subseteq \mathbb{T}}
|Q_I|_\omega |Q_I|_\sigma^{p - 1} / |Q_I|^{p\alpha / 2}$ valued in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def hardyKernelWeightChar (p p' α : ℝ) (ω : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1),
    weightedDiskMeasure ω (carlesonSquare a len) *
      (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) /
      (diskArea (carlesonSquare a len)) ^ (p * α / 2)
lemma hardyKernelWeightChar_def (p p' α : ℝ) (ω : ℂ → ℝ) :
    hardyKernelWeightChar p p' α ω =
      ⨆ (a : ℝ) (len : ℝ) (_ : 0 < len) (_ : len ≤ 1),
        weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) /
          (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by rfl

/-- Carleson-box bound controlled by `hardyKernelWeightChar p p' α ω`. -/
theorem weightedDiskMeasure_mul_dual_le_hardyKernelWeightChar (p p' α : ℝ) (ω : ℂ → ℝ)
    (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    weightedDiskMeasure ω (carlesonSquare a len) *
      (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
      hardyKernelWeightChar p p' α ω * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
  set Q := carlesonSquare a len; set D := (diskArea Q) ^ (p * α / 2)
  have hQ0 : 0 < diskArea Q := diskArea_carlesonSquare_pos hlen0 hlen1
  have hQtop : diskArea Q ≠ ∞ := measure_ne_top diskArea Q
  have hle : weightedDiskMeasure ω Q *
      (weightedDiskMeasure (dualDiskWeight p' ω) Q) ^ (p - 1) / D ≤
      hardyKernelWeightChar p p' α ω := by
    rw [hardyKernelWeightChar_def]
    exact le_iSup₂_of_le a len (le_iSup₂_of_le hlen0 hlen1 le_rfl)
  calc weightedDiskMeasure ω Q * (weightedDiskMeasure (dualDiskWeight p' ω) Q) ^ (p - 1)
      = (weightedDiskMeasure ω Q *
          (weightedDiskMeasure (dualDiskWeight p' ω) Q) ^ (p - 1) / D) * D :=
        (ENNReal.div_mul_cancel (ENNReal.rpow_pos hQ0 hQtop).ne'
          (ENNReal.rpow_ne_top_of_ne_zero hQ0.ne' hQtop)).symm
    _ ≤ hardyKernelWeightChar p p' α ω * D := by gcongr

/-- Upper-bound characterization of `hardyKernelWeightChar p p' α ω ≤ C`. -/
theorem hardyKernelWeightChar_le_iff {p p' α : ℝ} {ω : ℂ → ℝ} {C : ℝ≥0∞} :
    hardyKernelWeightChar p p' α ω ≤ C ↔
      ∀ a len : ℝ, 0 < len → len ≤ 1 →
        weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
          C * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
  refine ⟨fun hC a len hlen0 hlen1 ↦
    (weightedDiskMeasure_mul_dual_le_hardyKernelWeightChar p p' α ω a hlen0 hlen1).trans
      (by gcongr), fun h ↦ ?_⟩
  rw [hardyKernelWeightChar_def]
  refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ ?_
  have hQ0 : 0 < diskArea (carlesonSquare a len) := diskArea_carlesonSquare_pos hlen0 hlen1
  have hQtop : diskArea (carlesonSquare a len) ≠ ∞ := measure_ne_top diskArea _
  rw [ENNReal.div_le_iff (ENNReal.rpow_pos hQ0 hQtop).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hQ0.ne' hQtop)]
  exact h a len hlen0 hlen1

/-- Finiteness `hardyKernelWeightChar p p' α ω < ∞` (`1 < p`) implies `diskArea`-integrability of
`dualDiskWeight p' ω` via the full-disk Carleson box `carlesonSquare 0 1 = ball 0 1`. -/
theorem integrable_dualDiskWeight_of_hardyKernelWeightChar_lt_top {p p' α : ℝ} (hp : 1 < p)
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (hchar : hardyKernelWeightChar p p' α ω < ∞) :
    Integrable (dualDiskWeight p' ω) diskArea := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hbd := weightedDiskMeasure_mul_dual_le_hardyKernelWeightChar p p' α ω 0 one_pos le_rfl
  rw [carlesonSquare_len_one 0, diskArea_ball, ENNReal.one_rpow, mul_one] at hbd
  have hlt := hbd.trans_lt hchar
  have hω_pos : weightedDiskMeasure ω (ball (0 : ℂ) 1) ≠ 0 :=
    (weightedDiskMeasure_pos_of_diskArea_pos hω.measurable hω.forall_pos
      (by rw [diskArea_ball]; exact one_pos)).ne'
  have hσ_lt : weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1) < ∞ := by
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.top_rpow_of_pos hp1,
      ENNReal.mul_top hω_pos] at hlt
    exact lt_irrefl _ hlt
  rw [weightedDiskMeasure_apply _ isOpen_ball.measurableSet, diskArea_restrict_ball] at hσ_lt
  exact ⟨(measurable_dualDiskWeight hω.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_mem_ball_diskArea.mono fun _ hz ↦ (dualDiskWeight_pos hω.forall_pos hz).le)).mpr hσ_lt⟩

/-- Finiteness `hardyKernelWeightChar p p' α ω < ∞` (`1 < p`) implies
`IsDiskWeight (dualDiskWeight p' ω)`. -/
theorem isDiskWeight_dualDiskWeight_of_hardyKernelWeightChar_lt_top {p p' α : ℝ} (hp : 1 < p)
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (hchar : hardyKernelWeightChar p p' α ω < ∞) :
    IsDiskWeight (dualDiskWeight p' ω) :=
  hω.dualDiskWeight (integrable_dualDiskWeight_of_hardyKernelWeightChar_lt_top hp hω hchar)

/-! ### 4. Hardy kernel and integral operators $K_\alpha$, $K_{\alpha,\sigma}$ -/

/-- The Hardy reproducing-type kernel $\mathcal{K}_\alpha(z, w) = ((1 - z\overline{w})^\alpha)^{-1}$
on the unit disk. -/
@[nolint defsWithUnderscore]
noncomputable def hardyKernel (α : ℝ) (z w : ℂ) : ℂ := ((1 - z * star w) ^ (α : ℂ))⁻¹
lemma hardyKernel_def (α : ℝ) (z w : ℂ) :
    hardyKernel α z w = ((1 - z * star w) ^ (α : ℂ))⁻¹ := by rfl
@[simp, grind =] lemma hardyKernel_zero_left (α : ℝ) (w : ℂ) : hardyKernel α 0 w = 1 := by
  simp [hardyKernel_def]
@[simp, grind =] lemma hardyKernel_zero_right (α : ℝ) (z : ℂ) : hardyKernel α z 0 = 1 := by
  simp [hardyKernel_def]
lemma hardyKernel_eq_cpow_neg (α : ℝ) (z w : ℂ) :
    hardyKernel α z w = (1 - z * star w) ^ (-(α : ℂ)) := by
  rw [hardyKernel_def, Complex.cpow_neg]

/-- Positive real part `0 < (1 - z * star w).re` for `z ∈ ball 0 1` and `w ∈ closedBall 0 1`. -/
lemma re_one_sub_mul_star_pos {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) : 0 < (1 - z * star w).re := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hwn : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hprod : ‖z * star w‖ < 1 := by rw [norm_mul, norm_star]; nlinarith [norm_nonneg z]
  have hre : (z * star w).re ≤ ‖z * star w‖ := Complex.re_le_norm _
  simp only [sub_re, one_re]; linarith

private lemma one_sub_mul_star_mem_slitPlane {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) : 1 - z * star w ∈ Complex.slitPlane :=
  Or.inl (re_one_sub_mul_star_pos hz hw)

private lemma one_sub_mul_star_ne_zero {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) : 1 - z * star w ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_star_mem_slitPlane hz hw)

/-- Norm formula `‖hardyKernel α z w‖ = ‖1 - z * star w‖ ^ (-α)` for `z, w ∈ ball (0 : ℂ) 1`. -/
theorem norm_hardyKernel_of_mem_ball {α : ℝ} {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : ‖hardyKernel α z w‖ = ‖1 - z * star w‖ ^ (-α) := by
  rw [hardyKernel_eq_cpow_neg,
    Complex.norm_cpow_of_ne_zero (one_sub_mul_star_ne_zero hz (ball_subset_closedBall hw))]
  simp

/-- Lower and upper norm bounds `(1 + ‖z‖) ^ (-α) ≤ ‖hardyKernel α z w‖ ≤ (1 - ‖z‖) ^ (-α)` for
`0 ≤ α` and `z, w ∈ ball (0 : ℂ) 1`. -/
theorem norm_hardyKernel_bounds {α : ℝ} (hα : 0 ≤ α) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    (1 + ‖z‖) ^ (-α) ≤ ‖hardyKernel α z w‖ ∧ ‖hardyKernel α z w‖ ≤ (1 - ‖z‖) ^ (-α) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzw : ‖z * star w‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg z) hwn.le
  have hlo : 1 - ‖z‖ ≤ ‖1 - z * star w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * star w); rw [norm_one] at h; linarith
  have hhi : ‖1 - z * star w‖ ≤ 1 + ‖z‖ :=
    (norm_sub_le (1 : ℂ) (z * star w)).trans (by rw [norm_one]; linarith)
  have hpos_sub : 0 < 1 - ‖z‖ := sub_pos.mpr hzn
  rw [norm_hardyKernel_of_mem_ball hz hw]
  exact ⟨Real.rpow_le_rpow_of_nonpos (hpos_sub.trans_le hlo) hhi (neg_nonpos.mpr hα),
    Real.rpow_le_rpow_of_nonpos hpos_sub hlo (neg_nonpos.mpr hα)⟩

/-- Joint continuity of `(z, w) ↦ hardyKernel α z w` on `ball 0 1 ×ˢ closedBall 0 1`. -/
theorem continuousOn_hardyKernel_prod (α : ℝ) :
    ContinuousOn (fun p : ℂ × ℂ ↦ hardyKernel α p.1 p.2)
      (ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  simp_rw [hardyKernel_eq_cpow_neg]
  refine ContinuousOn.cpow_const ?_ fun p hp ↦ one_sub_mul_star_mem_slitPlane hp.1 hp.2
  exact continuousOn_const.sub (continuousOn_fst.mul (continuous_star.comp_continuousOn
    continuousOn_snd))

/-- Continuity of `z ↦ hardyKernel α z w` on `ball (0 : ℂ) 1` for `w ∈ closedBall (0 : ℂ) 1`. -/
theorem continuousOn_hardyKernel_left (α : ℝ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    ContinuousOn (fun z ↦ hardyKernel α z w) (ball (0 : ℂ) 1) :=
  (continuousOn_hardyKernel_prod α).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hz ↦ ⟨hz, hw⟩

/-- Continuity of `w ↦ hardyKernel α z w` on `closedBall (0 : ℂ) 1` for `z ∈ ball (0 : ℂ) 1`. -/
theorem continuousOn_hardyKernel_right (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun w ↦ hardyKernel α z w) (closedBall (0 : ℂ) 1) :=
  (continuousOn_hardyKernel_prod α).comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hw ↦ ⟨hz, hw⟩

/-- Global joint measurability of `(z, w) ↦ hardyKernel α z w` on `ℂ × ℂ`. -/
theorem measurable_hardyKernel_uncurry (α : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦ hardyKernel α p.1 p.2) := by
  have hg : Measurable (fun p : ℂ × ℂ ↦ 1 - p.1 * star p.2) :=
    measurable_const.sub (measurable_fst.mul (continuous_star.measurable.comp measurable_snd))
  have hcpow : Measurable (fun u : ℂ ↦ u ^ (α : ℂ)) := by
    rw [show (fun u : ℂ ↦ u ^ (α : ℂ)) = fun u : ℂ ↦ if u = 0 then if (α : ℂ) = 0 then 1 else 0
      else Complex.exp (Complex.log u * (α : ℂ)) from funext fun u ↦ Complex.cpow_def u (α : ℂ)]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (Complex.measurable_log.mul measurable_const))
  exact (hcpow.comp hg).inv
lemma measurable_hardyKernel_right (α : ℝ) (z : ℂ) : Measurable (hardyKernel α z) :=
  (measurable_hardyKernel_uncurry α).comp (measurable_const.prodMk measurable_id)
lemma measurable_hardyKernel_left (α : ℝ) (w : ℂ) : Measurable (fun z ↦ hardyKernel α z w) :=
  (measurable_hardyKernel_uncurry α).comp (measurable_id.prodMk measurable_const)

/-- The Hardy-kernel integral operator
$(K_\alpha f)(z) = \int_{\mathbb{D}} f(w) \mathcal{K}_\alpha(z, w)\,dA(w)$. -/
@[nolint defsWithUnderscore] noncomputable def hardyKernelOp (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, f w * hardyKernel α z w ∂diskArea
lemma hardyKernelOp_def (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    hardyKernelOp α f z = ∫ w, f w * hardyKernel α z w ∂diskArea := by rfl
@[simp, grind =] lemma hardyKernelOp_zero (α : ℝ) (z : ℂ) : hardyKernelOp α 0 z = 0 := by
  simp [hardyKernelOp_def]

/-- The weighted Hardy-kernel integral operator
$(K_{\alpha,\sigma} f)(z) = \int_{\mathbb{D}} f(w) \mathcal{K}_\alpha(z, w) \sigma(w)\,dA(w)$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedHardyKernelOp (α : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, f w * hardyKernel α z w * (σ w : ℂ) ∂diskArea
lemma weightedHardyKernelOp_def (α : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    weightedHardyKernelOp α σ f z = ∫ w, f w * hardyKernel α z w * (σ w : ℂ) ∂diskArea := by rfl
@[simp, grind =] lemma weightedHardyKernelOp_zero (α : ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    weightedHardyKernelOp α σ 0 z = 0 := by simp [weightedHardyKernelOp_def]

/-- Identity `K_{α,σ} f = K_α (σ f)` pointwise on `ℂ`. -/
theorem weightedHardyKernelOp_eq_hardyKernelOp_mul (α : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    weightedHardyKernelOp α σ f z = hardyKernelOp α (fun w ↦ (σ w : ℂ) * f w) z := by
  simp only [weightedHardyKernelOp_def, hardyKernelOp_def]; congr 1 with w; ring

/-- For fixed `z ∈ ball (0 : ℂ) 1`, `w ↦ f w * hardyKernel α z w` is `diskArea`-integrable iff `f`
is `diskArea`-integrable. -/
theorem integrable_mul_hardyKernel_iff {α : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun w ↦ f w * hardyKernel α z w) diskArea ↔ Integrable f diskArea := by
  have hmul_bdd : ∀ (β : ℝ) {g : ℂ → ℂ}, Integrable g diskArea →
      Integrable (fun w ↦ g w * hardyKernel β z w) diskArea := fun β {g} hg ↦ by
    obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn
      (continuousOn_hardyKernel_right β hz)
    refine (hg.mul_of_top_right (MemLp.of_bound
      (measurable_hardyKernel_right β z).aestronglyMeasurable M
      (ae_mem_ball_diskArea.mono fun w hw ↦ hM w (ball_subset_closedBall hw)))).congr ?_
    exact Filter.Eventually.of_forall fun w ↦ mul_comm _ _
  refine ⟨fun hfK ↦ (hmul_bdd (-α) hfK).congr (ae_mem_ball_diskArea.mono fun w hw ↦ ?_),
    fun hf ↦ hmul_bdd α hf⟩
  dsimp only
  rw [mul_assoc, hardyKernel_def, hardyKernel_def, Complex.ofReal_neg, Complex.cpow_neg,
    inv_inv, inv_mul_cancel₀ (fun h0 ↦ ?_), mul_one]
  have hn := congrArg norm h0
  rw [norm_zero, Complex.norm_cpow_of_ne_zero
    (one_sub_mul_star_ne_zero hz (ball_subset_closedBall hw))] at hn
  have hpos : 0 < ‖1 - z * star w‖ ^ (α : ℂ).re / Real.exp ((1 - z * star w).arg * (α : ℂ).im) :=
    div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr
      (one_sub_mul_star_ne_zero hz (ball_subset_closedBall hw))) _) (Real.exp_pos _)
  linarith

/-- Continuity of `hardyKernelOp α f` on `ball (0 : ℂ) 1` whenever `Integrable f diskArea`. -/
theorem continuousOn_hardyKernelOp_ball {α : ℝ} {f : ℂ → ℂ} (hf : Integrable f diskArea) :
    ContinuousOn (hardyKernelOp α f) (ball (0 : ℂ) 1) := by
  refine isOpen_ball.continuousOn_iff.mpr fun z₀ hz₀ ↦ ?_
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hzn : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; dsimp [r]; linarith
  have hsub_K : closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) 1 ⊆
      ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    Set.prod_mono (closedBall_subset_ball hr_lt) Subset.rfl
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) 1))
    |>.exists_bound_of_continuousOn ((continuousOn_hardyKernel_prod α).mono hsub_K)
  have hcont_K : ContinuousOn (hardyKernelOp α f) (closedBall (0 : ℂ) r) := by
    refine continuousOn_of_dominated (bound := fun w ↦ M * ‖f w‖)
      (fun z _ ↦ hf.aestronglyMeasurable.mul
        (measurable_hardyKernel_right α z).aestronglyMeasurable)
      (fun z hz ↦ ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
      (hf.norm.const_mul M) (ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (z, w) ⟨hz, ball_subset_closedBall hw⟩) (norm_nonneg _)
    · exact ((continuousOn_hardyKernel_left α (ball_subset_closedBall hw)).mono
        (closedBall_subset_ball hr_lt)).const_mul (f w)
  exact hcont_K.continuousAt (closedBall_mem_nhds_of_mem hz₀_mem)

/-- Global measurability of `hardyKernelOp α f` whenever `Integrable f diskArea`. -/
theorem measurable_hardyKernelOp {α : ℝ} {f : ℂ → ℂ} (hf : Integrable f diskArea) :
    Measurable (hardyKernelOp α f) := by
  let f₀ : ℂ → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : hardyKernelOp α f = fun z ↦ ∫ w, f₀ w * hardyKernel α z w ∂diskArea := funext fun z ↦
    integral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.mono fun w hw ↦ by dsimp [f₀]; rw [hw])
  rw [heq]
  exact ((hf₀_meas.comp measurable_snd).mul
    (measurable_hardyKernel_uncurry α)).stronglyMeasurable.integral_prod_right'.measurable

lemma aestronglyMeasurable_hardyKernelOp {α : ℝ} {f : ℂ → ℂ} (hf : Integrable f diskArea)
    (μ : Measure ℂ) : AEStronglyMeasurable (hardyKernelOp α f) μ :=
  (measurable_hardyKernelOp hf).aestronglyMeasurable

lemma hardyKernelOp_congr_ae {α : ℝ} {f g : ℂ → ℂ} (hfg : f =ᵐ[diskArea] g) (z : ℂ) :
    hardyKernelOp α f z = hardyKernelOp α g z :=
  integral_congr_ae (hfg.mono fun _ hw ↦ by dsimp only; rw [hw])

/-- Additivity of `hardyKernelOp α` on `ball (0 : ℂ) 1` for `diskArea`-integrable functions. -/
theorem hardyKernelOp_add {α : ℝ} {f g : ℂ → ℂ} (hf : Integrable f diskArea)
    (hg : Integrable g diskArea) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyKernelOp α (f + g) z = hardyKernelOp α f z + hardyKernelOp α g z := by
  simp only [hardyKernelOp_def, Pi.add_apply, add_mul]
  exact integral_add ((integrable_mul_hardyKernel_iff hz).mpr hf)
    ((integrable_mul_hardyKernel_iff hz).mpr hg)

/-- Scalar homogeneity of `hardyKernelOp α`. -/
theorem hardyKernelOp_smul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hardyKernelOp α (c • f) z = c * hardyKernelOp α f z := by
  simp only [hardyKernelOp_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-! ### 5. Dyadic box operators $T_\alpha^\beta$, $T_{\alpha,\sigma}^\beta$ and maximal operator -/

lemma notMem_dyadicSquare_of_notMem_ball (β : ℝ) (n k : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    z ∉ dyadicSquare β n k :=
  fun hmem ↦ hz (dyadicSquare_subset_ball hmem)

/-- Any dyadic Carleson square containing `z ∈ ball (0 : ℂ) 1` has generation `n ≤ dyadicGen z`. -/
theorem le_dyadicGen_of_mem_dyadicSquare {β : ℝ} {n k : ℕ} {z : ℂ}
    (hz : z ∈ dyadicSquare β n k) : n ≤ dyadicGen z := by
  obtain ⟨hr1, _⟩ := dyadicGen_radial_spec (dyadicSquare_subset_ball hz)
  rw [dyadicSquare_def, mem_carlesonSquare_iff] at hz
  have hlt : (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) < (2 : ℝ)⁻¹ ^ n :=
    ((show (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) = (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen z by
      rw [pow_succ']; ring).trans_lt hr1).trans_le hz.2.2
  by_contra! hgt
  exact hlt.not_ge (pow_le_pow_of_le_one (by positivity) (by norm_num) hgt)

private noncomputable def dyadicSupportFinset (N : ℕ) : Finset {p : ℕ × ℕ // p.2 < 2 ^ p.1} :=
  (Finset.sigma (Finset.range N) (fun n ↦ (Finset.range (2 ^ n)).attach)).map
    ⟨fun x ↦ ⟨(x.1, x.2.1), Finset.mem_range.mp x.2.2⟩, by
      rintro ⟨n₁, k₁, hk₁⟩ ⟨n₂, k₂, hk₂⟩ hxy
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (Subtype.ext_iff.mp hxy)
      dsimp only at h2; subst h2; rfl⟩

private lemma mem_dyadicSupportFinset_iff {N : ℕ} {p : {p : ℕ × ℕ // p.2 < 2 ^ p.1}} :
    p ∈ dyadicSupportFinset N ↔ p.1.1 < N := by
  simp only [dyadicSupportFinset, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_attach, and_true]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ by rw [← heq]; exact hx,
    fun hlt ↦ ⟨⟨p.1.1, ⟨p.1.2, Finset.mem_range.mpr p.2⟩⟩, hlt, Subtype.ext (Prod.ext rfl rfl)⟩⟩

private lemma notMem_dyadicSquare_of_notMem_support (β : ℝ) {z : ℂ} {N : ℕ}
    (hN : dyadicGen z < N) {p : {p : ℕ × ℕ // p.2 < 2 ^ p.1}} (hp : p ∉ dyadicSupportFinset N) :
    z ∉ dyadicSquare β p.1.1 p.1.2 := by
  rw [mem_dyadicSupportFinset_iff, not_lt] at hp
  exact fun hz ↦ by have := le_dyadicGen_of_mem_dyadicSquare hz; omega

private lemma sum_dyadicSupportFinset {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → ℕ → M) :
    ∑ p ∈ dyadicSupportFinset N, g p.1.1 p.1.2 =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), g n k := by
  rw [dyadicSupportFinset, Finset.sum_map, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_attach (Finset.range (2 ^ n)) (g n)

/-- The dyadic Carleson-box operator
$(T_\alpha^\beta f)(z) = \sum_{I \in \mathcal{D}^\beta} |Q_I|^{-\alpha / 2}
\left(\int_{Q_I} f\,dA\right) \mathbf{1}_{Q_I}(z)$. -/
@[nolint defsWithUnderscore] noncomputable def dyadicBoxOp (α β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' p : {p : ℕ × ℕ // p.2 < 2 ^ p.1},
    (dyadicSquare β p.1.1 p.1.2).indicator
      (fun _ ↦ ((((diskArea (dyadicSquare β p.1.1 p.1.2)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
        ∫ w in dyadicSquare β p.1.1 p.1.2, f w ∂diskArea) z
lemma dyadicBoxOp_def (α β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    dyadicBoxOp α β f z =
      ∑' p : {p : ℕ × ℕ // p.2 < 2 ^ p.1},
        (dyadicSquare β p.1.1 p.1.2).indicator
          (fun _ ↦ ((((diskArea (dyadicSquare β p.1.1 p.1.2)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
            ∫ w in dyadicSquare β p.1.1 p.1.2, f w ∂diskArea) z := by rfl
@[simp, grind =] lemma dyadicBoxOp_zero (α β : ℝ) (z : ℂ) : dyadicBoxOp α β 0 z = 0 := by
  simp [dyadicBoxOp_def]

/-- Pointwise finite-support summability of the defining series of `dyadicBoxOp α β f z` for every
`α, β, f, z`. -/
theorem summable_dyadicBoxOp_term (α β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    Summable (fun p : {p : ℕ × ℕ // p.2 < 2 ^ p.1} ↦
      (dyadicSquare β p.1.1 p.1.2).indicator
        (fun _ ↦ ((((diskArea (dyadicSquare β p.1.1 p.1.2)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
          ∫ w in dyadicSquare β p.1.1 p.1.2, f w ∂diskArea) z) :=
  summable_of_ne_finset_zero (s := dyadicSupportFinset (dyadicGen z + 1)) fun _ hp ↦
    Set.indicator_of_notMem (notMem_dyadicSquare_of_notMem_support β (Nat.lt_succ_self _) hp) _

/-- Outside `ball (0 : ℂ) 1`, `dyadicBoxOp α β f z = 0`. -/
theorem dyadicBoxOp_of_notMem_ball (α β : ℝ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    dyadicBoxOp α β f z = 0 := by
  rw [dyadicBoxOp_def]
  simp_rw [Set.indicator_of_notMem (notMem_dyadicSquare_of_notMem_ball β _ _ hz)]
  exact tsum_zero

/-- Exact finite-sum formula for `dyadicBoxOp α β f z` over `n ∈ range (dyadicGen z + 1)` and
`k ∈ range (2 ^ n)`. -/
theorem dyadicBoxOp_eq_sum (α β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    dyadicBoxOp α β f z =
      ∑ n ∈ Finset.range (dyadicGen z + 1), ∑ k ∈ Finset.range (2 ^ n),
        (dyadicSquare β n k).indicator
          (fun _ ↦ ((((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
            ∫ w in dyadicSquare β n k, f w ∂diskArea) z := by
  rw [dyadicBoxOp_def]
  refine (tsum_eq_sum (s := dyadicSupportFinset (dyadicGen z + 1)) fun _ hp ↦
    Set.indicator_of_notMem (notMem_dyadicSquare_of_notMem_support β (Nat.lt_succ_self _) hp)
      _).trans ?_
  exact sum_dyadicSupportFinset (dyadicGen z + 1) fun n k ↦
    (dyadicSquare β n k).indicator
      (fun _ ↦ ((((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
        ∫ w in dyadicSquare β n k, f w ∂diskArea) z

/-- Global measurability of `dyadicBoxOp α β f` for any `α, β, f`. -/
theorem measurable_dyadicBoxOp (α β : ℝ) (f : ℂ → ℂ) : Measurable (dyadicBoxOp α β f) := by
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
    (dyadicSquare β n k).indicator
      (fun _ ↦ ((((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
        ∫ w in dyadicSquare β n k, f w ∂diskArea) z
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.indicator measurableSet_dyadicSquare
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun z ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := dyadicGen z + 1) fun N hN ↦ ?_
  rw [dyadicBoxOp_def]
  exact (sum_dyadicSupportFinset N fun n k ↦
    (dyadicSquare β n k).indicator
      (fun _ ↦ ((((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
        ∫ w in dyadicSquare β n k, f w ∂diskArea) z).symm.trans
    (tsum_eq_sum (s := dyadicSupportFinset N) fun _ hp ↦
      Set.indicator_of_notMem (notMem_dyadicSquare_of_notMem_support β hN hp) _).symm

lemma dyadicBoxOp_congr_ae {α β : ℝ} {f g : ℂ → ℂ} (hfg : f =ᵐ[diskArea] g) (z : ℂ) :
    dyadicBoxOp α β f z = dyadicBoxOp α β g z := by
  simp only [dyadicBoxOp_def]; congr 1 with p; congr 1; funext _
  rw [integral_congr_ae (ae_mono Measure.restrict_le_self hfg)]

/-- Additivity of `dyadicBoxOp α β` on `L^1(diskArea)`. -/
theorem dyadicBoxOp_add {α β : ℝ} {f g : ℂ → ℂ} (hf : Integrable f diskArea)
    (hg : Integrable g diskArea) (z : ℂ) :
    dyadicBoxOp α β (f + g) z = dyadicBoxOp α β f z + dyadicBoxOp α β g z := by
  rw [dyadicBoxOp_def, dyadicBoxOp_def, dyadicBoxOp_def,
    ← (summable_dyadicBoxOp_term α β f z).tsum_add (summable_dyadicBoxOp_term α β g z)]
  congr 1 with p
  by_cases hz : z ∈ dyadicSquare β p.1.1 p.1.2
  · simp only [Set.indicator_of_mem hz]
    rw [show (f + g : ℂ → ℂ) = fun w ↦ f w + g w from rfl,
      integral_add hf.integrableOn hg.integrableOn, mul_add]
  · simp [hz]

/-- Scalar homogeneity of `dyadicBoxOp α β`. -/
theorem dyadicBoxOp_smul (α β : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    dyadicBoxOp α β (c • f) z = c * dyadicBoxOp α β f z := by
  rw [dyadicBoxOp_def, dyadicBoxOp_def, ← tsum_mul_left]; congr 1 with p
  by_cases hz : z ∈ dyadicSquare β p.1.1 p.1.2
  · simp only [Set.indicator_of_mem hz, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, mul_left_comm]
  · simp [hz]

/-- Real-valued formula for `dyadicBoxOp α β` applied to `(g · : ℂ)` (`g : ℂ → ℝ`). -/
theorem dyadicBoxOp_ofReal (α β : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    dyadicBoxOp α β (fun w ↦ (g w : ℂ)) z =
      ((∑ n ∈ Finset.range (dyadicGen z + 1), ∑ k ∈ Finset.range (2 ^ n),
        (dyadicSquare β n k).indicator
          (fun _ ↦ ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ *
            ∫ w in dyadicSquare β n k, g w ∂diskArea) z : ℝ) : ℂ) := by
  rw [dyadicBoxOp_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hz : z ∈ dyadicSquare β n k
  · simp only [Set.indicator_of_mem hz, integral_complex_ofReal, Complex.ofReal_mul]
  · simp [hz]

/-- Non-negative real evaluation of `dyadicBoxOp α β` on `diskArea`-almost-everywhere non-negative
real functions `g : ℂ → ℝ`. -/
theorem re_dyadicBoxOp_ofReal_nonneg (α β : ℝ) {g : ℂ → ℝ} (hg : 0 ≤ᵐ[diskArea] g) (z : ℂ) :
    0 ≤ (dyadicBoxOp α β (fun w ↦ (g w : ℂ)) z).re ∧
      dyadicBoxOp α β (fun w ↦ (g w : ℂ)) z =
        ((dyadicBoxOp α β (fun w ↦ (g w : ℂ)) z).re : ℂ) := by
  rw [dyadicBoxOp_ofReal, Complex.ofReal_re]
  refine ⟨Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hg))) z, rfl⟩

/-- The weighted dyadic Carleson-box operator
$(T_{\alpha,\sigma}^\beta f)(z) = (T_\alpha^\beta (\sigma f))(z)$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedDyadicBoxOp (α β : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dyadicBoxOp α β (fun w ↦ (σ w : ℂ) * f w) z
lemma weightedDyadicBoxOp_def (α β : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    weightedDyadicBoxOp α β σ f z = dyadicBoxOp α β (fun w ↦ (σ w : ℂ) * f w) z := by rfl
@[simp, grind =] lemma weightedDyadicBoxOp_zero (α β : ℝ) (σ : ℂ → ℝ) (z : ℂ) :
    weightedDyadicBoxOp α β σ 0 z = 0 := by
  rw [weightedDyadicBoxOp_def, show (fun w : ℂ ↦ (σ w : ℂ) * (0 : ℂ → ℂ) w) = 0 by ext; simp,
    dyadicBoxOp_zero]

/-- Termwise series formula for `weightedDyadicBoxOp α β σ f z`. -/
theorem weightedDyadicBoxOp_eq_tsum (α β : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    weightedDyadicBoxOp α β σ f z =
      ∑' p : {p : ℕ × ℕ // p.2 < 2 ^ p.1},
        (dyadicSquare β p.1.1 p.1.2).indicator
          (fun _ ↦ ((((diskArea (dyadicSquare β p.1.1 p.1.2)).toReal ^ (α / 2))⁻¹ : ℝ) : ℂ) *
            ∫ w in dyadicSquare β p.1.1 p.1.2, f w * (σ w : ℂ) ∂diskArea) z := by
  rw [weightedDyadicBoxOp_def, dyadicBoxOp_def]
  congr 1 with p; congr 1; funext _; simp_rw [mul_comm (σ _ : ℂ)]

/-- Global measurability of `weightedDyadicBoxOp α β σ f`. -/
theorem measurable_weightedDyadicBoxOp (α β : ℝ) (σ : ℂ → ℝ) (f : ℂ → ℂ) :
    Measurable (weightedDyadicBoxOp α β σ f) := measurable_dyadicBoxOp α β _

/-- The real-valued weighted dyadic maximal operator
$(M_\omega^\beta f)(z) = \sup_{I \in \mathcal{D}^\beta}
\frac{\mathbf{1}_{Q_I}(z)}{|Q_I|_\omega} \int_{Q_I} |f(\lambda)| \omega(\lambda)\,dA(\lambda)$. -/
@[nolint defsWithUnderscore]
noncomputable def dyadicWeightedMaximalOp (β : ℝ) (ω : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ⨆ p : {p : ℕ × ℕ // p.2 < 2 ^ p.1},
    (dyadicSquare β p.1.1 p.1.2).indicator
      (fun _ ↦ (weightedDiskMeasure ω (dyadicSquare β p.1.1 p.1.2)).toReal⁻¹ *
        ∫ w in dyadicSquare β p.1.1 p.1.2, ‖f w‖ * ω w ∂diskArea) z
lemma dyadicWeightedMaximalOp_def (β : ℝ) (ω : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    dyadicWeightedMaximalOp β ω f z =
      ⨆ p : {p : ℕ × ℕ // p.2 < 2 ^ p.1},
        (dyadicSquare β p.1.1 p.1.2).indicator
          (fun _ ↦ (weightedDiskMeasure ω (dyadicSquare β p.1.1 p.1.2)).toReal⁻¹ *
            ∫ w in dyadicSquare β p.1.1 p.1.2, ‖f w‖ * ω w ∂diskArea) z := by rfl

private instance instNonemptyDyadicIdx : Nonempty {p : ℕ × ℕ // p.2 < 2 ^ p.1} :=
  ⟨⟨(0, 0), one_pos⟩⟩

@[simp, grind =] lemma dyadicWeightedMaximalOp_zero (β : ℝ) (ω : ℂ → ℝ) (z : ℂ) :
    dyadicWeightedMaximalOp β ω 0 z = 0 := by simp [dyadicWeightedMaximalOp_def]

/-- Pointwise upper boundedness (`BddAbove`) of the defining range of
`dyadicWeightedMaximalOp β ω f z` for every `β, ω, f, z`. -/
theorem bddAbove_dyadicWeightedMaximalOp_range (β : ℝ) (ω : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    BddAbove (Set.range fun p : {p : ℕ × ℕ // p.2 < 2 ^ p.1} ↦
      (dyadicSquare β p.1.1 p.1.2).indicator
        (fun _ ↦ (weightedDiskMeasure ω (dyadicSquare β p.1.1 p.1.2)).toReal⁻¹ *
          ∫ w in dyadicSquare β p.1.1 p.1.2, ‖f w‖ * ω w ∂diskArea) z) := by
  classical
  let term : {p : ℕ × ℕ // p.2 < 2 ^ p.1} → ℝ := fun p ↦
    (dyadicSquare β p.1.1 p.1.2).indicator
      (fun _ ↦ (weightedDiskMeasure ω (dyadicSquare β p.1.1 p.1.2)).toReal⁻¹ *
        ∫ w in dyadicSquare β p.1.1 p.1.2, ‖f w‖ * ω w ∂diskArea) z
  let V : Finset ℝ := insert 0 ((dyadicSupportFinset (dyadicGen z + 1)).image term)
  refine (V.bddAbove).mono ?_
  rintro _ ⟨p, rfl⟩
  change term p ∈ V
  by_cases hp : p ∈ dyadicSupportFinset (dyadicGen z + 1)
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem term hp)
  · rw [mem_dyadicSupportFinset_iff, not_lt] at hp
    have h0 : term p = 0 := Set.indicator_of_notMem
      (fun hz ↦ by have := le_dyadicGen_of_mem_dyadicSquare hz; omega) _
    rw [h0]; exact Finset.mem_insert_self 0 _

/-- Non-negativity `0 ≤ dyadicWeightedMaximalOp β ω f z` whenever `IsDiskWeight ω`. -/
theorem dyadicWeightedMaximalOp_nonneg (β : ℝ) {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (f : ℂ → ℂ) (z : ℂ) : 0 ≤ dyadicWeightedMaximalOp β ω f z := by
  rw [dyadicWeightedMaximalOp_def]
  refine le_trans ?_ (le_ciSup (bddAbove_dyadicWeightedMaximalOp_range β ω f z) ⟨(0, 0), one_pos⟩)
  exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
      (hω.nonneg_ae.mono fun _ hu ↦ mul_nonneg (norm_nonneg _) hu)))) z

/-- Outside `ball (0 : ℂ) 1`, `dyadicWeightedMaximalOp β ω f z = 0`. -/
theorem dyadicWeightedMaximalOp_of_notMem_ball (β : ℝ) (ω : ℂ → ℝ) (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : dyadicWeightedMaximalOp β ω f z = 0 := by
  have h0 : ∀ p : {p : ℕ × ℕ // p.2 < 2 ^ p.1},
      (dyadicSquare β p.1.1 p.1.2).indicator
        (fun _ ↦ (weightedDiskMeasure ω (dyadicSquare β p.1.1 p.1.2)).toReal⁻¹ *
          ∫ w in dyadicSquare β p.1.1 p.1.2, ‖f w‖ * ω w ∂diskArea) z = 0 := fun p ↦
    Set.indicator_of_notMem (notMem_dyadicSquare_of_notMem_ball β p.1.1 p.1.2 hz) _
  simp [dyadicWeightedMaximalOp_def, h0]

lemma integrable_norm_mul_of_memLp_weightedDiskMeasure {p : ℝ} (hp : 1 ≤ p) {ω : ℂ → ℝ}
    (hω : IsDiskWeight ω) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω)) :
    Integrable (fun w ↦ ‖f w‖ * ω w) diskArea := by
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have hf1 : Integrable f (weightedDiskMeasure ω) :=
    memLp_one_iff_integrable.mp (hf.mono_exponent (ENNReal.one_le_ofReal.mpr hp))
  have hf_asm : AEStronglyMeasurable f diskArea :=
    (aestronglyMeasurable_weightedDiskMeasure_iff hω.measurable hω.forall_pos).mp
      hf.aestronglyMeasurable
  refine ⟨hf_asm.norm.mul hω.measurable.aestronglyMeasurable, ?_⟩
  have heq : ∫⁻ w, ‖‖f w‖ * ω w‖ₑ ∂diskArea = ∫⁻ w, ‖f w‖ₑ ∂weightedDiskMeasure ω := by
    rw [weightedDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hω.measurable.ennreal_ofReal.aemeasurable hf_asm.eNorm]
    refine lintegral_congr_ae (hω.nonneg_ae.mono fun w hw ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) hw), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, mul_comm]; rfl
  exact heq.trans_lt hf1.hasFiniteIntegral

/-- Exact `ℝ≥0∞` bridge from `dyadicWeightedMaximalOp β ω f` to `Complex.weightedDyadicMaximal`
whenever `IsDiskWeight ω`, `1 ≤ p`, and `MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω)`. -/
theorem ofReal_dyadicWeightedMaximalOp {β p : ℝ} (hp : 1 ≤ p) {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω)) (z : ℂ) :
    ENNReal.ofReal (dyadicWeightedMaximalOp β ω f z) =
      weightedDyadicMaximal β (fun u ↦ ENNReal.ofReal (ω u))
        (fun u ↦ ENNReal.ofReal ‖f u‖) z := by
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have hint : Integrable (fun w ↦ ‖f w‖ * ω w) diskArea :=
    integrable_norm_mul_of_memLp_weightedDiskMeasure hp hω hf
  let termR : {p : ℕ × ℕ // p.2 < 2 ^ p.1} → ℝ := fun q ↦
    (dyadicSquare β q.1.1 q.1.2).indicator
      (fun _ ↦ (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
        ∫ w in dyadicSquare β q.1.1 q.1.2, ‖f w‖ * ω w ∂diskArea) z
  let termE : {p : ℕ × ℕ // p.2 < 2 ^ p.1} → ℝ≥0∞ := fun q ↦
    (dyadicSquare β q.1.1 q.1.2).indicator
      (fun _ ↦ (∫⁻ u in dyadicSquare β q.1.1 q.1.2, ENNReal.ofReal (ω u) ∂diskArea)⁻¹ *
        ∫⁻ u in dyadicSquare β q.1.1 q.1.2,
          ENNReal.ofReal ‖f u‖ * ENNReal.ofReal (ω u) ∂diskArea) z
  have hterm_nn : ∀ q, 0 ≤ termR q := fun q ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
        (hω.nonneg_ae.mono fun _ hu ↦ mul_nonneg (norm_nonneg _) hu)))) z
  have hterm_eq : ∀ q, ENNReal.ofReal (termR q) = termE q := fun q ↦ by
    set S := dyadicSquare β q.1.1 q.1.2
    by_cases hzs : z ∈ S
    · simp only [termR, termE, S, Set.indicator_of_mem hzs]
      have hW_pos : 0 < weightedDiskMeasure ω S :=
        weightedDiskMeasure_pos_of_diskArea_pos hω.measurable hω.forall_pos
          (diskArea_dyadicSquare_pos β q.1.1 q.1.2)
      have hW_top : weightedDiskMeasure ω S ≠ ∞ := measure_ne_top _ _
      have htr_pos : 0 < (weightedDiskMeasure ω S).toReal := ENNReal.toReal_pos hW_pos.ne' hW_top
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr htr_pos.le), ENNReal.ofReal_inv_of_pos htr_pos,
        ENNReal.ofReal_toReal hW_top, weightedDiskMeasure_apply ω measurableSet_dyadicSquare,
        ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (ae_mono Measure.restrict_le_self
            (hω.nonneg_ae.mono fun _ hu ↦ mul_nonneg (norm_nonneg _) hu))]
      exact congrArg _ (lintegral_congr fun u ↦ ENNReal.ofReal_mul (norm_nonneg _))
    · simp [termR, termE, S, hzs]
  have hsup_ofReal : ENNReal.ofReal (⨆ q, termR q) = ⨆ q, ENNReal.ofReal (termR q) := by
    refine le_antisymm ?_ (iSup_le fun q ↦
      ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_dyadicWeightedMaximalOp_range β ω f z) q))
    set M := ⨆ q, ENNReal.ofReal (termR q)
    let F := dyadicSupportFinset (dyadicGen z + 1)
    have hM_lt : M < ∞ := by
      refine lt_of_le_of_lt (b := ∑ q ∈ F, ENNReal.ofReal (termR q)) (iSup_le fun q ↦ ?_)
        (ENNReal.sum_lt_top.mpr fun q _ ↦ ENNReal.ofReal_lt_top)
      by_cases hq : q ∈ F
      · exact Finset.single_le_sum (f := fun r ↦ ENNReal.ofReal (termR r))
          (fun _ _ ↦ zero_le) hq
      · simp [termR, Set.indicator_of_notMem
          (notMem_dyadicSquare_of_notMem_support β (Nat.lt_succ_self _) hq)]
    have hle_tr : (⨆ q, termR q) ≤ M.toReal := ciSup_le fun q ↦ by
      have hm := ENNReal.toReal_mono hM_lt.ne (le_iSup (fun r ↦ ENNReal.ofReal (termR r)) q)
      rwa [ENNReal.toReal_ofReal (hterm_nn q)] at hm
    exact (ENNReal.ofReal_le_ofReal hle_tr).trans_eq (ENNReal.ofReal_toReal hM_lt.ne)
  rw [dyadicWeightedMaximalOp_def, show (⨆ p : {p : ℕ × ℕ // p.2 < 2 ^ p.1}, _) = ⨆ q, termR q
    from rfl, hsup_ofReal]
  simp_rw [hterm_eq]; rw [weightedDyadicMaximal_def]
  refine le_antisymm (iSup_le fun q ↦ ?_) (iSup₂_le fun n k ↦ iSup₂_le fun hk hzk ↦
    iSup_le fun _ ↦ ?_)
  · by_cases hzs : z ∈ dyadicSquare β q.1.1 q.1.2
    · have hW : 0 < ∫⁻ u in dyadicSquare β q.1.1 q.1.2, ENNReal.ofReal (ω u) ∂diskArea := by
        rw [← weightedDiskMeasure_apply ω measurableSet_dyadicSquare]
        exact weightedDiskMeasure_pos_of_diskArea_pos hω.measurable hω.forall_pos
          (diskArea_dyadicSquare_pos β q.1.1 q.1.2)
      dsimp [termE]; rw [Set.indicator_of_mem hzs]
      exact le_iSup₂_of_le q.1.1 q.1.2 (le_iSup₂_of_le q.2 hzs (le_iSup_of_le hW le_rfl))
    · simp [termE, hzs]
  · exact (by simp [termE, hzk] : termE ⟨(n, k), hk⟩ = _).symm.trans_le (le_iSup termE ⟨(n, k), hk⟩)

/-- Real evaluation of `dyadicWeightedMaximalOp β ω f z` via `.toReal` of
`Complex.weightedDyadicMaximal`. -/
theorem dyadicWeightedMaximalOp_eq_toReal_weightedDyadicMaximal {β p : ℝ} (hp : 1 ≤ p)
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω)) (z : ℂ) :
    dyadicWeightedMaximalOp β ω f z =
      (weightedDyadicMaximal β (fun u ↦ ENNReal.ofReal (ω u))
        (fun u ↦ ENNReal.ofReal ‖f u‖) z).toReal := by
  rw [← ofReal_dyadicWeightedMaximalOp hp hω hf z,
    ENNReal.toReal_ofReal (dyadicWeightedMaximalOp_nonneg β hω f z)]

/-! ### 6. Boundedness predicates, Sawyer's duality trick, and `Lp` CLM equivalence -/

/-- Strong-type $L^p(\omega) \to L^p(\omega)$ boundedness of `hardyKernelOp α`. -/
@[nolint defsWithUnderscore] def IsBoundedHardyKernelOp (α p : ℝ) (ω : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
    MemLp (hardyKernelOp α f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
      eLpNorm (hardyKernelOp α f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω)
lemma isBoundedHardyKernelOp_def (α p : ℝ) (ω : ℂ → ℝ) :
    IsBoundedHardyKernelOp α p ω = (∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        MemLp (hardyKernelOp α f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (hardyKernelOp α f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω)) := by rfl
lemma isBoundedHardyKernelOp_iff {α p : ℝ} {ω : ℂ → ℝ} :
    IsBoundedHardyKernelOp α p ω ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        MemLp (hardyKernelOp α f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (hardyKernelOp α f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω) := by rfl

/-- Two-weight strong-type $L^p(\sigma) \to L^p(\omega)$ boundedness of `weightedHardyKernelOp`. -/
@[nolint defsWithUnderscore] def IsBoundedWeightedHardyKernelOp (α p : ℝ) (ω σ : ℂ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
    MemLp (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
      eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)
lemma isBoundedWeightedHardyKernelOp_def (α p : ℝ) (ω σ : ℂ → ℝ) :
    IsBoundedWeightedHardyKernelOp α p ω σ = (∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
        MemLp (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) := by rfl
lemma isBoundedWeightedHardyKernelOp_iff {α p : ℝ} {ω σ : ℂ → ℝ} :
    IsBoundedWeightedHardyKernelOp α p ω σ ↔ ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
        MemLp (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ) := by rfl

/-- Strong-type $L^p(\omega) \to L^p(\omega)$ boundedness of `dyadicBoxOp α β`. -/
@[nolint defsWithUnderscore] def IsBoundedDyadicBoxOp (α β p : ℝ) (ω : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
    MemLp (dyadicBoxOp α β f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
      eLpNorm (dyadicBoxOp α β f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω)
lemma isBoundedDyadicBoxOp_def (α β p : ℝ) (ω : ℂ → ℝ) :
    IsBoundedDyadicBoxOp α β p ω = (∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        MemLp (dyadicBoxOp α β f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (dyadicBoxOp α β f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω)) := by rfl
lemma isBoundedDyadicBoxOp_iff {α β p : ℝ} {ω : ℂ → ℝ} :
    IsBoundedDyadicBoxOp α β p ω ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        MemLp (dyadicBoxOp α β f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (dyadicBoxOp α β f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω) := by rfl

/-- Two-weight strong-type $L^p(\sigma) \to L^p(\omega)$ boundedness of `weightedDyadicBoxOp`. -/
@[nolint defsWithUnderscore] def IsBoundedWeightedDyadicBoxOp (α β p : ℝ) (ω σ : ℂ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
    MemLp (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
      eLpNorm (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)
lemma isBoundedWeightedDyadicBoxOp_def (α β p : ℝ) (ω σ : ℂ → ℝ) :
    IsBoundedWeightedDyadicBoxOp α β p ω σ = (∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
        MemLp (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) := by rfl
lemma isBoundedWeightedDyadicBoxOp_iff {α β p : ℝ} {ω σ : ℂ → ℝ} :
    IsBoundedWeightedDyadicBoxOp α β p ω σ ↔ ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
        MemLp (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ) := by rfl

private lemma ae_mul_inv_dualDiskWeight {p' : ℝ} {ω : ℂ → ℝ} (hω : IsDiskWeight ω) (g : ℂ → ℂ) :
    (fun w ↦ (dualDiskWeight p' ω w : ℂ) *
      ((((dualDiskWeight p' ω w)⁻¹ : ℝ) : ℂ) * g w)) =ᵐ[diskArea] g :=
  ae_mem_ball_diskArea.mono fun w hw ↦ by
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (dualDiskWeight_pos hω.forall_pos hw).ne', Complex.ofReal_one, one_mul]

private lemma aestronglyMeasurable_mul_dualDiskWeight_iff {p' : ℝ} {ω : ℂ → ℝ}
    (hω : IsDiskWeight ω) {f : ℂ → ℂ} :
    AEStronglyMeasurable (fun z ↦ (dualDiskWeight p' ω z : ℂ) * f z) (weightedDiskMeasure ω) ↔
      AEStronglyMeasurable f (weightedDiskMeasure (dualDiskWeight p' ω)) := by
  have hσ_meas : Measurable (dualDiskWeight p' ω) := measurable_dualDiskWeight hω.measurable
  have hσ_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < dualDiskWeight p' ω z :=
    fun _ hz ↦ dualDiskWeight_pos hω.forall_pos hz
  rw [aestronglyMeasurable_weightedDiskMeasure_iff hω.measurable hω.forall_pos,
    aestronglyMeasurable_weightedDiskMeasure_iff hσ_meas hσ_pos]
  refine ⟨fun hmul ↦ ?_,
    fun hf ↦ (Complex.measurable_ofReal.comp hσ_meas).aestronglyMeasurable.mul hf⟩
  refine ((Complex.measurable_ofReal.comp hσ_meas.inv).aestronglyMeasurable.mul hmul).congr ?_
  exact ae_mem_ball_diskArea.mono fun z hz ↦ by
    rw [Pi.mul_apply, Function.comp_apply, Pi.inv_apply, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hσ_pos z hz).ne', Complex.ofReal_one, one_mul]

/-- Sawyer's isometric `eLpNorm` identity: multiplying `f` by `dualDiskWeight p' ω` preserves the
`L^p` seminorm between `weightedDiskMeasure (dualDiskWeight p' ω)` and `weightedDiskMeasure ω`. -/
theorem eLpNorm_mul_dualDiskWeight {p p' : ℝ} (hp : p.HolderConjugate p') {ω : ℂ → ℝ}
    (hω : IsDiskWeight ω) (f : ℂ → ℂ) :
    eLpNorm (fun z ↦ (dualDiskWeight p' ω z : ℂ) * f z) (ENNReal.ofReal p)
      (weightedDiskMeasure ω) =
      eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure (dualDiskWeight p' ω)) := by
  have hp0 : 0 < p := hp.pos
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  by_cases hf_asm : AEStronglyMeasurable f (weightedDiskMeasure (dualDiskWeight p' ω))
  · have hmul_asm := (aestronglyMeasurable_mul_dualDiskWeight_iff hω).mpr hf_asm
    have hf_d : AEStronglyMeasurable f diskArea :=
      (aestronglyMeasurable_weightedDiskMeasure_iff (measurable_dualDiskWeight hω.measurable)
        (fun _ hz ↦ dualDiskWeight_pos hω.forall_pos hz)).mp hf_asm
    have hmul_d : AEStronglyMeasurable (fun z ↦ (dualDiskWeight p' ω z : ℂ) * f z) diskArea :=
      (aestronglyMeasurable_weightedDiskMeasure_iff hω.measurable hω.forall_pos).mp hmul_asm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top hmul_asm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top hf_asm,
      ENNReal.toReal_ofReal hp0.le, weightedDiskMeasure_def, weightedDiskMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hω.measurable.ennreal_ofReal.aemeasurable
        (hmul_d.eNorm.pow_const p),
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_dualDiskWeight hω.measurable).ennreal_ofReal.aemeasurable
        (hf_d.eNorm.pow_const p)]
    congr 1; refine lintegral_congr_ae (ae_mem_ball_diskArea.mono fun z hz ↦ ?_)
    have hσ_pos : 0 < dualDiskWeight p' ω z := dualDiskWeight_pos hω.forall_pos hz
    rw [Pi.mul_apply, Pi.mul_apply, ← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hσ_pos.le, ENNReal.ofReal_mul hσ_pos.le, ofReal_norm,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hσ_pos, ← mul_assoc,
      ← ENNReal.ofReal_mul (hω.pos hz).le, mul_comm (ω z),
      dualDiskWeight_rpow_mul hp hω.forall_pos hz]
  · have hnot : ¬ AEStronglyMeasurable (fun z ↦ (dualDiskWeight p' ω z : ℂ) * f z)
        (weightedDiskMeasure ω) :=
      fun h ↦ hf_asm ((aestronglyMeasurable_mul_dualDiskWeight_iff hω).mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hnot, eLpNorm_of_not_aestronglyMeasurable hf_asm]

/-- Sawyer's `MemLp` equivalence: `z ↦ σ(z) * f(z)` belongs to `L^p(ω)` iff `f` belongs to
`L^p(σ)`. -/
theorem memLp_mul_dualDiskWeight_iff {p p' : ℝ} (hp : p.HolderConjugate p') {ω : ℂ → ℝ}
    (hω : IsDiskWeight ω) {f : ℂ → ℂ} :
    MemLp (fun z ↦ (dualDiskWeight p' ω z : ℂ) * f z) (ENNReal.ofReal p)
      (weightedDiskMeasure ω) ↔
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure (dualDiskWeight p' ω)) := by
  simp only [memLp_iff, eLpNorm_mul_dualDiskWeight hp hω f]

private lemma sawyer_const_iff {p p' : ℝ} (hp : p.HolderConjugate p') {ω : ℂ → ℝ}
    (hω : IsDiskWeight ω) {T Tσ : (ℂ → ℂ) → ℂ → ℂ}
    (hT_mul : ∀ f, Tσ f = T (fun w ↦ (dualDiskWeight p' ω w : ℂ) * f w))
    (hT_congr : ∀ {f₁ f₂ : ℂ → ℂ}, f₁ =ᵐ[diskArea] f₂ → T f₁ = T f₂) (C : ℝ) :
    (∀ g : ℂ → ℂ, MemLp g (ENNReal.ofReal p) (weightedDiskMeasure ω) →
      MemLp (T g) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
        eLpNorm (T g) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) (weightedDiskMeasure ω)) ↔
    (∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure (dualDiskWeight p' ω)) →
      MemLp (Tσ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
        eLpNorm (Tσ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
          ENNReal.ofReal C *
            eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure (dualDiskWeight p' ω))) := by
  set σ := dualDiskWeight p' ω
  refine ⟨fun hbd f hf ↦ ?_, fun hbd g hg ↦ ?_⟩
  · rw [hT_mul f, ← eLpNorm_mul_dualDiskWeight hp hω f]
    exact hbd _ ((memLp_mul_dualDiskWeight_iff hp hω).mpr hf)
  · let f : ℂ → ℂ := fun w ↦ (((σ w)⁻¹ : ℝ) : ℂ) * g w
    have hae_d : (fun w ↦ (σ w : ℂ) * f w) =ᵐ[diskArea] g := ae_mul_inv_dualDiskWeight hω g
    have hae_ω : (fun w ↦ (σ w : ℂ) * f w) =ᵐ[weightedDiskMeasure ω] g := by
      rwa [EventuallyEq, ae_weightedDiskMeasure_eq hω.measurable hω.forall_pos]
    rw [← (hT_mul f).trans (hT_congr hae_d),
      ← (eLpNorm_mul_dualDiskWeight hp hω f).symm.trans (eLpNorm_congr_ae hae_ω)]
    exact hbd f ((memLp_mul_dualDiskWeight_iff hp hω).mp (hg.ae_eq hae_ω.symm))

/-- Sawyer's duality equivalence for `hardyKernelOp`: `K_α` is bounded on `L^p(ω)` iff `K_{α,σ}`
is bounded from `L^p(σ)` to `L^p(ω)` (`σ = dualDiskWeight p' ω`). -/
theorem isBoundedHardyKernelOp_iff_weighted {α p p' : ℝ} (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) :
    IsBoundedHardyKernelOp α p ω ↔
      IsBoundedWeightedHardyKernelOp α p ω (dualDiskWeight p' ω) :=
  exists_congr fun C ↦ and_congr_right fun _ ↦ sawyer_const_iff hp hω
    (fun f ↦ funext (weightedHardyKernelOp_eq_hardyKernelOp_mul α (dualDiskWeight p' ω) f))
    (fun h ↦ funext (hardyKernelOp_congr_ae h)) C

/-- Sawyer's duality equivalence for `dyadicBoxOp`: `T_α^β` is bounded on `L^p(ω)` iff `T_{α,σ}^β`
is bounded from `L^p(σ)` to `L^p(ω)` (`σ = dualDiskWeight p' ω`). -/
theorem isBoundedDyadicBoxOp_iff_weighted {α β p p' : ℝ} (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : IsDiskWeight ω) :
    IsBoundedDyadicBoxOp α β p ω ↔
      IsBoundedWeightedDyadicBoxOp α β p ω (dualDiskWeight p' ω) :=
  exists_congr fun C ↦ and_congr_right fun _ ↦ sawyer_const_iff hp hω
    (fun _ ↦ rfl) (fun h ↦ funext (dyadicBoxOp_congr_ae h)) C

/-- Banach-space `Lp →L[ℂ] Lp` equivalence: when `p.HolderConjugate p'`, `IsDiskWeight ω`, and
`Integrable (dualDiskWeight p' ω) diskArea`, `IsBoundedHardyKernelOp α p ω` is equivalent to the
existence of a continuous linear operator `L` on `Lp ℂ (ENNReal.ofReal p) (weightedDiskMeasure ω)`
agreeing almost everywhere with `hardyKernelOp α`. -/
theorem isBoundedHardyKernelOp_iff_exists_continuousLinearMap {α p p' : ℝ}
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hσ : Integrable (dualDiskWeight p' ω) diskArea) :
    IsBoundedHardyKernelOp α p ω ↔
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.lt.le⟩
      ∃ L : Lp ℂ (ENNReal.ofReal p) (weightedDiskMeasure ω) →L[ℂ]
          Lp ℂ (ENNReal.ofReal p) (weightedDiskMeasure ω),
        ∀ f : Lp ℂ (ENNReal.ofReal p) (weightedDiskMeasure ω),
          (L f : ℂ → ℂ) =ᵐ[weightedDiskMeasure ω] hardyKernelOp α f := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.lt.le⟩
  set q := ENNReal.ofReal p; set μ := weightedDiskMeasure ω
  have hae_eq := ae_weightedDiskMeasure_eq hω.measurable hω.forall_pos
  constructor
  · rintro ⟨C, hC0, hbd⟩
    let toLpFun : Lp ℂ q μ → Lp ℂ q μ := fun f ↦ (hbd f (Lp.memLp f)).1.toLp (hardyKernelOp α f)
    have hcoe : ∀ f : Lp ℂ q μ, (toLpFun f : ℂ → ℂ) =ᵐ[μ] hardyKernelOp α f :=
      fun _ ↦ MemLp.coeFn_toLp _
    let lin : Lp ℂ q μ →ₗ[ℂ] Lp ℂ q μ := {
      toFun := toLpFun
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hfg_d : ((f + g : Lp ℂ q μ) : ℂ → ℂ) =ᵐ[diskArea] (f : ℂ → ℂ) + (g : ℂ → ℂ) := by
          have h := Lp.coeFn_add f g; rwa [EventuallyEq, hae_eq] at h
        have hf_int := integrable_diskArea_of_memLp_weightedDiskMeasure hp hω hσ (Lp.memLp f)
        have hg_int := integrable_diskArea_of_memLp_weightedDiskMeasure hp hω hσ (Lp.memLp g)
        filter_upwards [hcoe (f + g), Lp.coeFn_add (toLpFun f) (toLpFun g), hcoe f, hcoe g,
          ae_mem_ball_weightedDiskMeasure ω] with z hfg hadd hf hg hzb
        rw [hfg, hadd, Pi.add_apply, hf, hg, hardyKernelOp_congr_ae hfg_d z,
          hardyKernelOp_add hf_int hg_int hzb]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hcf_d : ((c • f : Lp ℂ q μ) : ℂ → ℂ) =ᵐ[diskArea] c • (f : ℂ → ℂ) := by
          have h := Lp.coeFn_smul c f; rwa [EventuallyEq, hae_eq] at h
        filter_upwards [hcoe (c • f), Lp.coeFn_smul c (toLpFun f), hcoe f] with z hcf hsmul hf
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf,
          hardyKernelOp_congr_ae hcf_d z, hardyKernelOp_smul] }
    exact ⟨LinearMap.mkContinuous lin C fun f ↦ by
      change ‖toLpFun f‖ ≤ C * ‖f‖; rw [Lp.norm_toLp, Lp.norm_def]
      have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_ne_top f)) (hbd f (Lp.memLp f)).2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hle, hcoe⟩
  · rintro ⟨L, hL⟩
    refine ⟨‖L‖, norm_nonneg L, fun f hf ↦ ?_⟩
    let fLp : Lp ℂ q μ := hf.toLp f
    have hfLp_d : (fLp : ℂ → ℂ) =ᵐ[diskArea] f := by
      have h := hf.coeFn_toLp; rwa [EventuallyEq, hae_eq] at h
    have hae_L : (L fLp : ℂ → ℂ) =ᵐ[μ] hardyKernelOp α f :=
      (funext fun z ↦ hardyKernelOp_congr_ae hfLp_d z : hardyKernelOp α fLp = _) ▸ hL fLp
    refine ⟨(Lp.memLp (L fLp)).ae_eq hae_L, ?_⟩
    rw [← eLpNorm_congr_ae hae_L, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (L fLp)),
      ← Lp.norm_def, ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← Lp.norm_toLp f hf,
      ← ENNReal.ofReal_mul (norm_nonneg L)]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm fLp)

end Papers.arxiv_2504_09992
