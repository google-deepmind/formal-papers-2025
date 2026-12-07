module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.BrownianMotion.Basic
public import Papers.arxiv_2503_04575.ApproxFBM
public import TauCeti.Probability.BrownianMotion.Integral.Wiener

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Wiener Stochastic Integral Representation of Fractional Brownian Motion and Theorem 2

Formalization under standard Lean axioms of the Decreusefond–Üstünel Wiener integral construction
`B_H(t) = ∫_0^t k_H(t, τ) dB(τ)` (Eq. (1)), its centered Gaussian process and covariance
`R_H(t, τ) = (t^{2H} + τ^{2H} - |t - τ|^{2H}) / 2` properties, the independent standard normal
Wiener–Legendre sequence `𝒱_j = ∫_0^T P̂(j, t) dB(t)` (Eq. (9)), the pointwise `L²(P)`
orthogonal series expansion (Eq. (8)), and Theorem 2 directly for the Wiener-integral process
`B_H` (for the truncated matrix `K̄^H`, piecewise `K̃^H`, and unified `K̃_A^H` / `K̃_B^H`),
from Konstantin A. Rybakov, *On Approximate Representation of Fractional Brownian Motion*
(`arXiv:2503.04575v3`, `Rybakov_arXiv_v3.tex`).

## Main declarations

- **Wiener-integral fBm (Eq. (1)) & covariance `R_H`**: `fbmKernelIccLp`,
  `fbmKernelTimeLp`, `fbmKernelTimeHorizonLp`, `fbmWienerProcess`,
  `fbmWienerProcess_eq_wienerIntegral_horizon`, `isGaussianProcess_fbmWienerProcess`,
  `integral_fbmWienerProcess_eq_zero`, `covariance_fbmWienerProcess_eq_fbmCov`.
- **Wiener–Legendre Gaussian sequence (Eq. (9)) & expansion (Eq. (8))**:
  `wienerLegendreRV`, `hasLaw_wienerLegendreRV`, `iIndepFun_wienerLegendreRV`,
  `hasSum_fbmWienerProcess`.
- **Theorem 2 directly from `B_H`**:
  `integral_fbmWienerProcess_sub_fbmMatrixPolyApprox_sq`,
  `integral_fbmWienerProcess_sub_fbmPolyApprox_sq`,
  `integral_fbmWienerProcess_sub_fbmPolyApproxStar_sq`,
  `integral_fbmWienerProcess_sub_fbmPolyApproxStarA_sq`,
  `integral_fbmWienerProcess_sub_fbmPolyApproxStarB_sq`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 2 (Eq. (1) and covariance `R_H`, lines 93–102); Section 3
(Eqs. (8)–(9), lines 169–178); Section 5 (Theorem 2, Eqs. (27)–(28), lines 424–575).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

section WienerIntegralRepresentation

private lemma map_coe_timeMeasure_eq (T : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (TauCeti.Probability.timeMeasure T) =
      volume.restrict (Set.Ioc 0 (T : ℝ)) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    TauCeti.Probability.timeMeasure_apply T (hs.preimage NNReal.continuous_coe.measurable),
    Measure.restrict_apply hs]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hy3⟩ ↦ hy3 ▸ ⟨hy1, hy2⟩,
    fun ⟨hx1, hx2, hx3⟩ ↦ ⟨⟨x, hx2.le⟩, ⟨hx1, hx2, hx3⟩, rfl⟩⟩

private lemma mp_coe_timeMeasure (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (TauCeti.Probability.timeMeasure T)
      (volume.restrict (Set.Ioc 0 (T : ℝ))) :=
  ⟨NNReal.continuous_coe.measurable, map_coe_timeMeasure_eq T⟩

private lemma coeFn_sum_Lp_wiener {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → Lp E 2 μ) :
    ⇑(∑ a ∈ s, f a) =ᵐ[μ] fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

/-- The kernel `τ ↦ k_H(t, τ)` as an element of `L²([0, T])`. -/
def fbmKernelIccLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T t : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Icc 0 T)) :=
  (memLp_fbmKernel_diag_Icc hH0 hH1 t T).toLp (fbmKernel H t)

private lemma coeFn_fbmKernelIccLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T t : ℝ) :
    ⇑(fbmKernelIccLp hH0 hH1 T t) =ᵐ[volume.restrict (Set.Icc 0 T)] fbmKernel H t :=
  (memLp_fbmKernel_diag_Icc hH0 hH1 t T).coeFn_toLp

/-- The kernel `τ ↦ k_H(t, τ)` as an element of `L²(TauCeti.Probability.timeMeasure t)`. -/
def fbmKernelTimeLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    Lp ℝ 2 (TauCeti.Probability.timeMeasure t) :=
  hatLegendreTimeIso t (fbmKernelIccLp hH0 hH1 (t : ℝ) (t : ℝ))

/-- The kernel `τ ↦ k_H(t, τ)` as an element of `L²(TauCeti.Probability.timeMeasure T)`. -/
def fbmKernelTimeHorizonLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T t : ℝ≥0) :
    Lp ℝ 2 (TauCeti.Probability.timeMeasure T) :=
  hatLegendreTimeIso T (fbmKernelIccLp hH0 hH1 (T : ℝ) (t : ℝ))

private lemma coeFn_fbmKernelTimeHorizonLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T t : ℝ≥0) :
    ⇑(fbmKernelTimeHorizonLp hH0 hH1 T t) =ᵐ[TauCeti.Probability.timeMeasure T]
      fun s : ℝ≥0 ↦ fbmKernel H (t : ℝ) (s : ℝ) := by
  have hae : ⇑(fbmKernelIccLp hH0 hH1 (T : ℝ) (t : ℝ)) =ᵐ[volume.restrict (Set.Ioc 0 (T : ℝ))]
      fbmKernel H (t : ℝ) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact coeFn_fbmKernelIccLp hH0 hH1 (T : ℝ) (t : ℝ)
  filter_upwards [coeFn_hatLegendreTimeIso T _,
    (mp_coe_timeMeasure T).quasiMeasurePreserving.ae_eq_comp hae] with s hs1 hs2
  exact hs1.trans hs2

private lemma hatLegendreTimeIso_hatLegendreHilbertBasis (T : ℝ≥0) (hT : 0 < T) (j : ℕ) :
    hatLegendreTimeIso T (hatLegendreHilbertBasis (T : ℝ) (NNReal.coe_pos.mpr hT) j) =
      hatLegendreTimeHilbertBasis T hT j := by
  refine Lp.ext ?_
  have h1 : ⇑(hatLegendreHilbertBasis (T : ℝ) (NNReal.coe_pos.mpr hT) j) =ᵐ[
      volume.restrict (Set.Ioc 0 (T : ℝ))] hatLegendrePoly (T : ℝ) j := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact coeFn_hatLegendreHilbertBasis (T : ℝ) (NNReal.coe_pos.mpr hT) j
  filter_upwards [coeFn_hatLegendreTimeIso T _,
    (mp_coe_timeMeasure T).quasiMeasurePreserving.ae_eq_comp h1,
    coeFn_hatLegendreTimeHilbertBasis T hT j] with s hs1 hs2 hs3
  exact (hs1.trans hs2).trans hs3.symm

private lemma timeMeasureExtendLp_fbmKernelTimeLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {t T : ℝ≥0} (htT : t ≤ T) :
    TauCeti.Probability.timeMeasureExtendLp ℝ htT (fbmKernelTimeLp hH0 hH1 t) =
      fbmKernelTimeHorizonLp hH0 hH1 T t := by
  refine Lp.ext ?_
  have h1 := TauCeti.Probability.coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) htT
    (show ⇑(fbmKernelTimeLp hH0 hH1 t) =ᵐ[TauCeti.Probability.timeMeasure t]
        fun s : ℝ≥0 ↦ fbmKernel H (t : ℝ) (s : ℝ) from
      coeFn_fbmKernelTimeHorizonLp hH0 hH1 t t)
  have h2 := coeFn_fbmKernelTimeHorizonLp hH0 hH1 T t
  filter_upwards [h1, h2, TauCeti.Probability.ae_mem_Ioc_timeMeasure T] with s hs1 hs2 hs_mem
  rw [hs1, hs2]
  by_cases hst : s ∈ Set.Ioc 0 t
  · simp [hst]
  · rw [Set.indicator_of_notMem hst]
    have hgt : t < s := by
      rw [Set.mem_Ioc, not_and, not_le] at hst
      exact hst hs_mem.1
    rw [fbmKernel_def]
    split_ifs with h
    · exact absurd h.2 (not_lt_of_gt (NNReal.coe_lt_coe.mpr hgt))
    · rfl

/-- **Fractional Brownian motion via Decreusefond–Üstünel Wiener integral**
(`B_H(t) = ∫_0^t k_H(t, τ) dB(τ)`, Eq. (1), line 101), constructed directly
from a pre-Brownian motion `B`. -/
def fbmWienerProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  hB.wienerIntegral t (fbmKernelTimeLp hH0 hH1 t) ω

/-- For `t ≤ T`, the Wiener integral `∫_0^t k_H(t, τ) dB(τ)` coincides almost surely with the
horizon-`T` integral `∫_0^T k_H(t, τ) dB(τ)`. -/
theorem fbmWienerProcess_eq_wienerIntegral_horizon {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {t T : ℝ≥0} (htT : t ≤ T) :
    fbmWienerProcess hB hH0 hH1 t =ᵐ[P]
      ⇑(hB.wienerIntegral T (fbmKernelTimeHorizonLp hH0 hH1 T t)) := by
  have heq : hB.wienerIntegral t (fbmKernelTimeLp hH0 hH1 t) =
      hB.wienerIntegral T (fbmKernelTimeHorizonLp hH0 hH1 T t) := by
    rw [← timeMeasureExtendLp_fbmKernelTimeLp hH0 hH1 htT,
      IsPreBrownianReal.wienerIntegral_timeMeasureExtendLp]
  change ⇑(hB.wienerIntegral t (fbmKernelTimeLp hH0 hH1 t)) =ᵐ[P] _
  rw [heq]

/-- The Wiener-integral process `fbmWienerProcess` is a Gaussian process (line 93). -/
theorem isGaussianProcess_fbmWienerProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IsGaussianProcess (fbmWienerProcess hB hH0 hH1) P := by
  refine ⟨fun I ↦ ?_⟩
  let T : ℝ≥0 := I.sup id
  let Y : ℝ≥0 → Ω → ℝ := fun t ↦ ⇑(hB.wienerIntegral T (fbmKernelTimeHorizonLp hH0 hH1 T t))
  have hY : IsGaussianProcess Y P :=
    (hB.isGaussianProcess_wienerIntegral T).comp_right (fbmKernelTimeHorizonLp hH0 hH1 T)
  have hae : (fun ω ↦ I.restrict (fbmWienerProcess hB hH0 hH1 · ω)) =ᵐ[P]
      (fun ω ↦ I.restrict (Y · ω)) := by
    have hpt : ∀ t : I, ∀ᵐ ω ∂P, fbmWienerProcess hB hH0 hH1 t.1 ω = Y t.1 ω :=
      fun t ↦ fbmWienerProcess_eq_wienerIntegral_horizon hB hH0 hH1 (Finset.le_sup (f := id) t.2)
    filter_upwards [ae_all_iff.mpr hpt] with ω hω
    ext t; exact hω t
  exact ProbabilityTheory.HasGaussianLaw.congr (hY.hasGaussianLaw I) hae.symm

/-- The Wiener-integral process `fbmWienerProcess` is centered: `E[B_H(t)] = 0` (line 93). -/
theorem integral_fbmWienerProcess_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) :
    ∫ ω : Ω, fbmWienerProcess hB hH0 hH1 t ω ∂P = 0 :=
  hB.integral_wienerIntegral t (fbmKernelTimeLp hH0 hH1 t)

/-- **Covariance identity for `B_H`** (lines 93–96 & 123–126):
`cov[B_H(t), B_H(τ); P] = R_H(t, τ) = (t^{2H} + τ^{2H} - |t - τ|^{2H}) / 2`. -/
theorem covariance_fbmWienerProcess_eq_fbmCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t τ : ℝ≥0) :
    cov[fbmWienerProcess hB hH0 hH1 t, fbmWienerProcess hB hH0 hH1 τ; P] =
      ProbabilityTheory.fbmCov H t τ := by
  let T : ℝ≥0 := max t τ
  have h1 := fbmWienerProcess_eq_wienerIntegral_horizon hB hH0 hH1 (le_max_left t τ)
  have h2 := fbmWienerProcess_eq_wienerIntegral_horizon hB hH0 hH1 (le_max_right t τ)
  have hcov : cov[fbmWienerProcess hB hH0 hH1 t, fbmWienerProcess hB hH0 hH1 τ; P] =
      cov[⇑(hB.wienerIntegral T (fbmKernelTimeHorizonLp hH0 hH1 T t)),
        ⇑(hB.wienerIntegral T (fbmKernelTimeHorizonLp hH0 hH1 T τ)); P] := by
    simp only [covariance]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, hω2]
  rw [hcov, hB.covariance_wienerIntegral T, fbmKernelTimeHorizonLp, fbmKernelTimeHorizonLp,
    LinearIsometryEquiv.inner_map_map, MeasureTheory.L2.inner_def]
  have hint : (∫ θ : ℝ, inner ℝ (fbmKernelIccLp hH0 hH1 (T : ℝ) (t : ℝ) θ)
        (fbmKernelIccLp hH0 hH1 (T : ℝ) (τ : ℝ) θ)
        ∂(volume.restrict (Set.Icc (0 : ℝ) T))) =
      ∫ θ in Set.Icc (0 : ℝ) T, fbmKernel H t θ * fbmKernel H τ θ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fbmKernelIccLp hH0 hH1 (T : ℝ) (t : ℝ),
      coeFn_fbmKernelIccLp hH0 hH1 (T : ℝ) (τ : ℝ)] with θ hθ1 hθ2
    rw [hθ1, hθ2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint, integral_Icc_fbmKernel_mul_eq_fbmCov hH0 hH1 (NNReal.coe_le_coe.mpr (le_max_left t τ))
    (NNReal.coe_le_coe.mpr (le_max_right t τ))]

/-- **Wiener–Legendre Gaussian sequence** (`𝒱_j = ∫_0^T P̂(j, t) dB(t)`, Eq. (9),
line 175) constructed directly as Wiener integrals against the orthonormal Legendre basis. -/
def wienerLegendreRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ) (hT : 0 < T) (j : ℕ) (ω : Ω) : ℝ :=
  hB.wienerIntegral ⟨T, hT.le⟩ (hatLegendreTimeHilbertBasis ⟨T, hT.le⟩ hT j) ω

/-- Each `wienerLegendreRV` is standard normal `N(0, 1)` (Eq. (9), line 177). -/
theorem hasLaw_wienerLegendreRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ) (hT : 0 < T) (j : ℕ) :
    HasLaw (wienerLegendreRV hB T hT j) (gaussianReal 0 1) P := by
  have hlaw := hB.hasLaw_wienerIntegral ⟨T, hT.le⟩
    (hatLegendreTimeHilbertBasis ⟨T, hT.le⟩ hT j)
  have hnorm : ‖hatLegendreTimeHilbertBasis ⟨T, hT.le⟩ hT j‖₊ ^ 2 = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_pow, NNReal.coe_one, coe_nnNorm,
      (hatLegendreTimeHilbertBasis ⟨T, hT.le⟩ hT).orthonormal.1 j, one_pow]
  rwa [hnorm] at hlaw

/-- The Wiener–Legendre Gaussian variables `(𝒱_j)_{j ∈ ℕ}` are mutually independent
(Eq. (9), line 177). -/
theorem iIndepFun_wienerLegendreRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ) (hT : 0 < T) :
    iIndepFun (wienerLegendreRV hB T hT) P := by
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let e : ℕ → Lp ℝ 2 (TauCeti.Probability.timeMeasure Tnn) :=
    fun j ↦ hatLegendreTimeHilbertBasis Tnn hT j
  let X : ℕ → Unit → Ω → ℝ := fun j _ ↦ wienerLegendreRV hB T hT j
  have hgp : IsGaussianProcess (fun (p : (j : ℕ) × Unit) ω ↦ X p.1 p.2 ω) P :=
    (hB.isGaussianProcess_wienerIntegral Tnn).comp_right (fun p : (j : ℕ) × Unit ↦ e p.1)
  have hmX : ∀ j (u : Unit), AEMeasurable (X j u) P :=
    fun j _ ↦ (hasLaw_wienerLegendreRV hB T hT j).aemeasurable
  have hcov : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ (u₁ u₂ : Unit), cov[X j₁ u₁, X j₂ u₂; P] = 0 := by
    intro j₁ j₂ hj _ _
    change cov[⇑(hB.wienerIntegral Tnn (e j₁)), ⇑(hB.wienerIntegral Tnn (e j₂)); P] = 0
    rw [hB.covariance_wienerIntegral Tnn (e j₁) (e j₂),
      (hatLegendreTimeHilbertBasis Tnn hT).orthonormal.2 hj]
  have hind := IsGaussianProcess.iIndepFun_of_covariance_eq_zero hgp hmX hcov
  exact hind.comp (fun _ f ↦ f ()) (fun _ ↦ measurable_pi_apply ())

/-- **Pointwise `L²(P)` orthogonal expansion of `B_H(t)`** (Eq. (8), line 171):
for every `t ∈ [0, T]`, `B_H(t) = ∑' j, (∫_0^T k_H(t, τ) P̂(j, τ) dτ) 𝒱_j` in `L²(P)`. -/
theorem hasSum_fbmWienerProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) {t : ℝ≥0} (htT : (t : ℝ) ≤ T) :
    HasSum (fun j : ℕ ↦
        (∫ τ in Set.Icc 0 T, fbmKernel H (t : ℝ) τ * hatLegendrePoly T j τ) •
          hB.wienerIntegral ⟨T, hT.le⟩ (hatLegendreTimeHilbertBasis ⟨T, hT.le⟩ hT j))
      (hB.wienerIntegral t (fbmKernelTimeLp hH0 hH1 t)) := by
  obtain ⟨Tnn, rfl⟩ : ∃ Tnn : ℝ≥0, (Tnn : ℝ) = T := ⟨⟨T, hT.le⟩, rfl⟩
  have htTnn : t ≤ Tnn := NNReal.coe_le_coe.mp htT
  have hbasis := (hatLegendreTimeHilbertBasis Tnn hT).hasSum_repr
    (fbmKernelTimeHorizonLp hH0 hH1 Tnn t)
  have hpush := (hB.wienerIntegral Tnn).toContinuousLinearMap.hasSum hbasis
  rw [← IsPreBrownianReal.wienerIntegral_timeMeasureExtendLp hB htTnn (fbmKernelTimeLp hH0 hH1 t),
    timeMeasureExtendLp_fbmKernelTimeLp hH0 hH1 htTnn]
  refine hpush.congr_fun fun j ↦ ?_
  rw [map_smul, LinearIsometry.coe_toContinuousLinearMap, HilbertBasis.repr_apply_apply]
  congr 1
  symm
  rw [MeasureTheory.L2.inner_def]
  have h1 : (∫ s : ℝ≥0, inner ℝ (hatLegendreTimeHilbertBasis Tnn hT j s)
        (fbmKernelTimeHorizonLp hH0 hH1 Tnn t s) ∂TauCeti.Probability.timeMeasure Tnn) =
      ∫ s : ℝ≥0, fbmKernel H (t : ℝ) (s : ℝ) * hatLegendrePoly (Tnn : ℝ) j (s : ℝ)
        ∂TauCeti.Probability.timeMeasure Tnn := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hatLegendreTimeHilbertBasis Tnn hT j,
      coeFn_fbmKernelTimeHorizonLp hH0 hH1 Tnn t] with s hs1 hs2
    rw [hs1, hs2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hg_meas : AEStronglyMeasurable
      (fun τ : ℝ ↦ fbmKernel H (t : ℝ) τ * hatLegendrePoly (Tnn : ℝ) j τ)
      (Measure.map ((↑) : ℝ≥0 → ℝ) (TauCeti.Probability.timeMeasure Tnn)) := by
    rw [(mp_coe_timeMeasure Tnn).map_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (memLp_fbmKernel_diag_Icc hH0 hH1 (t : ℝ) (Tnn : ℝ)).aestronglyMeasurable.mul
      (continuous_hatLegendrePoly (Tnn : ℝ) j).aestronglyMeasurable
  rw [h1, ← MeasureTheory.integral_map NNReal.continuous_coe.aemeasurable hg_meas,
    (mp_coe_timeMeasure Tnn).map_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **Theorem 2 directly from the Wiener integral `B_H`** (Theorem 2, line 464):
for any `L × L` matrix `M`, the time-integrated mean square error between `fbmWienerProcess` and
`fbmMatrixPolyApprox` equals `T^{2H + 1} / (2H + 1) - ‖K̄^H‖² + ‖K̄^H - M‖²`. -/
theorem integral_fbmWienerProcess_sub_fbmMatrixPolyApprox_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H T : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) :
    ∫ t in Set.Icc 0 T, ∫ ω : Ω,
        (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmMatrixPolyApprox T M (wienerLegendreRV hB T hT) t ω) ^ 2 ∂P =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) +
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - M) := by
  obtain ⟨Tnn, rfl⟩ : ∃ Tnn : ℝ≥0, (Tnn : ℝ) = T := ⟨⟨T, hT.le⟩, rfl⟩
  let V := wienerLegendreRV hB (Tnn : ℝ) hT
  have hpointwise : ∀ t ∈ Set.Icc (0 : ℝ) (Tnn : ℝ),
      (∫ ω : Ω, (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmMatrixPolyApprox (Tnn : ℝ) M V t ω) ^ 2 ∂P) =
        ∫ τ in Set.Icc (0 : ℝ) (Tnn : ℝ), (fbmKernel H t τ -
          ∑ i : Fin L, ∑ j : Fin L,
            M i j * hatLegendrePoly (Tnn : ℝ) i.1 t * hatLegendrePoly (Tnn : ℝ) j.1 τ) ^ 2 := by
    intro t ht
    have ht_nn_le : t.toNNReal ≤ Tnn := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    let k_t : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) (Tnn : ℝ))) :=
      fbmKernelIccLp hH0 hH1 (Tnn : ℝ) t
    let p_t : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) (Tnn : ℝ))) :=
      ∑ i : Fin L, ∑ j : Fin L,
        (M i j * hatLegendrePoly (Tnn : ℝ) i.1 t) • hatLegendreHilbertBasis (Tnn : ℝ) hT j.1
    have hW1 : hB.wienerIntegral t.toNNReal (fbmKernelTimeLp hH0 hH1 t.toNNReal) =
        hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn k_t) := by
      rw [← IsPreBrownianReal.wienerIntegral_timeMeasureExtendLp hB ht_nn_le
        (fbmKernelTimeLp hH0 hH1 t.toNNReal), timeMeasureExtendLp_fbmKernelTimeLp hH0 hH1 ht_nn_le]
      congr 1; rw [fbmKernelTimeHorizonLp, ht_coe]
    have hW2 : ⇑(hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn p_t)) =ᵐ[P]
        fun ω ↦ fbmMatrixPolyApprox (Tnn : ℝ) M V t ω := by
      have hp_eq : hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn p_t) =
          ∑ i : Fin L, ∑ j : Fin L,
            (M i j * hatLegendrePoly (Tnn : ℝ) i.1 t) •
              hB.wienerIntegral Tnn (hatLegendreTimeHilbertBasis Tnn hT j.1) := by
        dsimp only [p_t]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, hatLegendreTimeIso_hatLegendreHilbertBasis Tnn hT j.1]
      rw [hp_eq]
      let f : Fin L × Fin L → Lp ℝ 2 P := fun q ↦
        (M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 t) •
          hB.wienerIntegral Tnn (hatLegendreTimeHilbertBasis Tnn hT q.2.1)
      have hsum_f : (∑ i : Fin L, ∑ j : Fin L,
            (M i j * hatLegendrePoly (Tnn : ℝ) i.1 t) •
              hB.wienerIntegral Tnn (hatLegendreTimeHilbertBasis Tnn hT j.1)) =
          ∑ q : Fin L × Fin L, f q := (Fintype.sum_prod_type f).symm
      have hsmul_f : ∀ q : Fin L × Fin L, ⇑(f q) =ᵐ[P]
          fun ω ↦ M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 t * V q.2.1 ω := fun q ↦
        Lp.coeFn_smul (M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 t)
          (hB.wienerIntegral Tnn (hatLegendreTimeHilbertBasis Tnn hT q.2.1))
      filter_upwards [hsum_f ▸ coeFn_sum_Lp_wiener Finset.univ f,
        ae_all_iff.mpr hsmul_f] with ω hω1 hω2
      rw [hω1]
      simp_rw [hω2, Fintype.sum_prod_type]
      rw [fbmMatrixPolyApprox_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fbmMatrixCoeff_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hL2P : (∫ ω : Ω, (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmMatrixPolyApprox (Tnn : ℝ) M V t ω) ^ 2 ∂P) =
        ‖hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn k_t) -
          hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn p_t)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn k_t))
        (hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn p_t)), hW2] with ω hω1 hω2
      rw [fbmWienerProcess, hW1, hω1, Pi.sub_apply, hω2, RCLike.inner_apply, conj_trivial, sq]
    have hisom : ‖hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn k_t) -
          hB.wienerIntegral Tnn (hatLegendreTimeIso Tnn p_t)‖ ^ 2 =
        ‖k_t - p_t‖ ^ 2 := by
      rw [← map_sub (hB.wienerIntegral Tnn), (hB.wienerIntegral Tnn).norm_map,
        ← map_sub (hatLegendreTimeIso Tnn), (hatLegendreTimeIso Tnn).norm_map]
    have hL2T : ‖k_t - p_t‖ ^ 2 =
        ∫ τ in Set.Icc (0 : ℝ) (Tnn : ℝ), (fbmKernel H t τ -
          ∑ i : Fin L, ∑ j : Fin L,
            M i j * hatLegendrePoly (Tnn : ℝ) i.1 t * hatLegendrePoly (Tnn : ℝ) j.1 τ) ^ 2 := by
      let g : Fin L × Fin L → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) (Tnn : ℝ))) := fun q ↦
        (M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 t) •
          hatLegendreHilbertBasis (Tnn : ℝ) hT q.2.1
      have hp_sum : p_t = ∑ q : Fin L × Fin L, g q := (Fintype.sum_prod_type g).symm
      have hg_ae : ∀ q : Fin L × Fin L,
          ⇑(g q) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) (Tnn : ℝ))]
            fun τ ↦ M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 t *
              hatLegendrePoly (Tnn : ℝ) q.2.1 τ := by
        intro q
        filter_upwards [Lp.coeFn_smul (M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 t)
            (hatLegendreHilbertBasis (Tnn : ℝ) hT q.2.1),
          coeFn_hatLegendreHilbertBasis (Tnn : ℝ) hT q.2.1] with τ hτ1 hτ2
        rw [hτ1, Pi.smul_apply, smul_eq_mul, hτ2, mul_assoc]
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub k_t p_t, coeFn_fbmKernelIccLp hH0 hH1 (Tnn : ℝ) t,
        hp_sum ▸ coeFn_sum_Lp_wiener Finset.univ g, ae_all_iff.mpr hg_ae] with τ hτ1 hτ2 hτ3 hτ4
      rw [hτ1, Pi.sub_apply, hτ2, hτ3]
      simp_rw [hτ4, Fintype.sum_prod_type, mul_assoc]
      rw [RCLike.inner_apply, conj_trivial, sq]
    rw [hL2P, hisom, hL2T]
  rw [setIntegral_congr_fun measurableSet_Icc hpointwise]
  let μT : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (Tnn : ℝ))
  let Q : Lp ℝ 2 (μT.prod μT) := ∑ i : Fin L, ∑ j : Fin L,
    M i j • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1)
  let P_L : Lp ℝ 2 (μT.prod μT) := ∑ i : Fin L, ∑ j : Fin L,
    truncMatrix (fbmKernelMatrix H (Tnn : ℝ)) L i j •
      hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1)
  let D : Lp ℝ 2 (μT.prod μT) := fbmKernelProdLp hH0 hH1 hT - Q
  have hD_ae : ⇑D =ᵐ[μT.prod μT] fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2 -
      ∑ i : Fin L, ∑ j : Fin L,
        M i j * hatLegendrePoly (Tnn : ℝ) i.1 p.1 * hatLegendrePoly (Tnn : ℝ) j.1 p.2 := by
    let g : Fin L × Fin L → Lp ℝ 2 (μT.prod μT) :=
      fun q ↦ M q.1 q.2 • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (q.1.1, q.2.1)
    have hQ_sum : Q = ∑ q : Fin L × Fin L, g q := (Fintype.sum_prod_type g).symm
    have hg_ae : ∀ q : Fin L × Fin L, ⇑(g q) =ᵐ[μT.prod μT] fun p : ℝ × ℝ ↦
        M q.1 q.2 * hatLegendrePoly (Tnn : ℝ) q.1.1 p.1 *
          hatLegendrePoly (Tnn : ℝ) q.2.1 p.2 := by
      intro q
      filter_upwards [Lp.coeFn_smul (M q.1 q.2)
          (hatLegendreProdHilbertBasis (Tnn : ℝ) hT (q.1.1, q.2.1)),
        coeFn_hatLegendreProdHilbertBasis (Tnn : ℝ) hT (q.1.1, q.2.1)] with p hp1 hp2
      rw [hp1, Pi.smul_apply, smul_eq_mul, hp2, mul_assoc]
    filter_upwards [Lp.coeFn_sub (fbmKernelProdLp hH0 hH1 hT) Q,
      coeFn_fbmKernelProdLp hH0 hH1 hT, hQ_sum ▸ coeFn_sum_Lp_wiener Finset.univ g,
      ae_all_iff.mpr hg_ae] with p hp1 hp2 hp3 hp4
    rw [hp1, Pi.sub_apply, hp2, hp3]
    simp_rw [hp4, Fintype.sum_prod_type]
  have hD_sq_int : Integrable (fun p : ℝ × ℝ ↦ (D p) ^ 2) (μT.prod μT) :=
    (Lp.memLp D).integrable_sq
  have hfun_int : Integrable (fun p : ℝ × ℝ ↦ (fbmKernel H p.1 p.2 -
      ∑ i : Fin L, ∑ j : Fin L,
        M i j * hatLegendrePoly (Tnn : ℝ) i.1 p.1 *
          hatLegendrePoly (Tnn : ℝ) j.1 p.2) ^ 2) (μT.prod μT) :=
    hD_sq_int.congr (by filter_upwards [hD_ae] with p hp; rw [hp])
  have hfubini : (∫ t : ℝ, ∫ τ : ℝ, (fbmKernel H t τ -
      ∑ i : Fin L, ∑ j : Fin L,
        M i j * hatLegendrePoly (Tnn : ℝ) i.1 t *
          hatLegendrePoly (Tnn : ℝ) j.1 τ) ^ 2 ∂μT ∂μT) =
      ‖D‖ ^ 2 := by
    rw [← integral_prod _ hfun_int, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hD_ae] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, sq]
  have hinner_k_PL : ∀ i j : Fin L,
      inner ℝ (fbmKernelProdLp hH0 hH1 hT - P_L)
        (hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1)) = 0 := by
    intro i j
    rw [inner_sub_left, real_inner_comm, inner_hatLegendreProdHilbertBasis_fbmKernelProdLp]
    let f : Fin L × Fin L → Lp ℝ 2 (μT.prod μT) := fun q ↦
      truncMatrix (fbmKernelMatrix H (Tnn : ℝ)) L q.1 q.2 •
        hatLegendreProdHilbertBasis (Tnn : ℝ) hT (q.1.1, q.2.1)
    have hPL_sum : P_L = ∑ q : Fin L × Fin L, f q := (Fintype.sum_prod_type f).symm
    rw [hPL_sum, sum_inner, Finset.sum_eq_single (i, j)]
    · rw [inner_smul_left, conj_trivial]
      change fbmKernelMatrix H (Tnn : ℝ) i.1 j.1 -
          truncMatrix (fbmKernelMatrix H (Tnn : ℝ)) L i j *
            inner ℝ (hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1))
              (hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1)) = 0
      rw [real_inner_self_eq_norm_sq,
        (hatLegendreProdHilbertBasis (Tnn : ℝ) hT).orthonormal.1 (i.1, j.1),
        one_pow, mul_one, truncMatrix_apply, sub_self]
    · intro q _ hq
      have hne : (q.1.1, q.2.1) ≠ (i.1, j.1) := fun h ↦
        hq (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
      rw [inner_smul_left, conj_trivial,
        (hatLegendreProdHilbertBasis (Tnn : ℝ) hT).orthonormal.2 hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ (i, j)) hnot
  have hPL_Q : P_L - Q = ∑ i : Fin L, ∑ j : Fin L,
      (truncMatrix (fbmKernelMatrix H (Tnn : ℝ)) L - M) i j •
        hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1) := by
    dsimp [P_L, Q]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  have horth1 : inner ℝ (fbmKernelProdLp hH0 hH1 hT - P_L) P_L = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, hinner_k_PL i j, mul_zero]
  have horth2 : inner ℝ (fbmKernelProdLp hH0 hH1 hT - P_L) (P_L - Q) = 0 := by
    rw [hPL_Q, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, hinner_k_PL i j, mul_zero]
  have hnorm_sum (A : Matrix (Fin L) (Fin L) ℝ) :
      ‖∑ i : Fin L, ∑ j : Fin L,
          A i j • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j.1)‖ ^ 2 =
        frobeniusNormSq A := by
    have he := (hatLegendreProdHilbertBasis (Tnn : ℝ) hT).orthonormal
    have hrow : Pairwise fun i₁ i₂ : Fin L ↦
        inner ℝ (∑ j : Fin L, A i₁ j • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i₁.1, j.1))
          (∑ j : Fin L, A i₂ j • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i₂.1, j.1)) = 0 := by
      intro i₁ i₂ hi
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
      have hne : (i₁.1, j₁.1) ≠ (i₂.1, j₂.1) := fun h ↦ hi (Fin.ext (congrArg Prod.fst h))
      rw [inner_smul_left, inner_smul_right, conj_trivial, he.2 hne, mul_zero, mul_zero]
    have hcol (i : Fin L) : Pairwise fun j₁ j₂ : Fin L ↦
        inner ℝ (A i j₁ • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j₁.1))
          (A i j₂ • hatLegendreProdHilbertBasis (Tnn : ℝ) hT (i.1, j₂.1)) = 0 := by
      intro j₁ j₂ hj
      have hne : (i.1, j₁.1) ≠ (i.1, j₂.1) := fun h ↦ hj (Fin.ext (congrArg Prod.snd h))
      rw [inner_smul_left, inner_smul_right, conj_trivial, he.2 hne, mul_zero, mul_zero]
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
        (hrow.set_pairwise (↑(Finset.univ : Finset (Fin L)))), frobeniusNormSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      ((hcol i).set_pairwise (↑(Finset.univ : Finset (Fin L))))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, he.1 (i.1, j.1), mul_one, sq_abs]
  have hpyth_k : ‖fbmKernelProdLp hH0 hH1 hT‖ ^ 2 =
      ‖fbmKernelProdLp hH0 hH1 hT - P_L‖ ^ 2 + ‖P_L‖ ^ 2 := by
    have hsp : fbmKernelProdLp hH0 hH1 hT = (fbmKernelProdLp hH0 hH1 hT - P_L) + P_L :=
      (sub_add_cancel _ _).symm
    conv_lhs => rw [hsp]
    rw [norm_add_sq_real, horth1, mul_zero, add_zero]
  have hpyth_D : ‖D‖ ^ 2 = ‖fbmKernelProdLp hH0 hH1 hT - P_L‖ ^ 2 + ‖P_L - Q‖ ^ 2 := by
    have hsp : D = (fbmKernelProdLp hH0 hH1 hT - P_L) + (P_L - Q) := by dsimp [D]; abel
    conv_lhs => rw [hsp]
    rw [norm_add_sq_real, horth2, mul_zero, add_zero]
  change (∫ t : ℝ, ∫ τ : ℝ, (fbmKernel H t τ -
      ∑ i : Fin L, ∑ j : Fin L,
        M i j * hatLegendrePoly (Tnn : ℝ) i.1 t *
          hatLegendrePoly (Tnn : ℝ) j.1 τ) ^ 2 ∂μT ∂μT) = _
  rw [hfubini, hpyth_D]
  have hk_norm := norm_sq_fbmKernelProdLp hH0 hH1 hT
  have hPL_norm : ‖P_L‖ ^ 2 = frobeniusNormSq (truncMatrix (fbmKernelMatrix H (Tnn : ℝ)) L) :=
    hnorm_sum _
  have hdiff_norm : ‖P_L - Q‖ ^ 2 =
      frobeniusNormSq (truncMatrix (fbmKernelMatrix H (Tnn : ℝ)) L - M) := by
    rw [hPL_Q, hnorm_sum]
  linarith

/-- **Theorem 2, first formula, directly from the Wiener integral `B_H`**
(Theorem 2, line 464):
`∫_0^T E[(B_H(t) - B̃_H(t))^2] dt = T^{2H + 1} / (2H + 1) - ‖K̄^H‖²`. -/
theorem integral_fbmWienerProcess_sub_fbmPolyApprox_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H T : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    ∫ t in Set.Icc 0 T, ∫ ω : Ω,
        (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmPolyApprox H T L (wienerLegendreRV hB T hT) t ω) ^ 2 ∂P =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) := by
  have hpt (t : ℝ) (ω : Ω) :
      fbmMatrixPolyApprox T (truncMatrix (fbmKernelMatrix H T) L)
          (wienerLegendreRV hB T hT) t ω =
        fbmPolyApprox H T L (wienerLegendreRV hB T hT) t ω :=
    fbmMatrixPolyApprox_truncMatrix_eq_fbmPolyApprox H T L (wienerLegendreRV hB T hT) t ω
  simp_rw [← hpt]
  rw [integral_fbmWienerProcess_sub_fbmMatrixPolyApprox_sq hB hH0 hH1 hT
    (truncMatrix (fbmKernelMatrix H T) L), sub_self,
    (frobeniusNormSq_eq_zero_iff (0 : Matrix (Fin L) (Fin L) ℝ)).mpr rfl, add_zero]

/-- **Theorem 2, second formula, directly from the Wiener integral `B_H`**
(Theorem 2, line 464):
`∫_0^T E[(B_H(t) - B̃_H^*(t))^2] dt = T^{2H + 1} / (2H + 1) - ‖K̄^H‖² + ‖K̄^H - K̃^H‖²`. -/
theorem integral_fbmWienerProcess_sub_fbmPolyApproxStar_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H T : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    ∫ t in Set.Icc 0 T, ∫ ω : Ω,
        (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmPolyApproxStar H T L (wienerLegendreRV hB T hT) t ω) ^ 2 ∂P =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) +
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrix H T L) := by
  simp_rw [fbmPolyApproxStar_eq_fbmMatrixPolyApprox]
  exact integral_fbmWienerProcess_sub_fbmMatrixPolyApprox_sq hB hH0 hH1 hT
    (approxKernelMatrix H T L)

/-- **Theorem 2 for `B̃_H^{*,A}` directly from the Wiener integral `B_H`**
(Eq. (27), lines 566–575). -/
theorem integral_fbmWienerProcess_sub_fbmPolyApproxStarA_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H T : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    ∫ t in Set.Icc 0 T, ∫ ω : Ω,
        (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmPolyApproxStarA H T L (wienerLegendreRV hB T hT) t ω) ^ 2 ∂P =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) +
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrixA H T L) := by
  simp_rw [fbmPolyApproxStarA_def]
  exact integral_fbmWienerProcess_sub_fbmMatrixPolyApprox_sq hB hH0 hH1 hT
    (approxKernelMatrixA H T L)

/-- **Theorem 2 for `B̃_H^{*,B}` directly from the Wiener integral `B_H`**
(Eq. (28), lines 570–575). -/
theorem integral_fbmWienerProcess_sub_fbmPolyApproxStarB_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {H T : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) (L : ℕ) :
    ∫ t in Set.Icc 0 T, ∫ ω : Ω,
        (fbmWienerProcess hB hH0 hH1 t.toNNReal ω -
          fbmPolyApproxStarB H T L (wienerLegendreRV hB T hT) t ω) ^ 2 ∂P =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) +
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrixB H T L) := by
  simp_rw [fbmPolyApproxStarB_def]
  exact integral_fbmWienerProcess_sub_fbmMatrixPolyApprox_sq hB hH0 hH1 hT
    (approxKernelMatrixB H T L)

end WienerIntegralRepresentation

end Papers.arxiv_2503_04575
