module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyou Wang, "A remark on isolated
   removable singularity of harmonic maps in dimension two", arXiv:2503.12804,
   https://arxiv.org/abs/2503.12804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Holder.Higher
import TauCeti.Analysis.Complex.Pompeiu.Newtonian
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Planar Newtonian Potential Regularity and Punctured Integration by Parts

This module collects the planar distributional and Newtonian-potential regularity ingredients used
to upgrade punctured semilinear Poisson solutions to `C^∞` smoothness across an isolated
singularity:

1. `integral_laplacian_mul_eq_across_puncture`: distributional Poisson identity across an isolated
   puncture under an `O(‖z‖^{-1/6})` gradient bound and `O(‖z‖^{-1/3})` Laplacian bound.
2. `fderiv_planarPotential_off_origin_and_bound`: differentiability and `O(1)` first-derivative
   bound off the origin for planar Newtonian potentials of `O(‖z‖^{-1/3})` sources.
3. `c1_half_holder_planarPotential_of_bounded`: `C^{1, 1/2}` Schauder estimate for planar Newtonian
   potentials of bounded sources `C¹` off `0`.
4. `planarPotential_gain_two_of_ckHolder` and `contDiffOn_infty_add_planarPotential_on_ball`:
   `C^{k+2, 1/2}` Schauder gain and Weyl-lemma harmonic decomposition on subdisks.

## Main declarations

* `Papers.«arxiv-2503.12804».integrableOn_of_punctured_rpow_bound`
* `Papers.«arxiv-2503.12804».integral_laplacian_mul_eq_across_puncture`
* `Papers.«arxiv-2503.12804».fderiv_planarPotential_off_origin_and_bound`
* `Papers.«arxiv-2503.12804».memLp_two_of_contDiffOn_compl_singleton_bounded`
* `Papers.«arxiv-2503.12804».c1_half_holder_planarPotential_of_bounded`
* `Papers.«arxiv-2503.12804».planarPotential_gain_two_of_ckHolder`
* `Papers.«arxiv-2503.12804».contDiffOn_infty_add_planarPotential_on_ball`

## Source correspondence

* Supports the elliptic regularity step in the proof of Theorem 1.2 in `main.tex`
  (`arXiv:2503.12804v1`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_12804

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal RealInnerProductSpace

/-! ### 1. Distributional Poisson equation across the puncture -/

theorem integrableOn_of_punctured_rpow_bound {r₀ C s : ℝ} (hs : -2 < s)
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (ball (0 : ℂ) r₀ \ {0}))
    (hh_bound : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, |h z| ≤ C * ‖z‖ ^ s) :
    IntegrableOn h (ball (0 : ℂ) r₀) volume := by
  have hae : (ball (0 : ℂ) r₀ \ {0} : Set ℂ) =ᵐ[volume] ball (0 : ℂ) r₀ :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton (0 : ℂ)))
  have hm : AEStronglyMeasurable h (volume.restrict (ball (0 : ℂ) r₀)) := by
    have hp : AEStronglyMeasurable h (volume.restrict (ball (0 : ℂ) r₀ \ {0})) :=
      hh_cont.aestronglyMeasurable (isOpen_ball.sdiff isClosed_singleton).measurableSet
    rwa [Measure.restrict_congr_set hae] at hp
  have hpow : IntegrableOn (fun z : ℂ ↦ |C| * ‖z‖ ^ s) (ball (0 : ℂ) r₀) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
      (by simpa [Complex.finrank_real_complex] using hs)).const_mul |C|
  refine hpow.mono' hm ?_
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz0 hzb
  rw [Real.norm_eq_abs]
  exact (hh_bound z ⟨hzb, hz0⟩).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (norm_nonneg z) s))

theorem integral_laplacian_mul_eq_across_puncture
    {r₀ C₁ C₂ : ℝ} (hr₀ : 0 < r₀) {u g : ℂ → ℝ} (hu_cont : ContinuousOn u (ball 0 r₀))
    (hu_c2 : ContDiffOn ℝ 2 u (ball 0 r₀ \ {0}))
    (hu_grad : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, ‖fderiv ℝ u z‖ ≤ C₁ * ‖z‖ ^ (-(1 / 6 : ℝ)))
    (hg_eq : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, Δ u z = g z)
    (hg_bound : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, |g z| ≤ C₂ * ‖z‖ ^ (-(1 / 3 : ℝ)))
    (φ : 𝓓(⟨ball (0 : ℂ) r₀, isOpen_ball⟩, ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z * u z = ∫ z, φ z * g z := by
  let V₀ : Opens ℂ := ⟨ball 0 r₀, isOpen_ball⟩
  let W₀ : Opens ℂ := ⟨ball 0 r₀ \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hdu_cont : ContinuousOn (fderiv ℝ u) W₀ :=
    hu_c2.continuousOn_fderiv_of_isOpen W₀.isOpen (by norm_num)
  have hdu_int : IntegrableOn (fderiv ℝ u) (ball 0 r₀) volume := by
    have hae : (W₀ : Set ℂ) =ᵐ[volume] ball (0 : ℂ) r₀ :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton (0 : ℂ)))
    have hm : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict (ball 0 r₀)) := by
      have hp : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict W₀) :=
        hdu_cont.aestronglyMeasurable W₀.isOpen.measurableSet
      rwa [Measure.restrict_congr_set hae] at hp
    have hpow : IntegrableOn (fun z : ℂ ↦ C₁ * ‖z‖ ^ (-(1 / 6 : ℝ))) (ball 0 r₀) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
        (by norm_num [Complex.finrank_real_complex])).const_mul C₁
    refine hpow.mono' hm ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz0 hzb
    exact hu_grad z ⟨hzb, hz0⟩
  have hweak : TauCeti.HasWeakFDerivOn volume V₀ u (fderiv ℝ u) :=
    TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable (countable_singleton (0 : ℂ)) hu_cont
      hdu_int.locallyIntegrableOn fun z hz ↦
        ((hu_c2.differentiableOn (by norm_num)).differentiableAt
          (W₀.isOpen.mem_nhds hz)).hasFDerivAt
  set b := Complex.orthonormalBasisOneI
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : ℂ → ℝ)) := φ.contDiff.fderiv_right (by simp)
  have hline : ∀ y v, lineDeriv ℝ (φ : ℂ → ℝ) y v = fderiv ℝ (φ : ℂ → ℝ) y v := fun y v ↦
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hΔφ : ∀ z, Δ (φ : ℂ → ℝ) z =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y (b i)) z (b i) := fun z ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hφ1.differentiable one_ne_zero z)
  have hdir_ibp : ∀ i, ∫ z, fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y (b i)) z (b i) * u z =
      -∫ z, fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i) := fun i ↦ by
    have e := (hweak.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul
      (TestFunction.lineDerivCLM ℝ (b i) φ)
    rw [TestFunction.coe_lineDerivCLM] at e
    simp_rw [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv, hline, smul_eq_mul] at e
    exact e
  have hint_lhs : ∀ i,
      Integrable (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y (b i)) z (b i) * u z) := by
    intro i
    have h := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hweak.locallyIntegrableOn
      (TestFunction.lineDerivCLM ℝ (b i) φ) (b i)
    rw [TestFunction.coe_lineDerivCLM] at h
    simpa only [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv, smul_eq_mul] using h
  have hstep1 : ∫ z, Δ (φ : ℂ → ℝ) z * u z =
      -∑ i, ∫ z, fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i) := by
    simp_rw [hΔφ, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ hint_lhs i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hdir_ibp i
  let χ₀ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hg_int : IntegrableOn g (ball 0 r₀) volume :=
    integrableOn_of_punctured_rpow_bound (by norm_num)
      ((hu_c2.continuousOn_laplacian W₀.isOpen).congr fun z hz ↦ (hg_eq z hz).symm) hg_bound
  have hφg_int : Integrable (fun z ↦ (φ : ℂ → ℝ) z * g z) := by
    simpa only [smul_eq_mul] using φ.integrable_smul hg_int.locallyIntegrableOn
  have hφdu_int : ∀ i, Integrable (fun z ↦ fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i)) :=
    fun i ↦ by
      have h := TestFunction.integrable_smul (TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓(V₀, ℝ))
        (hweak.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
      rw [TestFunction.coe_lineDerivCLM] at h; simpa only [hline, smul_eq_mul] using h
  obtain ⟨Mφ, hMφ⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hχ₀_fd_cont : Continuous (fderiv ℝ (χ₀ : ℂ → ℝ)) :=
    χ₀.contDiff.continuous_fderiv one_ne_zero
  obtain ⟨Mχ, hMχ⟩ := hχ₀_fd_cont.bounded_above_of_compact_support (χ₀.hasCompactSupport.fderiv ℝ)
  have hMχ0 : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
  have hibp_eps : ∀ ε ∈ Ioo (0 : ℝ) (r₀ / 4),
      (-∑ i, ∫ z, (1 - χ₀ (ε⁻¹ • z)) * (fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i))) +
        ∑ i, ∫ z, ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
          ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i)) =
      ∫ z, (1 - χ₀ (ε⁻¹ • z)) * ((φ : ℂ → ℝ) z * g z) := by
    intro ε ⟨hε0, _⟩
    let cut : ℂ → ℝ := fun z ↦ 1 - χ₀ (ε⁻¹ • z)
    have hcut_cd : ContDiff ℝ ∞ cut :=
      contDiff_const.sub (χ₀.contDiff.comp (contDiff_id.const_smul ε⁻¹))
    let ψ : ℂ → ℝ := fun z ↦ cut z * φ z
    have hψ_cd : ContDiff ℝ ∞ ψ := hcut_cd.mul φ.contDiff
    have hψ_zero_near : ∀ z ∈ ball (0 : ℂ) ε, ψ z = 0 := fun z hz ↦ by
      have hmem : ε⁻¹ • z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
        exact (inv_mul_lt_iff₀ hε0).mpr (by simpa using mem_ball_zero_iff.mp hz) |>.le
      dsimp only [ψ, cut]; rw [χ₀.one_of_mem_closedBall hmem, sub_self, zero_mul]
    have hψ_supp : tsupport ψ ⊆ W₀ := fun z hz ↦ by
      refine ⟨(tsupport_mul_subset_right.trans φ.tsupport_subset) hz, fun hz0 ↦ ?_⟩
      rw [mem_singleton_iff] at hz0; subst hz0
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Eventually.mono (ball_mem_nhds (0 : ℂ) hε0) hψ_zero_near)) hz
    let Ψ : 𝓓(W₀, ℝ) := ⟨ψ, hψ_cd, φ.hasCompactSupport.mul_left, hψ_supp⟩
    have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) W₀ :=
      hu_c2.fderiv_of_isOpen W₀.isOpen (m := 1) (by norm_num)
    have hstep_i : ∀ i, ∫ z, fderiv ℝ ψ z (b i) * fderiv ℝ u z (b i) =
        -∫ z, ψ z * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) z (b i) := fun i ↦ by
      set ui : ℂ → ℝ := fun y ↦ fderiv ℝ u y (b i)
      have hui : ContDiffOn ℝ 1 ui W₀ := hu1.clm_apply contDiffOn_const
      have hw_i : TauCeti.HasWeakLineDerivOn volume W₀ ui (fun z ↦ fderiv ℝ ui z (b i)) (b i) :=
        TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          (hui.continuousOn.locallyIntegrableOn W₀.isOpen.measurableSet)
          ((hu_c2.continuousOn_fderiv_fderiv_apply W₀.isOpen (b i)).locallyIntegrableOn
            W₀.isOpen.measurableSet)
          fun z hz ↦ ((hui.differentiableOn one_ne_zero).differentiableAt
            (W₀.isOpen.mem_nhds hz)).hasFDerivAt.hasLineDerivAt (b i)
      have e := hw_i.integral_lineDeriv_smul_eq_neg_integral_smul Ψ
      have hl : ∀ z, lineDeriv ℝ ψ z (b i) = fderiv ℝ ψ z (b i) := fun z ↦
        (hψ_cd.differentiable (by simp) z).lineDeriv_eq_fderiv
      change ∫ x, lineDeriv ℝ ψ x (b i) • ui x = -∫ x, ψ x • fderiv ℝ ui x (b i) at e
      simpa only [smul_eq_mul, hl] using e
    have hfd_cut : ∀ z i, fderiv ℝ cut z (b i) =
        -ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) := fun z i ↦ by
      have h2 := (((χ₀.contDiff (n := 1)).differentiable one_ne_zero (ε⁻¹ • z)).hasFDerivAt.comp z
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt).const_sub (1 : ℝ)
      simpa only [cut, Function.comp_def, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, neg_mul] using
        congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (b i)) h2.fderiv
    have hfd_ψ : ∀ z i, fderiv ℝ ψ z (b i) * fderiv ℝ u z (b i) =
        cut z * (fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i)) -
          ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
            ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i)) := fun z i ↦ by
      have hp := ((hcut_cd.differentiable (by simp) z).hasFDerivAt.mul
        (φ.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
      have happ := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (b i)) hp
      simp only [add_apply, smul_apply, smul_eq_mul, hfd_cut] at happ
      change fderiv ℝ ψ z (b i) = _ at happ; rw [happ]; ring
    have hint1 : ∀ i, Integrable
        (fun z ↦ cut z * (fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i))) := fun i ↦
      (hφdu_int i).bdd_mul (c := 1) hcut_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr χ₀.le_one)]
          linarith [χ₀.nonneg' (ε⁻¹ • z)])
    have hint2 : ∀ i, Integrable (fun z ↦ ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
        ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i))) := fun i ↦ by
      have hcont_fac : Continuous (fun z ↦ ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) * φ z) :=
        (continuous_const.mul ((hχ₀_fd_cont.comp (continuous_id.const_smul ε⁻¹)).clm_apply
          continuous_const)).mul φ.contDiff.continuous
      obtain ⟨B_fac, hB_fac⟩ :=
        hcont_fac.bounded_above_of_compact_support φ.hasCompactSupport.mul_left
      have hdu_i : IntegrableOn (fun z ↦ fderiv ℝ u z (b i)) (ball 0 r₀) volume :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp hdu_int
      refine ((hdu_i.integrable_indicator measurableSet_ball).bdd_mul
        hcont_fac.aestronglyMeasurable (ae_of_all _ hB_fac)).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ ball (0 : ℂ) r₀
      · rw [indicator_of_mem hz]; ring
      · rw [indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)]; ring
    have hint_rhs_i : ∀ i,
        Integrable (fun z ↦ ψ z * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) z (b i)) := fun i ↦ by
      have h := Ψ.integrable_smul (μ := volume)
        ((hu_c2.continuousOn_fderiv_fderiv_apply W₀.isOpen (b i)).locallyIntegrableOn
          W₀.isOpen.measurableSet)
      change Integrable (fun z ↦ ψ z • fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) z (b i)) volume at h
      simpa only [smul_eq_mul] using h
    calc (-∑ i, ∫ z, cut z * (fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i))) +
          ∑ i, ∫ z, ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
            ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i))
        = ∑ i, (-(∫ z, cut z * (fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i))) +
            ∫ z, ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
              ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i))) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      _ = ∑ i, ∫ z, ψ z * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) z (b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have h := hstep_i i; simp_rw [hfd_ψ] at h
            rw [integral_sub (hint1 i) (hint2 i)] at h; linarith
      _ = ∫ z, ∑ i, ψ z * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) z (b i) :=
          (integral_finsetSum _ fun i _ ↦ hint_rhs_i i).symm
      _ = ∫ z, cut z * ((φ : ℂ → ℝ) z * g z) :=
          integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only
            by_cases hzW : z ∈ (W₀ : Set ℂ)
            · rw [← Finset.mul_sum, ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
                ((hu1.differentiableOn one_ne_zero).differentiableAt (W₀.isOpen.mem_nhds hzW)),
                hg_eq z hzW]; dsimp only [ψ]; ring
            · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hzW (hψ_supp h)
              have : cut z * ((φ : ℂ → ℝ) z * g z) = 0 := by
                calc cut z * ((φ : ℂ → ℝ) z * g z) = (cut z * (φ : ℂ → ℝ) z) * g z := by ring
                  _ = 0 := by rw [show cut z * (φ : ℂ → ℝ) z = ψ z from rfl, hψ0, zero_mul]
              simp [hψ0, this])
  have hcut_tendsto : ∀ z : ℂ, z ≠ 0 →
      Tendsto (fun ε : ℝ ↦ 1 - χ₀ (ε⁻¹ • z)) (𝓝[>] 0) (𝓝 1) := fun z hz ↦ by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.mpr hz))] with ε ⟨hε0, hεz⟩
    have hout : ε⁻¹ • z ∉ tsupport (χ₀ : ℂ → ℝ) := by
      rw [χ₀.tsupport_eq, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε0.le), not_le]
      exact (lt_inv_mul_iff₀ hε0).mpr (by linarith)
    change 1 = 1 - χ₀ (ε⁻¹ • z); rw [image_eq_zero_of_notMem_tsupport hout, sub_zero]
  have hdom : ∀ {H : ℂ → ℝ}, Integrable H →
      Tendsto (fun ε : ℝ ↦ ∫ z, (1 - χ₀ (ε⁻¹ • z)) * H z) (𝓝[>] 0) (𝓝 (∫ z, H z)) :=
    fun {H} hH ↦ tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖H z‖)
      (Eventually.mono self_mem_nhdsWithin fun ε (_ : 0 < ε) ↦
        (continuous_const.sub (χ₀.continuous.comp
          (continuous_id.const_smul ε⁻¹))).aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (Eventually.mono self_mem_nhdsWithin fun ε _ ↦ ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr χ₀.le_one)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ₀.nonneg' (ε⁻¹ • z)]))
      hH.norm (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
        simpa only [one_mul] using (hcut_tendsto z hz).mul_const (H z))
  have hrem_tendsto : ∀ i, Tendsto (fun ε : ℝ ↦
      ∫ z, ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
        ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i))) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    let K_rem : ℝ := Mχ * Mφ * C₁ * (2 * Real.pi * (3 ^ (11 / 6 : ℝ) / (11 / 6 : ℝ)))
    have hK_lim : Tendsto (fun ε : ℝ ↦ K_rem * ε ^ (5 / 6 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (5 / 6 : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 6)).tendsto 0
      simpa only [mul_zero] using (h0.mono_left nhdsWithin_le_nhds).const_mul K_rem
    refine squeeze_zero_norm' ?_ hK_lim
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₀ / 4)] with ε ⟨hε0, hεr⟩
    have hsupp : ∀ z ∉ ball (0 : ℂ) (3 * ε),
        ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
          ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i)) = 0 := fun z hz ↦ by
      have hnot : ε⁻¹ • z ∉ tsupport (χ₀ : ℂ → ℝ) := by
        rw [χ₀.tsupport_eq, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε0.le), not_le]
        rw [mem_ball_zero_iff, not_lt] at hz; exact (lt_inv_mul_iff₀ hε0).mpr (by linarith)
      rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hpow_int : IntegrableOn (fun z : ℂ ↦ ε⁻¹ * (Mχ * Mφ * C₁) * ‖z‖ ^ (-(1 / 6 : ℝ)))
        (ball (0 : ℂ) (3 * ε)) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
        (by norm_num [Complex.finrank_real_complex])).const_mul _
    have hpt : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) (3 * ε)),
        ‖ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) * ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i))‖ ≤
        ε⁻¹ * (Mχ * Mφ * C₁) * ‖z‖ ^ (-(1 / 6 : ℝ)) := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz0 hzb
      have h1 : ‖fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i)‖ ≤ Mχ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by rw [b.norm_eq_one i, mul_one]; exact hMχ _)
      have h2 : ‖fderiv ℝ u z (b i)‖ ≤ C₁ * ‖z‖ ^ (-(1 / 6 : ℝ)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          rw [b.norm_eq_one i, mul_one]; exact hu_grad z ⟨ball_subset_ball (by linarith) hzb, hz0⟩)
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
      calc ε⁻¹ * ‖fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i)‖ *
            (‖(φ : ℂ → ℝ) z‖ * ‖fderiv ℝ u z (b i)‖)
          ≤ ε⁻¹ * Mχ * (Mφ * (C₁ * ‖z‖ ^ (-(1 / 6 : ℝ)))) := by gcongr; exact hMφ z
        _ = ε⁻¹ * (Mχ * Mφ * C₁) * ‖z‖ ^ (-(1 / 6 : ℝ)) := by ring
    refine (norm_integral_le_of_norm_le hpow_int hpt).trans ?_
    have hvol : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
      simp [Measure.real, Complex.volume_ball]
    rw [integral_const_mul, TauCeti.integral_norm_rpow_ball
      (by norm_num [Complex.finrank_real_complex]) (by positivity : (0 : ℝ) ≤ 3 * ε),
      Complex.finrank_real_complex, Nat.cast_ofNat, hvol,
      show (2 : ℝ) + -(1 / 6 : ℝ) = 11 / 6 by ring, Real.mul_rpow (by norm_num) hε0.le]
    have hexp : ε⁻¹ * ε ^ (11 / 6 : ℝ) = ε ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hε0]; norm_num
    exact le_of_eq (calc ε⁻¹ * (Mχ * Mφ * C₁) *
          (2 * Real.pi * ((3 ^ (11 / 6 : ℝ) * ε ^ (11 / 6 : ℝ)) / (11 / 6 : ℝ)))
        = K_rem * (ε⁻¹ * ε ^ (11 / 6 : ℝ)) := by dsimp [K_rem]; ring
      _ = K_rem * ε ^ (5 / 6 : ℝ) := by rw [hexp])
  have hLHS : Tendsto (fun ε : ℝ ↦
      (-∑ i : Fin 2, ∫ z, (1 - χ₀ (ε⁻¹ • z)) *
          (fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i))) +
        ∑ i : Fin 2, ∫ z, ε⁻¹ * fderiv ℝ (χ₀ : ℂ → ℝ) (ε⁻¹ • z) (b i) *
          ((φ : ℂ → ℝ) z * fderiv ℝ u z (b i)))
      (𝓝[>] 0) (𝓝 (-∑ i : Fin 2, ∫ z, fderiv ℝ (φ : ℂ → ℝ) z (b i) * fderiv ℝ u z (b i))) := by
    simp_rw [Fin.sum_univ_two]
    simpa only [add_zero] using ((hdom (hφdu_int 0)).add (hdom (hφdu_int 1))).neg.add
      ((hrem_tendsto 0).add (hrem_tendsto 1))
  rw [hstep1]
  exact tendsto_nhds_unique (hLHS.congr' (Eventually.mono
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₀ / 4)) hibp_eps)) (hdom hφg_int)

/-! ### 2. Newtonian potential regularity for weakly singular and bounded sources -/

/-- Continuous `ℝ`-linear map converting a complex Cauchy-integral value `c` into the real Fréchet
derivative `v ↦ -(1/2) c.re * v.re + (1/2) c.im * v.im` of the planar Newtonian potential. -/
noncomputable def newtonianFDerivFromCauchy : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (-(1 / 2 : ℝ)) • (ContinuousLinearMap.toSpanSingleton ℝ Complex.reCLM).comp Complex.reCLM +
    (1 / 2 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ Complex.imCLM).comp Complex.imCLM

private theorem newtonianFDerivFromCauchy_apply (c v : ℂ) :
    newtonianFDerivFromCauchy c v = -(1 / 2 : ℝ) * c.re * v.re + (1 / 2 : ℝ) * c.im * v.im := by
  simp only [newtonianFDerivFromCauchy, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul]; ring

private theorem newtonianFDerivFromCauchy_of_one_I (L : ℂ →L[ℝ] ℝ) :
    newtonianFDerivFromCauchy (-2 * ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ))) = L := by
  ext v; rw [newtonianFDerivFromCauchy_apply]
  have hre : (-2 * ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ))).re = -2 * L 1 := by
    simp [Complex.mul_re, Complex.sub_re]
  have him : (-2 * ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ))).im = 2 * L Complex.I := by
    simp [Complex.mul_im, Complex.sub_im]
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [hre, him, show -(1 / 2 : ℝ) * (-2 * L 1) * v.re + 1 / 2 * (2 * L Complex.I) * v.im =
    v.re * L 1 + v.im * L Complex.I by ring]
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hv]

private theorem memLp_two_indicator_planarNewtonianKernel (R : ℝ) :
    MemLp ((closedBall (0 : ℂ) R).indicator TauCeti.planarNewtonianKernel) 2 volume := by
  have hm_k : Measurable TauCeti.planarNewtonianKernel := by
    rw [funext TauCeti.planarNewtonianKernel_def]
    exact measurable_const.mul continuous_norm.measurable.log
  let g₁ : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator (fun z ↦ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)))
  let g₂ : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator (fun z ↦ ‖z‖)
  have hg₁ : MemLp g₁ 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
    have hm1 : AEStronglyMeasurable (fun z : ℂ ↦ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)))
        (volume.restrict (closedBall 0 R)) :=
      (measurable_const.mul (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm1 two_ne_zero ENNReal.ofNat_ne_top).1 ?_
    rw [Measure.restrict_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume (0 : ℂ) R)]
    have hi : IntegrableOn (fun z : ℂ ↦ 4 * ‖z‖ ^ (-(1 : ℝ))) (ball (0 : ℂ) R) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
        (s := -(1 : ℝ)) (by norm_num [Complex.finrank_real_complex]) (R := R)).const_mul 4
    refine hi.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    dsimp only; rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow zero_le_two (Real.rpow_nonneg (norm_nonneg z) _),
      ← Real.rpow_mul (norm_nonneg z)]; norm_num
  have hg₂ : MemLp g₂ 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    exact MemLp.of_bound continuous_norm.aestronglyMeasurable (max R 0)
      ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg z)]
        exact (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0))
  refine ((hg₁.add hg₂).const_mul (2 * Real.pi)⁻¹).mono
    (hm_k.indicator measurableSet_closedBall).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  · simp only [g₁, g₂, indicator_of_mem hz, Pi.add_apply, TauCeti.planarNewtonianKernel_def,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hlog : |Real.log ‖z‖| ≤ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) + ‖z‖ := by
      rw [abs_le]; have hlow := Real.neg_rpow_div_le_log (norm_nonneg z) (ε := 1 / 2) (by norm_num)
      constructor <;> linarith [Real.log_le_self (norm_nonneg z), norm_nonneg z,
        Real.rpow_nonneg (norm_nonneg z) (-(1 / 2))]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) + ‖z‖)]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · simp [g₁, g₂, indicator_of_notMem hz]

private theorem continuousOn_planarPotential_of_memLp_two {r₀ : ℝ} {f : ℂ → ℝ}
    (hs : Function.support f ⊆ closedBall (0 : ℂ) r₀) (hf2 : MemLp f 2 volume) :
    ContinuousOn (TauCeti.planarNewtonianKernel ⋆ f) (closedBall (0 : ℂ) r₀) := by
  let K : ℂ → ℝ := (closedBall (0 : ℂ) (r₀ + r₀)).indicator TauCeti.planarNewtonianKernel
  have hK2 : MemLp K 2 volume := memLp_two_indicator_planarNewtonianKernel (r₀ + r₀)
  have hK_even : ∀ y : ℂ, K (-y) = K y := fun y ↦ by simp [K, Set.indicator]
  have hval : ∀ z ∈ closedBall (0 : ℂ) r₀,
      (TauCeti.planarNewtonianKernel ⋆ f) z = ∫ w, K (w - z) * f w := fun z hz ↦ by
    rw [TauCeti.planarNewtonianKernel_convolution_eq_indicator hs hz]
    simp only [smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun u ↦ K u * f (z - u)) volume z]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [sub_sub_cancel, ← neg_sub w z, hK_even])
  intro z₀ hz₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  have hshift_lim :
      Tendsto (fun h : ℂ ↦ eLpNorm (fun u ↦ K (u + h) - K u) 2 volume) (𝓝 0) (𝓝 0) :=
    hK2.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top
  set C_f : ℝ := (eLpNorm f 2 volume).toReal + 1
  have hCf_pos : 0 < C_f := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hlim_real : Tendsto (fun z : ℂ ↦
      (eLpNorm (fun u ↦ K (u + (z₀ - z)) - K u) 2 volume).toReal * C_f) (𝓝 z₀) (𝓝 0) := by
    have hsub : Tendsto (fun z : ℂ ↦ z₀ - z) (𝓝 z₀) (𝓝 0) := by
      have hct : ContinuousAt (fun z : ℂ ↦ z₀ - z) z₀ := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hct.tendsto
    simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hshift_lim.comp hsub)).mul_const C_f
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhds_nhds.mp hlim_real ε hε
  refine ⟨δ, hδ, fun z hz_mem hz_dist ↦ ?_⟩
  rw [Real.dist_eq, hval z hz_mem, hval z₀ hz₀]
  have hKz : MemLp (fun w ↦ K (w - z)) 2 volume :=
    hK2.comp_measurePreserving (measurePreserving_sub_right volume z)
  have hKz₀ : MemLp (fun w ↦ K (w - z₀)) 2 volume :=
    hK2.comp_measurePreserving (measurePreserving_sub_right volume z₀)
  have hdiff : (∫ w, K (w - z) * f w) - (∫ w, K (w - z₀) * f w) =
      ∫ w, (K (w - z) - K (w - z₀)) • f w := by
    have hsub_int := integral_sub (hKz.integrable_mul hf2) (hKz₀.integrable_mul hf2)
    dsimp only [Pi.mul_def] at hsub_int
    rw [← hsub_int]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [smul_eq_mul, sub_mul])
  rw [hdiff, ← Real.norm_eq_abs]
  have hholder :=
    TauCeti.MeasureTheory.norm_integral_smul_le_eLpNorm_mul_eLpNorm_mul_measureReal_rpow
      (r := 2) (s := 2) (by norm_num) (by norm_num) (by norm_num) (hKz.sub hKz₀) hf2
      (A := closedBall (0 : ℂ) r₀) measure_closedBall_lt_top.ne
      (ae_of_all _ fun w hw ↦ Function.notMem_support.mp fun h ↦ hw (hs h))
  have hexp0 : (1 : ℝ) - ((2 : ℝ≥0) : ℝ)⁻¹ - ((2 : ℝ≥0) : ℝ)⁻¹ = 0 := by norm_num
  rw [hexp0, Real.rpow_zero, mul_one] at hholder
  have heq_norm :
      eLpNorm ((fun w ↦ K (w - z)) - fun w ↦ K (w - z₀)) ((2 : ℝ≥0) : ℝ≥0∞) volume =
        eLpNorm (fun u ↦ K (u + (z₀ - z)) - K u) 2 volume := by
    have hfun : ((fun w ↦ K (w - z)) - fun w ↦ K (w - z₀)) =
        (fun u ↦ K (u + (z₀ - z)) - K u) ∘ (· - z₀) := by
      funext w; dsimp only [Pi.sub_apply, Function.comp_apply]; congr 2; abel
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by norm_num, hfun]
    exact eLpNorm_comp_measurePreserving
      ((hK2.comp_measurePreserving (measurePreserving_add_right volume (z₀ - z))).sub
        hK2).aestronglyMeasurable (measurePreserving_sub_right volume z₀)
  rw [heq_norm] at hholder
  have hlt := hδ_bound hz_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hCf_pos.le)] at hlt
  exact hholder.trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by dsimp [C_f]; linarith) ENNReal.toReal_nonneg) hlt)

private theorem integral_laplacian_mul_potential_of_integrable {f : ℂ → ℝ}
    (hf : Integrable f volume) (hfc : HasCompactSupport f) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ z, Δ φ z * (TauCeti.planarNewtonianKernel ⋆ f) z = -∫ z, φ z * f z := by
  rw [MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub
    hφ.continuous_laplacian hφc.laplacian TauCeti.locallyIntegrable_planarNewtonianKernel hf hfc,
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    simp only [TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ hφc t]; ring)

private theorem inv_norm_sub_mul_rpow_neg_third_le (z₀ w : ℂ) :
    ‖z₀ - w‖⁻¹ * ‖w‖ ^ (-(1 / 3 : ℝ)) ≤ ‖w‖ ^ (-(4 / 3 : ℝ)) + ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)) := by
  have hnn1 : 0 ≤ ‖w‖ ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have hnn2 : 0 ≤ ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero]; positivity
  rcases eq_or_ne z₀ w with rfl | hzw
  · rw [sub_self, norm_zero, inv_zero, zero_mul]; positivity
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hzw_pos : 0 < ‖z₀ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  rcases le_or_gt ‖w‖ ‖z₀ - w‖ with hle | hgt
  · calc ‖z₀ - w‖⁻¹ * ‖w‖ ^ (-(1 / 3 : ℝ)) ≤ ‖w‖⁻¹ * ‖w‖ ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hw_pos hle) (Real.rpow_nonneg hw_pos.le _)
      _ = ‖w‖ ^ (-(4 / 3 : ℝ)) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hw_pos]; norm_num
      _ ≤ _ := le_add_of_nonneg_right hnn2
  · calc ‖z₀ - w‖⁻¹ * ‖w‖ ^ (-(1 / 3 : ℝ)) ≤ ‖z₀ - w‖⁻¹ * ‖z₀ - w‖ ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hzw_pos hgt.le (by norm_num))
            (inv_nonneg.mpr hzw_pos.le)
      _ = ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hzw_pos]; norm_num
      _ ≤ _ := le_add_of_nonneg_left hnn1

theorem fderiv_planarPotential_off_origin_and_bound
    {r₀ C₂ : ℝ} (hr₀ : 0 < r₀) (hC₂ : 0 ≤ C₂) {f : ℂ → ℝ}
    (hs : Function.support f ⊆ closedBall (0 : ℂ) r₀) (hf_c1 : ContDiffOn ℝ 1 f ({0}ᶜ))
    (hf_bound : ∀ z : ℂ, |f z| ≤ C₂ * ‖z‖ ^ (-(1 / 3 : ℝ))) :
    let P := TauCeti.planarNewtonianKernel ⋆ f
    ∃ M_P ≥ 0, ∀ z₀ ∈ ball (0 : ℂ) r₀ \ {0},
      DifferentiableAt ℝ P z₀ ∧
      (∀ v : ℂ, Integrable (fun w ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w)) ∧
      (∀ v : ℂ, fderiv ℝ P z₀ v =
        ∫ w in closedBall (0 : ℂ) r₀, fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w) ∧
      ‖fderiv ℝ P z₀‖ ≤ M_P := by
  intro P
  have hm_k : ∀ z : ℂ, Measurable (fun w ↦ TauCeti.planarNewtonianKernel (z - w)) := fun z ↦ by
    rw [show (fun w ↦ TauCeti.planarNewtonianKernel (z - w)) =
        TauCeti.planarNewtonianKernel ∘ (fun w ↦ z - w) from rfl,
      funext TauCeti.planarNewtonianKernel_def]
    exact (measurable_const.mul continuous_norm.measurable.log).comp
      (continuous_const.sub continuous_id).measurable
  have hf_int : Integrable f volume :=
    (integrableOn_of_punctured_rpow_bound (by norm_num)
      (hf_c1.continuousOn.mono fun z hz ↦ hz.2)
      (fun z _ ↦ hf_bound z)).integrable_of_forall_notMem_eq_zero fun z hz ↦
        Function.notMem_support.mp fun h ↦ hz (closedBall_subset_ball (lt_add_one r₀) (hs h))
  let M_P : ℝ := (2 * Real.pi)⁻¹ * C₂ *
    (2 * Real.pi * (r₀ ^ (2 / 3 : ℝ) / (2 / 3 : ℝ)) +
      2 * Real.pi * ((2 * r₀) ^ (2 / 3 : ℝ) / (2 / 3 : ℝ)))
  have hMP0 : 0 ≤ M_P := by positivity
  refine ⟨M_P, hMP0, fun z₀ ⟨hz₀_ball, hz₀_ne⟩ ↦ ?_⟩
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hz₀_ne)
  set η : ℝ := ‖z₀‖ / 3
  have hη : 0 < η := by positivity
  let ψ : ContDiffBump z₀ := ⟨η, 2 * η, hη, by linarith⟩
  have hψ_supp : tsupport (ψ : ℂ → ℝ) ⊆ ({0}ᶜ : Set ℂ) := by
    rw [ψ.tsupport_eq]; intro w hw h0; rw [mem_singleton_iff] at h0; subst h0
    have hw_norm : ‖z₀‖ ≤ 2 * η := by simpa [dist_zero_left] using mem_closedBall.mp hw
    dsimp [η] at hw_norm; linarith
  let f_near : ℂ → ℝ := fun w ↦ ψ w * f w
  let f_far : ℂ → ℝ := fun w ↦ (1 - ψ w) * f w
  have hf_near_cd : ContDiff ℝ 1 f_near :=
    hf_c1.contDiff_smul_of_tsupport_subset isOpen_compl_singleton ψ.contDiff.contDiffOn hψ_supp
  have hf_near_cs : HasCompactSupport f_near := ψ.hasCompactSupport.mul_right
  have hf_far_int : Integrable f_far volume :=
    hf_int.bdd_mul (c := 1) (continuous_const.sub ψ.continuous).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ψ.le_one)]; linarith [ψ.nonneg' w])
  have hf_far_zero_near : ∀ w ∈ closedBall z₀ η, f_far w = 0 := fun w hw ↦ by
    dsimp only [f_far]; rw [ψ.one_of_mem_closedBall hw, sub_self, zero_mul]
  have hf_far_supp : Function.support f_far ⊆ closedBall (0 : ℂ) r₀ :=
    (Function.support_mul_subset_right _ _).trans hs
  set P_near : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ f_near
  set P_far : ℂ → ℝ := fun z ↦ ∫ w, TauCeti.planarNewtonianKernel (z - w) * f_far w
  have hann_compact : IsCompact {u : ℂ | η / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 * r₀} :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (isBounded_closedBall.subset fun _ hu ↦ mem_closedBall_zero_iff.mpr hu.2)
  have hK_cont_ann : ContinuousOn TauCeti.planarNewtonianKernel
      {u : ℂ | η / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 * r₀} :=
    fun _ hu ↦ (TauCeti.contDiffAt_planarNewtonianKernel (n := 0)
      (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hη) hu.1))).continuousAt.continuousWithinAt
  obtain ⟨B_ann, hB_ann⟩ := hann_compact.exists_bound_of_continuousOn hK_cont_ann
  have hfar_mem_ann : ∀ z ∈ ball z₀ (η / 2), ∀ w, f_far w ≠ 0 →
      z - w ∈ {u : ℂ | η / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 * r₀} := fun z hz w hfw ↦ by
    have hw_not : w ∉ closedBall z₀ η := fun hw ↦ hfw (hf_far_zero_near w hw)
    have hw_r₀ : ‖w‖ ≤ r₀ := mem_closedBall_zero_iff.mp (hf_far_supp hfw)
    rw [mem_closedBall, not_le] at hw_not
    have hz_d : dist z z₀ < η / 2 := mem_ball.mp hz
    have hz₀_r : ‖z₀‖ < r₀ := by simpa using mem_ball_zero_iff.mp hz₀_ball
    refine ⟨?_, ?_⟩
    · have htri : dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      rw [dist_comm w z, dist_eq_norm z w] at htri; linarith
    · calc ‖z - w‖ = ‖(z - z₀) + (z₀ - w)‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀ - w‖ := norm_add_le _ _
        _ ≤ ‖z - z₀‖ + (‖z₀‖ + ‖w‖) := by gcongr; exact norm_sub_le z₀ w
        _ ≤ η / 2 + (r₀ + r₀) := by rw [← dist_eq_norm z z₀]; linarith
        _ ≤ 3 * r₀ := by dsimp [η]; linarith
  have hfar_int_at : ∀ z ∈ ball z₀ (η / 2),
      Integrable (fun w ↦ TauCeti.planarNewtonianKernel (z - w) * f_far w) := fun z hz ↦ by
    refine (hf_far_int.norm.const_mul (max B_ann 0 + 1)).mono'
      ((hm_k z).aestronglyMeasurable.mul hf_far_int.aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
    by_cases hfw : f_far w = 0
    · simp [hfw]
    · rw [norm_mul, Real.norm_eq_abs (f_far w)]
      exact mul_le_mul_of_nonneg_right
        ((hB_ann (z - w) (hfar_mem_ann z hz w hfw)).trans (by linarith [le_max_left B_ann 0]))
        (abs_nonneg _)
  have hP_eq_nhds : P =ᶠ[𝓝 z₀] P_near + P_far := by
    filter_upwards [ball_mem_nhds z₀ (half_pos hη)] with z hz
    have hint_near : Integrable (fun w ↦ TauCeti.planarNewtonianKernel (z - w) * f_near w) := by
      simpa using (hf_near_cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
        TauCeti.locallyIntegrable_planarNewtonianKernel hf_near_cd.continuous z).integrable_swap
    have hP_swap : P z = ∫ w, TauCeti.planarNewtonianKernel (z - w) * f w := by
      dsimp only [P]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
    have hPn_swap : P_near z = ∫ w, TauCeti.planarNewtonianKernel (z - w) * f_near w := by
      dsimp only [P_near]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
    rw [Pi.add_apply, hP_swap, hPn_swap, ← integral_add hint_near (hfar_int_at z hz)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [f_near, f_far]; ring)
  have hPn_diff : DifferentiableAt ℝ P_near z₀ :=
    (TauCeti.contDiff_planarNewtonianKernel_convolution hf_near_cd hf_near_cs).differentiable
      one_ne_zero z₀
  have hPn_fd : ∀ v : ℂ, fderiv ℝ P_near z₀ v =
      ∫ w, fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f_near w := fun v ↦ by
    rw [hf_near_cs.fderiv_planarNewtonianKernel_convolution_apply hf_near_cd z₀ v,
      ← integral_sub_left_eq_self
        (fun u ↦ fderiv ℝ TauCeti.planarNewtonianKernel u v * f_near (z₀ - u)) volume z₀]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [sub_sub_cancel])
  have hfd_far_bound : ∀ z ∈ ball z₀ (η / 2), ∀ w,
      ‖f_far w • fderiv ℝ TauCeti.planarNewtonianKernel (z - w)‖ ≤
        (Real.pi * η)⁻¹ * |f_far w| := fun z hz w ↦ by
    by_cases hfw : f_far w = 0
    · simp [hfw]
    · have hann := hfar_mem_ann z hz w hfw
      rw [norm_smul, Real.norm_eq_abs, TauCeti.norm_fderiv_planarNewtonianKernel]
      calc |f_far w| * (2 * Real.pi * ‖z - w‖)⁻¹
          ≤ |f_far w| * (2 * Real.pi * (η / 2))⁻¹ := mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hann.1 (by positivity)))
            (abs_nonneg _)
        _ = (Real.pi * η)⁻¹ * |f_far w| := by field_simp
  have hPf_has : HasFDerivAt P_far
      (∫ w, f_far w • fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w)) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hs := ball_mem_nhds z₀ (half_pos hη))
      (bound := fun w ↦ (Real.pi * η)⁻¹ * |f_far w|)
      (Eventually.mono (ball_mem_nhds z₀ (half_pos hη)) fun z _ ↦
        (hm_k z).aestronglyMeasurable.mul hf_far_int.aestronglyMeasurable)
      (hfar_int_at z₀ (mem_ball_self (half_pos hη)))
      (hf_far_int.aestronglyMeasurable.smul
        ((measurable_fderiv ℝ TauCeti.planarNewtonianKernel).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
      (ae_of_all _ fun w z hz ↦ hfd_far_bound z hz w)
      (hf_far_int.norm.const_mul _) (ae_of_all _ fun w z hz ↦ ?_)
    by_cases hfw : f_far w = 0
    · simp only [hfw, zero_smul]
      exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [hfw])
    · have hzw : z ≠ w :=
        sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hη) (hfar_mem_ann z hz w hfw).1))
      have hk := TauCeti.hasFDerivAt_planarNewtonianKernel_sub (z := z) (a := w) hzw
      refine (hk.differentiableAt.hasFDerivAt.mul_const (f_far w)).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul, hk.fderiv,
        (TauCeti.hasFDerivAt_planarNewtonianKernel (sub_ne_zero.mpr hzw)).fderiv]
  have hP_has : HasFDerivAt P
      (fderiv ℝ P_near z₀ + ∫ w, f_far w • fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w)) z₀ :=
    (hPn_diff.hasFDerivAt.add hPf_has).congr_of_eventuallyEq hP_eq_nhds
  have hfd_int_near : ∀ v : ℂ,
      Integrable (fun w ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f_near w) :=
    fun v ↦ by
      have hi :
          Integrable (fun u ↦ fderiv ℝ TauCeti.planarNewtonianKernel u v * f_near (z₀ - u)) := by
        simpa [mul_comm] using
          (TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel
            |>.integrable_smul_left_of_hasCompactSupport
              (hf_near_cd.continuous.comp (continuous_const.sub continuous_id))
              (hf_near_cs.comp_homeomorph (Homeomorph.subLeft z₀))).apply_continuousLinearMap v
      simpa [sub_sub_cancel] using hi.comp_sub_left z₀
  have hfd_int_far_clm :
      Integrable (fun w ↦ f_far w • fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w)) :=
    (hf_far_int.norm.const_mul (Real.pi * η)⁻¹).mono'
      (hf_far_int.aestronglyMeasurable.smul
        ((measurable_fderiv ℝ TauCeti.planarNewtonianKernel).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
      (ae_of_all _ (hfd_far_bound z₀ (mem_ball_self (half_pos hη))))
  have hfd_int_far : ∀ v : ℂ,
      Integrable (fun w ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f_far w) := fun v ↦ by
    simpa [smul_eq_mul, mul_comm] using
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hfd_int_far_clm
  have hfd_int_all : ∀ v : ℂ,
      Integrable (fun w ↦ fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w) := fun v ↦
    ((hfd_int_near v).add (hfd_int_far v)).congr
      (ae_of_all _ fun w ↦ by dsimp only [Pi.add_apply, f_near, f_far]; ring)
  have hfd_formula : ∀ v : ℂ, fderiv ℝ P z₀ v =
      ∫ w in closedBall (0 : ℂ) r₀, fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w := by
    intro v
    rw [hP_has.fderiv, add_apply, hPn_fd v, ContinuousLinearMap.integral_apply hfd_int_far_clm v]
    simp only [smul_apply, smul_eq_mul]
    have hsum : (∫ w, fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f_near w) +
          (∫ w, f_far w * fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v) =
        ∫ w, fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w := by
      simp_rw [mul_comm (f_far _)]; rw [← integral_add (hfd_int_near v) (hfd_int_far v)]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [f_near, f_far]; ring)
    rw [hsum]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      simp [Function.notMem_support.mp fun h ↦ hw (hs h)]).symm
  refine ⟨hP_has.differentiableAt, hfd_int_all, hfd_formula, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hMP0 fun v ↦ ?_
  rw [Real.norm_eq_abs, ← Real.norm_eq_abs, hfd_formula v,
    Measure.restrict_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume (0 : ℂ) r₀)]
  have hint_dom1 : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-(4 / 3 : ℝ))) (ball 0 r₀) volume :=
    TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
      (by norm_num [Complex.finrank_real_complex])
  have hsub_ball : ball (0 : ℂ) r₀ ⊆ ball z₀ (2 * r₀) := fun w hw ↦ by
    rw [mem_ball]
    calc dist w z₀ ≤ dist w 0 + dist 0 z₀ := dist_triangle w 0 z₀
      _ < r₀ + r₀ := add_lt_add (mem_ball.mp hw) (by simpa [dist_comm] using mem_ball.mp hz₀_ball)
      _ = 2 * r₀ := by ring
  have hint_dom2_big :
      IntegrableOn (fun w : ℂ ↦ ‖z₀ - w‖ ^ (-(4 / 3 : ℝ))) (ball z₀ (2 * r₀)) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume)
      (by norm_num [Complex.finrank_real_complex]) z₀
  have hint_dom2 : IntegrableOn (fun w : ℂ ↦ ‖z₀ - w‖ ^ (-(4 / 3 : ℝ))) (ball 0 r₀) volume :=
    hint_dom2_big.mono_set hsub_ball
  have hpt : ∀ w : ℂ, ‖fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w‖ ≤
      (2 * Real.pi)⁻¹ * C₂ * ‖v‖ * (‖w‖ ^ (-(4 / 3 : ℝ)) + ‖z₀ - w‖ ^ (-(4 / 3 : ℝ))) := fun w ↦ by
    rw [norm_mul, Real.norm_eq_abs (f w)]
    have hk : ‖fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v‖ ≤
        (2 * Real.pi * ‖z₀ - w‖)⁻¹ * ‖v‖ := by
      simpa [TauCeti.norm_fderiv_planarNewtonianKernel] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w)) v
    calc ‖fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v‖ * |f w|
        ≤ ((2 * Real.pi * ‖z₀ - w‖)⁻¹ * ‖v‖) * (C₂ * ‖w‖ ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul hk (hf_bound w) (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi)⁻¹ * C₂ * ‖v‖ * (‖z₀ - w‖⁻¹ * ‖w‖ ^ (-(1 / 3 : ℝ))) := by rw [mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_norm_sub_mul_rpow_neg_third_le z₀ w) (by positivity)
  refine (norm_integral_le_of_norm_le ((hint_dom1.add hint_dom2).const_mul _)
    (ae_of_all _ hpt)).trans ?_
  have hadd_int := integral_add hint_dom1 hint_dom2
  rw [integral_const_mul]
  change (2 * Real.pi)⁻¹ * C₂ * ‖v‖ * ∫ w in ball 0 r₀, ((fun w ↦ ‖w‖ ^ (-(4 / 3 : ℝ))) w +
    (fun w ↦ ‖z₀ - w‖ ^ (-(4 / 3 : ℝ))) w) ≤ M_P * ‖v‖
  rw [hadd_int]
  have hi2_le : ∫ w in ball (0 : ℂ) r₀, ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)) ≤
      ∫ w in ball z₀ (2 * r₀), ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)) :=
    setIntegral_mono_set hint_dom2_big (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsub_ball.eventuallySubset
  have hvol : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hi1_val :
      ∫ w in ball (0 : ℂ) r₀, ‖w‖ ^ (-(4 / 3 : ℝ)) =
        2 * Real.pi * (r₀ ^ (2 / 3 : ℝ) / (2 / 3 : ℝ)) := by
    rw [TauCeti.integral_norm_rpow_ball (by norm_num [Complex.finrank_real_complex]) hr₀.le,
      Complex.finrank_real_complex, Nat.cast_ofNat, hvol]; norm_num
  have hi2_val : ∫ w in ball z₀ (2 * r₀), ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)) =
      2 * Real.pi * ((2 * r₀) ^ (2 / 3 : ℝ) / (2 / 3 : ℝ)) := by
    rw [TauCeti.integral_norm_sub_rpow_ball (by norm_num [Complex.finrank_real_complex])
      (by positivity) z₀, Complex.finrank_real_complex, Nat.cast_ofNat, hvol]; norm_num
  calc (2 * Real.pi)⁻¹ * C₂ * ‖v‖ * ((∫ w in ball (0 : ℂ) r₀, ‖w‖ ^ (-(4 / 3 : ℝ))) +
          ∫ w in ball (0 : ℂ) r₀, ‖z₀ - w‖ ^ (-(4 / 3 : ℝ)))
      ≤ (2 * Real.pi)⁻¹ * C₂ * ‖v‖ * (2 * Real.pi * (r₀ ^ (2 / 3 : ℝ) / (2 / 3 : ℝ)) +
            2 * Real.pi * ((2 * r₀) ^ (2 / 3 : ℝ) / (2 / 3 : ℝ))) := by
          rw [hi1_val, ← hi2_val]; gcongr
    _ = M_P * ‖v‖ := by dsimp [M_P]; ring

private theorem holderOnWith_cauchyIntegral_of_bounded
    {R_in M₁ : ℝ} (hRin : 0 < R_in) (hM₁ : 0 ≤ M₁) {f : ℂ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (closedBall (0 : ℂ) R_in)))
    (hf_bdd : ∀ w : ℂ, |f w| ≤ M₁) :
    ∃ H_T : ℝ≥0, HolderOnWith H_T (1 / 2 : ℝ≥0)
      (fun z : ℂ ↦ (Real.pi : ℂ)⁻¹ • ∫ w in closedBall (0 : ℂ) R_in, (z - w)⁻¹ • (f w : ℂ))
      (closedBall (0 : ℂ) R_in) := by
  let K_c : ℝ := Real.pi⁻¹ * M₁ * (10 * Real.pi * (2 * R_in) ^ (1 / 2 : ℝ) +
    2 ^ (1 / 2 : ℝ) * (2 * Real.pi * ((2 * R_in + 1) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))))
  have hKc0 : 0 ≤ K_c := by positivity
  refine ⟨K_c.toNNReal, HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [Real.coe_toNNReal K_c hKc0]
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp [Real.zero_rpow]
  set d : ℝ := dist z₁ z₂; have hd_pos : 0 < d := dist_pos.mpr hne
  have hd_le : d ≤ 2 * R_in := (dist_triangle z₁ 0 z₂).trans <| by
    have h2 : dist (0 : ℂ) z₂ ≤ R_in := by simpa [dist_comm] using mem_closedBall.mp hz₂
    linarith [mem_closedBall.mp hz₁]
  set S := closedBall (0 : ℂ) R_in
  have hk_int : ∀ z : ℂ, IntegrableOn (fun w : ℂ ↦ (z - w)⁻¹) S volume := fun z ↦
    (Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact (isCompact_closedBall 0 R_in)
  have hint_sub : ∀ z : ℂ, IntegrableOn (fun w : ℂ ↦ (z - w)⁻¹ • (f w : ℂ)) S volume := fun z ↦ by
    refine ((hk_int z).norm.const_mul M₁).mono'
      ((hk_int z).aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas))
      (ae_of_all _ fun w ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bdd w) (norm_nonneg _))
  have hk_diff_int : IntegrableOn (fun w : ℂ ↦ ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖) S volume :=
    ((hk_int z₁).sub (hk_int z₂)).norm
  rw [dist_eq_norm, ← smul_sub, ← integral_sub (hint_sub z₁) (hint_sub z₂), norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hstep1 : ‖∫ w in S, ((z₁ - w)⁻¹ • (f w : ℂ) - (z₂ - w)⁻¹ • (f w : ℂ))‖ ≤
      M₁ * ∫ w in S, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hk_diff_int.const_mul M₁) (ae_of_all _ fun w ↦ by
      rw [← sub_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_bdd w) (norm_nonneg _))
  set A := closedBall z₁ (2 * d)
  have hsplit : ∫ w in S, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖ =
      (∫ w in S ∩ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖) +
        (∫ w in S \ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (measurableSet_closedBall.diff measurableSet_closedBall)
      (hk_diff_int.mono_set inter_subset_left) (hk_diff_int.mono_set sdiff_subset)]
    rw [inter_union_sdiff]
  have hkA : ∀ z : ℂ, IntegrableOn (fun w : ℂ ↦ (z - w)⁻¹) A volume := fun z ↦
    (Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact (isCompact_closedBall z₁ (2 * d))
  have hk1_A : IntegrableOn (fun w : ℂ ↦ ‖w - z₁‖⁻¹) A volume := by
    simpa only [IntegrableOn, norm_inv, norm_sub_rev] using (hkA z₁).norm
  have hk2_A : IntegrableOn (fun w : ℂ ↦ ‖w - z₂‖⁻¹) A volume := by
    simpa only [IntegrableOn, norm_inv, norm_sub_rev] using (hkA z₂).norm
  have hk_diff_A : IntegrableOn (fun w : ℂ ↦ ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖) A volume :=
    ((hkA z₁).sub (hkA z₂)).norm
  have hnear : ∫ w in S ∩ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖ ≤
      10 * Real.pi * (2 * R_in) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
    have h1 := TauCeti.integral_norm_sub_inv_closedBall_le_add (c := z₁) (w := z₁) (R := 0)
      (r := 2 * d) (by positivity) (mem_closedBall_self (by positivity))
    have h2 := TauCeti.integral_norm_sub_inv_closedBall_le_add (c := z₁) (w := z₂) (R := d)
      (r := 2 * d) (by positivity) (mem_closedBall.mpr (dist_comm z₂ z₁).le)
    calc ∫ w in S ∩ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖
        ≤ ∫ w in A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖ := setIntegral_mono_set hk_diff_A
            (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ hx ↦ hx.2)
      _ ≤ ∫ w in A, (‖w - z₁‖⁻¹ + ‖w - z₂‖⁻¹) := integral_mono_ae hk_diff_A (hk1_A.add hk2_A)
          (ae_of_all _ fun w ↦ (norm_sub_le _ _).trans_eq
            (by rw [norm_inv, norm_inv, norm_sub_rev z₁, norm_sub_rev z₂]))
      _ = (∫ w in A, ‖w - z₁‖⁻¹) + (∫ w in A, ‖w - z₂‖⁻¹) := integral_add hk1_A hk2_A
      _ ≤ 2 * Real.pi * (2 * d + 0) + 2 * Real.pi * (2 * d + d) := add_le_add h1 h2
      _ = 10 * Real.pi * (d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hd_pos]; norm_num; ring
      _ ≤ 10 * Real.pi * (2 * R_in) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
          rw [mul_assoc (10 * Real.pi)]; gcongr
  have hS_sub_ball : S \ A ⊆ ball z₁ (2 * R_in + 1) := fun w ⟨hwS, _⟩ ↦ mem_ball.mpr <|
    (dist_triangle w 0 z₁).trans_lt <| (add_le_add (mem_closedBall.mp hwS)
      (by simpa [dist_comm] using mem_closedBall.mp hz₁)).trans_lt (by linarith)
  have hrpow_big :
      IntegrableOn (fun w : ℂ ↦ ‖z₁ - w‖ ^ (-(3 / 2 : ℝ))) (ball z₁ (2 * R_in + 1)) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume)
      (by norm_num [Complex.finrank_real_complex]) z₁
  have hfar : ∫ w in S \ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖ ≤
      2 ^ (1 / 2 : ℝ) * (2 * Real.pi * ((2 * R_in + 1) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))) *
        d ^ (1 / 2 : ℝ) := by
    have hpt_far : ∀ w ∈ S \ A,
        ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖ ≤ (2 * d) ^ (1 / 2 : ℝ) * ‖z₁ - w‖ ^ (-(3 / 2 : ℝ)) := by
      intro w ⟨_, hwA⟩; rw [mem_closedBall, dist_comm, dist_eq_norm z₁ w, not_le] at hwA
      have hw1_pos : 0 < ‖z₁ - w‖ := lt_trans (by positivity) hwA
      have hw2_half : ‖z₁ - w‖ / 2 < ‖z₂ - w‖ := by
        have htri : ‖z₁ - w‖ ≤ ‖z₁ - z₂‖ + ‖z₂ - w‖ :=
          (congrArg norm (show z₁ - w = (z₁ - z₂) + (z₂ - w) by ring)).trans_le (norm_add_le _ _)
        rw [← dist_eq_norm z₁ z₂] at htri; linarith
      have hw2_pos : 0 < ‖z₂ - w‖ := lt_trans (half_pos hw1_pos) hw2_half
      have halg : (z₁ - w)⁻¹ - (z₂ - w)⁻¹ = (z₂ - z₁) / ((z₁ - w) * (z₂ - w)) := by
        field_simp [norm_pos_iff.mp hw1_pos, norm_pos_iff.mp hw2_pos]; ring
      rw [halg, norm_div, norm_mul, ← dist_eq_norm z₂ z₁, dist_comm z₂ z₁]
      have hstep_a : d / (‖z₁ - w‖ * ‖z₂ - w‖) ≤ 2 * d * ‖z₁ - w‖ ^ (-(2 : ℝ)) := calc
        d / (‖z₁ - w‖ * ‖z₂ - w‖) ≤ d / (‖z₁ - w‖ * (‖z₁ - w‖ / 2)) :=
          div_le_div_of_nonneg_left hd_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hw2_half.le hw1_pos.le)
        _ = 2 * d * (‖z₁ - w‖ ^ 2)⁻¹ := by field_simp
        _ = 2 * d * ‖z₁ - w‖ ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hw1_pos.le, Real.rpow_two]
      have h2d_le : (2 * d) ^ (1 / 2 : ℝ) ≤ ‖z₁ - w‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hwA.le (by norm_num)
      have h2d_sq : (2 * d) ^ (1 / 2 : ℝ) * (2 * d) ^ (1 / 2 : ℝ) = 2 * d := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc d / (‖z₁ - w‖ * ‖z₂ - w‖) ≤ 2 * d * ‖z₁ - w‖ ^ (-(2 : ℝ)) := hstep_a
        _ = (2 * d) ^ (1 / 2 : ℝ) * (2 * d) ^ (1 / 2 : ℝ) * ‖z₁ - w‖ ^ (-(2 : ℝ)) := by
            rw [h2d_sq]
        _ ≤ (2 * d) ^ (1 / 2 : ℝ) * ‖z₁ - w‖ ^ (1 / 2 : ℝ) * ‖z₁ - w‖ ^ (-(2 : ℝ)) := by gcongr
        _ = (2 * d) ^ (1 / 2 : ℝ) * ‖z₁ - w‖ ^ (-(3 / 2 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hw1_pos]; norm_num
    have hvol : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
      simp [Measure.real, Complex.volume_ball]
    calc ∫ w in S \ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖
        ≤ ∫ w in S \ A, (2 * d) ^ (1 / 2 : ℝ) * ‖z₁ - w‖ ^ (-(3 / 2 : ℝ)) := setIntegral_mono_on
            (hk_diff_int.mono_set sdiff_subset) ((hrpow_big.mono_set hS_sub_ball).const_mul _)
            (measurableSet_closedBall.diff measurableSet_closedBall) hpt_far
      _ = (2 * d) ^ (1 / 2 : ℝ) * ∫ w in S \ A, ‖z₁ - w‖ ^ (-(3 / 2 : ℝ)) := integral_const_mul _ _
      _ ≤ (2 * d) ^ (1 / 2 : ℝ) * ∫ w in ball z₁ (2 * R_in + 1), ‖z₁ - w‖ ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hrpow_big
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (ae_of_all _ fun _ hx ↦ hS_sub_ball hx))
            (by positivity)
      _ = 2 ^ (1 / 2 : ℝ) * (2 * Real.pi * ((2 * R_in + 1) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))) *
            d ^ (1 / 2 : ℝ) := by
          rw [TauCeti.integral_norm_sub_rpow_ball (by norm_num [Complex.finrank_real_complex])
            (by positivity) z₁, Complex.finrank_real_complex, Nat.cast_ofNat, hvol,
            Real.mul_rpow zero_le_two hd_pos.le]; norm_num; ring
  have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h12]
  calc Real.pi⁻¹ * ‖∫ w in S, ((z₁ - w)⁻¹ • (f w : ℂ) - (z₂ - w)⁻¹ • (f w : ℂ))‖
      ≤ Real.pi⁻¹ * (M₁ * ∫ w in S, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = Real.pi⁻¹ * M₁ * ((∫ w in S ∩ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖) +
          (∫ w in S \ A, ‖(z₁ - w)⁻¹ - (z₂ - w)⁻¹‖)) := by rw [hsplit]; ring
    _ ≤ Real.pi⁻¹ * M₁ * (10 * Real.pi * (2 * R_in) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) +
          2 ^ (1 / 2 : ℝ) * (2 * Real.pi * ((2 * R_in + 1) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))) *
            d ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (add_le_add hnear hfar) (by positivity)
    _ = K_c * d ^ (1 / 2 : ℝ) := by dsimp [K_c]; ring

theorem memLp_two_of_contDiffOn_compl_singleton_bounded
    {R_b M_b : ℝ} {f : ℂ → ℝ} (hs : Function.support f ⊆ closedBall (0 : ℂ) R_b)
    (hf_c : ContinuousOn f ({0}ᶜ)) (hf_bdd : ∀ z : ℂ, |f z| ≤ M_b) : MemLp f 2 volume := by
  have hm : AEStronglyMeasurable f volume := by
    have hc : AEStronglyMeasurable f (volume.restrict ({0}ᶜ)) :=
      hf_c.aestronglyMeasurable isOpen_compl_singleton.measurableSet
    have hae : ({0}ᶜ : Set ℂ) =ᵐ[volume] Set.univ := by simp [compl_eq_univ_sdiff]
    rwa [Measure.restrict_congr_set hae, Measure.restrict_univ] at hc
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R_b)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hbd : MemLp (fun z ↦ (closedBall (0 : ℂ) R_b).indicator f z) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (MemLp.of_bound hm.restrict M_b
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf_bdd z))
  exact hbd.mono hm (ae_of_all _ fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) R_b
    · rw [indicator_of_mem hz]
    · rw [Function.notMem_support.mp fun h ↦ hz (hs h), indicator_of_notMem hz])

theorem c1_half_holder_planarPotential_of_bounded
    {R_in M₁ : ℝ} (hRin : 0 < R_in) (hM₁ : 0 ≤ M₁) {f : ℂ → ℝ}
    (hf0 : f 0 = 0) (hs : Function.support f ⊆ closedBall (0 : ℂ) R_in)
    (hf_c1 : ContDiffOn ℝ 1 f ({0}ᶜ)) (hf_bdd : ∀ z : ℂ, |f z| ≤ M₁) :
    let P := TauCeti.planarNewtonianKernel ⋆ f
    ContDiffOn ℝ 1 P (ball (0 : ℂ) R_in) ∧
    (∀ z ∈ ball (0 : ℂ) R_in, fderiv ℝ P z = newtonianFDerivFromCauchy
      ((Real.pi : ℂ)⁻¹ • ∫ w in closedBall (0 : ℂ) R_in, (z - w)⁻¹ • (f w : ℂ))) ∧
    ∃ H_P : ℝ≥0, HolderOnWith H_P (1 / 2) (fderiv ℝ P) (ball (0 : ℂ) R_in) := by
  intro P
  have hf2 : MemLp f 2 volume :=
    memLp_two_of_contDiffOn_compl_singleton_bounded hs hf_c1.continuousOn hf_bdd
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) R_in) :=
    continuousOn_planarPotential_of_memLp_two hs hf2
  have hf_rpow : ∀ z : ℂ, |f z| ≤ (M₁ * R_in ^ (1 / 3 : ℝ)) * ‖z‖ ^ (-(1 / 3 : ℝ)) := fun z ↦ by
    by_cases hfz : f z = 0
    · rw [hfz, abs_zero]; positivity
    · have hz0 : z ≠ 0 := fun h ↦ hfz (h ▸ hf0)
      have hrp : R_in ^ (-(1 / 3 : ℝ)) ≤ ‖z‖ ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz0)
          (mem_closedBall_zero_iff.mp (hs hfz)) (by norm_num)
      calc |f z| ≤ M₁ := hf_bdd z
        _ = (M₁ * R_in ^ (1 / 3 : ℝ)) * R_in ^ (-(1 / 3 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hRin]; norm_num
        _ ≤ (M₁ * R_in ^ (1 / 3 : ℝ)) * ‖z‖ ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
  obtain ⟨_, _, hP_off⟩ :=
    fderiv_planarPotential_off_origin_and_bound hRin (by positivity) hs hf_c1 hf_rpow
  set S := closedBall (0 : ℂ) R_in
  let T : ℂ → ℂ := fun z ↦ (Real.pi : ℂ)⁻¹ • ∫ w in S, (z - w)⁻¹ • (f w : ℂ)
  let L_ext : ℂ → (ℂ →L[ℝ] ℝ) := fun z ↦ newtonianFDerivFromCauchy (T z)
  obtain ⟨H_T, hH_T⟩ :=
    holderOnWith_cauchyIntegral_of_bounded hRin hM₁ hf2.aestronglyMeasurable.restrict hf_bdd
  have hL_hol : HolderOnWith (‖newtonianFDerivFromCauchy‖₊ * H_T) (1 / 2) L_ext S :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      dsimp only [L_ext]; rw [dist_eq_norm, ← map_sub]
      refine (newtonianFDerivFromCauchy.le_opNorm _).trans ?_
      rw [← dist_eq_norm, NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hH_T.dist_le hx hy) (norm_nonneg _)
  have hL_cont : ContinuousOn L_ext S := hL_hol.continuousOn (by norm_num)
  have hL_eq : ∀ z₀ ∈ ball (0 : ℂ) R_in \ {0}, fderiv ℝ P z₀ = L_ext z₀ := fun z₀ hz₀ ↦ by
    obtain ⟨_, hfd_int, hfd_form, -⟩ := hP_off z₀ hz₀
    have hiC : ∀ v : ℂ, Integrable
        (fun w ↦ (fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v : ℂ) * (f w : ℂ))
        (volume.restrict S) := fun v ↦ by
      simpa using Complex.ofRealCLM.integrable_comp (hfd_int v).integrableOn
    have hiEq : ∀ v : ℂ, (∫ w in S, fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v * f w : ℝ) =
        ∫ w in S, (fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) v : ℂ) * (f w : ℂ) := fun v ↦ by
      simpa using (Complex.ofRealCLM.integral_comp_comm (hfd_int v).integrableOn).symm
    have hTz₀ :
        T z₀ = -2 * ((fderiv ℝ P z₀ 1 : ℂ) - Complex.I * (fderiv ℝ P z₀ Complex.I : ℂ)) := by
      dsimp only [T]; simp only [smul_eq_mul]; rw [← integral_const_mul]
      have hcongr : (fun w ↦ (Real.pi : ℂ)⁻¹ * ((z₀ - w)⁻¹ * (f w : ℂ))) = fun w ↦ (-2 : ℂ) *
          ((fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) 1 : ℂ) * (f w : ℂ) -
            Complex.I * ((fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) Complex.I : ℂ) *
              (f w : ℂ))) := by
        funext w
        calc (Real.pi : ℂ)⁻¹ * ((z₀ - w)⁻¹ * (f w : ℂ))
            = ((Real.pi : ℂ)⁻¹ * (z₀ - w)⁻¹) * (f w : ℂ) := by ring
          _ = (-2 * ((fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) 1 : ℂ) -
                Complex.I * (fderiv ℝ TauCeti.planarNewtonianKernel (z₀ - w) Complex.I : ℂ))) *
                (f w : ℂ) := by
              rw [TauCeti.pi_inv_mul_inv_eq_fderiv_planarNewtonianKernel (z₀ - w)]
          _ = _ := by ring
      rw [hcongr, integral_const_mul, integral_sub (hiC 1) ((hiC Complex.I).const_mul Complex.I),
        integral_const_mul, ← hiEq 1, ← hiEq Complex.I, ← hfd_form 1, ← hfd_form Complex.I]
    dsimp only [L_ext]; rw [hTz₀, newtonianFDerivFromCauchy_of_one_I]
  let Ω : Opens ℂ := ⟨ball (0 : ℂ) R_in, isOpen_ball⟩
  have hP_cΩ : ContinuousOn P Ω := hP_cont.mono ball_subset_closedBall
  have hL_cΩ : ContinuousOn L_ext Ω := hL_cont.mono ball_subset_closedBall
  have hweak : TauCeti.HasWeakFDerivOn volume Ω P L_ext :=
    TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable (Set.countable_singleton (0 : ℂ))
      hP_cΩ (hL_cΩ.locallyIntegrableOn isOpen_ball.measurableSet)
      fun z hz ↦ by rw [← hL_eq z hz]; exact (hP_off z hz).1.hasFDerivAt
  have hP_fd : ∀ z ∈ ball (0 : ℂ) R_in, fderiv ℝ P z = L_ext z :=
    fun z hz ↦ hweak.fderiv_eq_of_continuousOn hP_cΩ hL_cΩ hz
  refine ⟨hweak.contDiffOn_succ hP_cΩ (n := 0) (by simpa [contDiffOn_zero] using hL_cΩ), hP_fd,
    ‖newtonianFDerivFromCauchy‖₊ * H_T, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [hP_fd x hx, hP_fd y hy]
  exact hL_hol.dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy)

/-! ### 3. Higher Schauder gain and Weyl decomposition helpers -/

theorem planarPotential_gain_two_of_ckHolder
    {k : ℕ} {R_in R_out : ℝ} (hRin : 0 < R_in) (hRout : 0 ≤ R_out)
    (g : TauCeti.CkHolderSpace k (1 / 2) ℂ ℝ) (hs : Function.support g ⊆ closedBall (0 : ℂ) R_in)
    (hg_c1 : ContDiffOn ℝ 1 g ({0}ᶜ)) :
    let P := TauCeti.planarNewtonianKernel ⋆ g
    ContDiffOn ℝ (k + 2 : ℕ) P (ball (0 : ℂ) (R_out + 1)) ∧
    ∃ H' : ℝ≥0,
      HolderOnWith H' (1 / 2) (iteratedFDeriv ℝ (k + 2) P) (closedBall (0 : ℂ) R_out) := by
  intro P
  let g_ℂ : ℂ → ℂ := Complex.ofRealCLM ∘ g
  have hg_cd : ContDiff ℝ k g_ℂ := Complex.ofRealCLM.contDiff.comp g.contDiff
  have hg_supp : Function.support g_ℂ ⊆ closedBall (0 : ℂ) R_in :=
    (Function.support_comp_subset Complex.ofRealCLM.map_zero g).trans hs
  have hg_norm : ∀ i ≤ k, ∀ x : ℂ, ‖iteratedFDeriv ℝ i g_ℂ x‖ ≤ (‖g‖₊ : ℝ) := fun i hi x ↦ by
    rw [show g_ℂ = Complex.ofRealLI ∘ g from rfl,
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left g.contDiff.contDiffAt (by exact_mod_cast hi),
      coe_nnNorm]
    exact g.norm_iteratedFDeriv_apply_le hi x
  set H_g : ℝ≥0 := ‖Complex.ofRealCLM‖₊ * nnHolderNorm (1 / 2) (iteratedFDeriv ℝ k g)
  have hsub_cm {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup G'] [NormedSpace ℝ G'] (L : G →L[ℝ] G') {m : ℕ} (A B : ℂ [×m]→L[ℝ] G) :
      L.compContinuousMultilinearMap A - L.compContinuousMultilinearMap B =
        L.compContinuousMultilinearMap (A - B) := by ext; simp
  have hg_hol : HolderWith H_g (1 / 2) (iteratedFDeriv ℝ k g_ℂ) := by
    rw [← holderOnWith_univ]; refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [dist_eq_norm,
      Complex.ofRealCLM.iteratedFDeriv_comp_left g.contDiff.contDiffAt (i := k) le_rfl (x := x),
      Complex.ofRealCLM.iteratedFDeriv_comp_left g.contDiff.contDiffAt (i := k) le_rfl (x := y),
      hsub_cm]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [← dist_eq_norm]
    calc ‖Complex.ofRealCLM‖ * dist (iteratedFDeriv ℝ k g x) (iteratedFDeriv ℝ k g y)
        ≤ ‖Complex.ofRealCLM‖ *
            ((nnHolderNorm (1 / 2) (iteratedFDeriv ℝ k g) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (g.memHolder_iteratedFDeriv.holderWith.dist_le x y)
            (norm_nonneg _)
      _ = (H_g : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by dsimp [H_g]; ring
  obtain ⟨C_c, hC_c⟩ := TauCeti.exists_contDiffOn_holderOnWith_iteratedFDeriv_cauchyTransform
    (F := ℂ) k (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1) 0 hRin.le hRout
  obtain ⟨hT_cd, hT_hol, -⟩ := hC_c hg_cd hg_supp hg_hol hg_norm
  set T := TauCeti.cauchyTransform g_ℂ
  let D_P : ℂ → (ℂ →L[ℝ] ℝ) := newtonianFDerivFromCauchy ∘ T
  have hDP_cd : ContDiffOn ℝ (k + 1 : ℕ) D_P (ball (0 : ℂ) (R_out + 1)) :=
    newtonianFDerivFromCauchy.contDiff.comp_contDiffOn hT_cd
  set H_DP : ℝ≥0 := ‖newtonianFDerivFromCauchy‖₊ * (C_c * (H_g + ‖g‖₊))
  have hDP_hol :
      HolderOnWith H_DP (1 / 2) (iteratedFDeriv ℝ (k + 1) D_P) (closedBall (0 : ℂ) R_out) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hT_at : ∀ z ∈ closedBall (0 : ℂ) R_out, ContDiffAt ℝ (k + 1 : ℕ) T z := fun z hz ↦
      hT_cd.contDiffAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (lt_add_one R_out))))
    rw [dist_eq_norm, newtonianFDerivFromCauchy.iteratedFDeriv_comp_left (hT_at x hx) le_rfl,
      newtonianFDerivFromCauchy.iteratedFDeriv_comp_left (hT_at y hy) le_rfl, hsub_cm]
    refine (newtonianFDerivFromCauchy.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [← dist_eq_norm]
    calc ‖newtonianFDerivFromCauchy‖ *
          dist (iteratedFDeriv ℝ (k + 1) T x) (iteratedFDeriv ℝ (k + 1) T y)
        ≤ ‖newtonianFDerivFromCauchy‖ *
            ((C_c * (H_g + ‖g‖₊) : ℝ≥0) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hT_hol.dist_le hx hy) (norm_nonneg _)
      _ = (H_DP : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by dsimp [H_DP]; ring
  let R_big : ℝ := R_in + R_out + 2
  let g₀ : ℂ → ℝ := Function.update (g : ℂ → ℝ) 0 0
  have hg₀_ae : g₀ =ᵐ[volume] (g : ℂ → ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw using
      Function.update_of_ne hw 0 g
  have hP_eq : P = TauCeti.planarNewtonianKernel ⋆ g₀ := funext fun z ↦ by
    dsimp only [P]; rw [convolution_lsmul_swap, convolution_lsmul_swap]
    exact integral_congr_ae (hg₀_ae.mono fun w hw ↦ by simp [hw])
  have hg₀_supp : Function.support g₀ ⊆ closedBall (0 : ℂ) R_big := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ hw (by simp [g₀, h])
    have hgw : g w ≠ 0 := by
      rw [Function.mem_support] at hw; dsimp only [g₀] at hw; rwa [Function.update_of_ne hw0] at hw
    exact closedBall_subset_closedBall (by dsimp [R_big]; linarith) (hs hgw)
  have hg₀_bdd : ∀ z : ℂ, |g₀ z| ≤ ‖g‖ := fun z ↦ by
    by_cases hz : z = 0
    · simp [g₀, hz, norm_nonneg]
    · dsimp only [g₀]; rw [Function.update_of_ne hz, ← Real.norm_eq_abs]; exact g.norm_apply_le z
  obtain ⟨hP0_c1, hP0_fd, -⟩ := c1_half_holder_planarPotential_of_bounded
    (by positivity : 0 < R_big) (norm_nonneg g) (Function.update_self 0 0 g) hg₀_supp
    (hg_c1.congr fun w hw ↦ Function.update_of_ne (mem_compl_singleton_iff.mp hw) 0 g) hg₀_bdd
  rw [← hP_eq] at hP0_c1 hP0_fd
  have hsub_out : ball (0 : ℂ) (R_out + 1) ⊆ ball (0 : ℂ) R_big :=
    ball_subset_ball (by dsimp [R_big]; linarith)
  have hfd_eq_DP : ∀ z ∈ ball (0 : ℂ) (R_out + 1), fderiv ℝ P z = D_P z := fun z hz ↦ by
    rw [hP0_fd z (hsub_out hz)]; dsimp only [D_P, T, Function.comp_apply]
    rw [TauCeti.cauchyTransform_apply]; congr 2
    rw [integral_congr_ae (hg₀_ae.restrict.mono fun w hw ↦
      show (z - w)⁻¹ • (g₀ w : ℂ) = (z - w)⁻¹ • (g w : ℂ) by simp [hw])]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      simp [Function.notMem_support.mp fun h ↦
        hw (closedBall_subset_closedBall (by dsimp [R_big]; linarith) (hs h))]
  have hP_ck2 : ContDiffOn ℝ (k + 2 : ℕ) P (ball (0 : ℂ) (R_out + 1)) := by
    rw [show ((k + 2 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 by push_cast; ring,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨(hP0_c1.mono hsub_out).differentiableOn one_ne_zero, by simp, hDP_cd.congr hfd_eq_DP⟩
  refine ⟨hP_ck2, H_DP, fun x hx y hy ↦ ?_⟩
  have hiter_eq : ∀ z ∈ closedBall (0 : ℂ) R_out, iteratedFDeriv ℝ (k + 2) P z =
      (continuousMultilinearCurryRightEquiv' ℝ (k + 1) ℂ ℝ).symm
        (iteratedFDeriv ℝ (k + 1) D_P z) := fun z hz ↦ by
    have hev : fderiv ℝ P =ᶠ[𝓝 z] D_P :=
      Eventually.mono (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
          (lt_add_one R_out)))) hfd_eq_DP
    rw [iteratedFDeriv_succ_eq_comp_right (n := k + 1), Function.comp_apply,
      (hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
  rw [hiter_eq x hx, hiter_eq y hy]
  exact ((LinearIsometryEquiv.isometry _).comp_holderOnWith hDP_hol) x hx y hy

theorem contDiffOn_infty_add_planarPotential_on_ball
    {r₀ r_in r_cut : ℝ} (hr_cut : r_in ≤ r_cut) (hr_sub : r_cut < r₀)
    {w g q : ℂ → ℝ} (hw_cont : ContinuousOn w (ball (0 : ℂ) r₀))
    (hw_weak : ∀ φ : 𝓓(⟨ball (0 : ℂ) r₀, isOpen_ball⟩, ℝ),
      ∫ z, Δ (φ : ℂ → ℝ) z * w z = ∫ z, φ z * g z)
    (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) r_cut) (hq_lp2 : MemLp q 2 volume)
    (hq_eq : ∀ z ∈ ball (0 : ℂ) r_in \ {0}, q z = g z) :
    ContDiffOn ℝ ∞ (w + TauCeti.planarNewtonianKernel ⋆ q) (ball (0 : ℂ) r_in) := by
  set P := TauCeti.planarNewtonianKernel ⋆ q
  have hq_cs : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_cut) hq_supp
  have hq_int : Integrable q volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r_cut)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((hq_lp2.restrict (closedBall (0 : ℂ) r_cut)).integrable one_le_two)
      fun z hz ↦ Function.notMem_support.mp fun h ↦ hz (hq_supp h)
  let V_in : Opens ℂ := ⟨ball (0 : ℂ) r_in, isOpen_ball⟩
  have hV : V_in ≤ (⟨ball (0 : ℂ) r₀, isOpen_ball⟩ : Opens ℂ) :=
    ball_subset_ball (hr_cut.trans_lt hr_sub).le
  have hP_cV : ContinuousOn P V_in :=
    (continuousOn_planarPotential_of_memLp_two hq_supp hq_lp2).mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr_cut))
  have hw_cV : ContinuousOn w V_in := hw_cont.mono hV
  have hcont : ContinuousOn (w + P) V_in := hw_cV.add hP_cV
  have hharm : HarmonicOnNhd (w + P) V_in := by
    refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hcont).2
      (TauCeti.weaklyHarmonicOn_iff.2 ⟨hcont.locallyIntegrableOn isOpen_ball.measurableSet,
        fun φ ↦ ?_⟩)
    have hφq : ∫ z, φ z * q z = ∫ z, φ z * g z := by
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz0
      by_cases hz : z ∈ ball (0 : ℂ) r_in
      · exact congrArg ((φ : ℂ → ℝ) z * ·) (hq_eq z ⟨hz, hz0⟩)
      · have hφ0 : (φ : ℂ → ℝ) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)
        change (φ : ℂ → ℝ) z * q z = (φ : ℂ → ℝ) z * g z; rw [hφ0, zero_mul, zero_mul]
    have hint {u : ℂ → ℝ} (hu : ContinuousOn u V_in) :
        Integrable fun z ↦ Δ (φ : ℂ → ℝ) z * u z := by
      simpa [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℂ (𝓓(V_in, ℝ)) φ)
          (hu.locallyIntegrableOn isOpen_ball.measurableSet)
    have hw_ext := hw_weak ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hV⟩
    change ∫ z, Δ (φ : ℂ → ℝ) z * w z = ∫ z, φ z * g z at hw_ext
    simp only [Pi.add_apply, smul_eq_mul, mul_add]
    rw [integral_add (hint hw_cV) (hint hP_cV), hw_ext,
      integral_laplacian_mul_potential_of_integrable hq_int hq_cs
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, hφq, add_neg_cancel]
  intro z hz; exact (_root_.HarmonicAt.analyticAt (hharm z hz)).contDiffAt.contDiffWithinAt

end Papers.arxiv_2503_12804
