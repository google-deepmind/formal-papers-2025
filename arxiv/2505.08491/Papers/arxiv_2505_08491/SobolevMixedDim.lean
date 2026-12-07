module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev Spaces, 1D Poincaré Inequality, and Trace-Average Operator for 3D-1D Models

This module constructs the genuine Sobolev function spaces and trace operators underlying Section 2
and Section 2.1 of Dimola, Franco, and Zunino (`arXiv:2505.08491v1`):

1. **3D and 1D Sobolev spaces**: `H1Space Ω = TauCeti.W1p volume Ω 2`, centerline interval
   `intervalOpens S = (0, S)`, endpoint trace functionals `intervalLeftTraceL` and
   `intervalRightTraceL`, closed Dirichlet subspaces `h1IntervalZeroLeftSubmodule` and
   `h1DirichletZeroSubmodule` ($H^1_{0,\partial\Lambda_D}(0, S)$), and translated affine solution
   manifold `H1DirichletOneSet` ($H^1_{\partial\Lambda_D}(0, S)$).
2. **1D Poincaré inequality**: `sobolev_interval_poincare` and `sobolev_interval_poincare_left`
   establishing `‖value w‖_{L²(0, S)} ≤ S * ‖gradient w‖_{L²(0, S)}` when `w` vanishes on at
   least one endpoint of `(0, S)`.
3. **Lipschitz frontier-trace and cross-sectional average operator**: `frontierSurfaceMeasure`,
   `pushforwardPerimeterMeasure`, bounded trace `sobolevTraceOp`, cross-sectional average
   projection `sobolevCrossSectionAvgProj`, genuine trace-average operator `sobolevTraceAvgOp`
   ($\mathcal{T}_\Lambda$), and `h1IntervalToLp`.

## Main declarations

* `e3ToProd`, `H1Space`, `intervalOpens`, `intervalLeftTraceL`, `intervalRightTraceL`,
  `h1IntervalZeroLeftSubmodule`, `h1DirichletZeroSubmodule`, `H1DirichletOneSet`,
  `mem_H1DirichletOneSet_iff_sub_const_one`.
* `sobolev_interval_poincare`, `sobolev_interval_poincare_left`.
* `frontierSurfaceMeasure`, `pushforwardPerimeterMeasure`, `isFiniteMeasure_frontierSurfaceMeasure`,
  `sobolevTraceOp`, `sobolevCrossSectionAvgProj`, `sobolevTraceAvgOp`,
  `sobolevTraceAvgOp_inner_eq`, `h1IntervalToLp`.

## Source correspondence

* `preprint.tex` (`arXiv:2505.08491v1`), Section 2 and Section 2.1 (Eq. (1)–(4), lines 145–190):
  `H1Space`, `h1IntervalZeroLeftSubmodule`, `h1DirichletZeroSubmodule`, `H1DirichletOneSet`,
  `sobolev_interval_poincare`, `sobolevTraceOp`, `sobolevTraceAvgOp`, `h1IntervalToLp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08491

open MeasureTheory TauCeti
open scoped ENNReal RealInnerProductSpace NNReal TopologicalSpace

/-- Canonical isometric linear equivalence identifying $\mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`) with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` for applying
Lipschitz boundary trace operators. -/
def e3ToProd : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])
  invFun y := WithLp.toLp 2 ![y.fst, y.snd 0, y.snd 1]
  left_inv x := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> rfl
  right_inv y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> rfl
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Open 3D Sobolev space $H^1(\Omega) = W^{1,2}(\Omega)$ (`TauCeti.W1p volume Ω 2`) equipped with
its genuine distributional weak gradient `TauCeti.W1p.gradientL`. -/
abbrev H1Space (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) : Type :=
  W1p volume Ω 2

/-- Open centerline arc-length interval `(0, S)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev intervalOpens (S : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo 0 S, isOpen_Ioo⟩

/-- Left-endpoint trace functional on $H^1(0, S)$ sending `w ↦ w(0)` via `W1p.intervalTraceL`. -/
def intervalLeftTraceL {S : ℝ} (hS : 0 < S) : W1p volume (intervalOpens S) 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (W1p.intervalTraceL hS)

/-- Right-endpoint trace functional on $H^1(0, S)$ sending `w ↦ w(S)` via `W1p.intervalTraceL`. -/
def intervalRightTraceL {S : ℝ} (hS : 0 < S) : W1p volume (intervalOpens S) 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (W1p.intervalTraceL hS)

/-- Homogeneous 1D Sobolev subspace $H^1_{0, \{0\}}(0, S) = \{w \in H^1(0, S) : w(0) = 0\}$
corresponding to Dirichlet boundary conditions at $s = 0$. -/
def h1IntervalZeroLeftSubmodule {S : ℝ} (hS : 0 < S) :
    Submodule ℝ (W1p volume (intervalOpens S) 2) :=
  LinearMap.ker (intervalLeftTraceL hS).toLinearMap

/-- General Dirichlet-homogeneous 1D Sobolev subspace $H^1_{0, \partial\Lambda_D}(0, S)$ for any
subset `∂Λ_D ⊆ {0, S}` encoded by `(dirLeft dirRight : Bool)`. -/
def h1DirichletZeroSubmodule {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) :
    Submodule ℝ (W1p volume (intervalOpens S) 2) :=
  (if dirLeft then LinearMap.ker (intervalLeftTraceL hS).toLinearMap else ⊤) ⊓
    (if dirRight then LinearMap.ker (intervalRightTraceL hS).toLinearMap else ⊤)

theorem isClosed_h1DirichletZeroSubmodule {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) :
    IsClosed (h1DirichletZeroSubmodule hS dirLeft dirRight :
      Set (W1p volume (intervalOpens S) 2)) := by
  have h1 : IsClosed (↑(if dirLeft then LinearMap.ker (intervalLeftTraceL hS).toLinearMap
      else ⊤) : Set (W1p volume (intervalOpens S) 2)) := by
    cases dirLeft
    · simp
    · exact (intervalLeftTraceL hS).isClosed_ker
  have h2 : IsClosed (↑(if dirRight then LinearMap.ker (intervalRightTraceL hS).toLinearMap
      else ⊤) : Set (W1p volume (intervalOpens S) 2)) := by
    cases dirRight
    · simp
    · exact (intervalRightTraceL hS).isClosed_ker
  exact h1.inter h2

scoped instance instCompleteSpaceH1IntervalZeroLeft {S : ℝ} (hS : 0 < S) :
    CompleteSpace (h1IntervalZeroLeftSubmodule hS) :=
  (intervalLeftTraceL hS).isClosed_ker.completeSpace_coe

scoped instance instCompleteSpaceH1DirichletZero {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) :
    CompleteSpace (h1DirichletZeroSubmodule hS dirLeft dirRight) :=
  (isClosed_h1DirichletZeroSubmodule hS dirLeft dirRight).completeSpace_coe

/-- Affine 1D Sobolev solution manifold $H^1_{\partial\Lambda_D}(0, S) =
\{w \in H^1(0, S) : w|_{\partial\Lambda_D} \equiv 1\}$ from `preprint.tex` line 182. -/
def H1DirichletOneSet {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) :
    Set (W1p volume (intervalOpens S) 2) :=
  {w | (dirLeft → intervalLeftTraceL hS w = 1) ∧ (dirRight → intervalRightTraceL hS w = 1)}

theorem intervalLeftTraceL_apply {S : ℝ} (hS : 0 < S) (w : W1p volume (intervalOpens S) 2) :
    intervalLeftTraceL hS w = W1p.intervalRepresentativeL hS w ⟨0, Set.left_mem_Icc.2 hS.le⟩ := by
  rw [intervalLeftTraceL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    W1p.intervalTraceL_apply]

theorem intervalRightTraceL_apply {S : ℝ} (hS : 0 < S) (w : W1p volume (intervalOpens S) 2) :
    intervalRightTraceL hS w = W1p.intervalRepresentativeL hS w ⟨S, Set.right_mem_Icc.2 hS.le⟩ := by
  rw [intervalRightTraceL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    W1p.intervalTraceL_apply]

theorem mem_h1DirichletZeroSubmodule_iff {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool)
    (w : W1p volume (intervalOpens S) 2) :
    w ∈ h1DirichletZeroSubmodule hS dirLeft dirRight ↔
      (dirLeft = true → intervalLeftTraceL hS w = 0) ∧
      (dirRight = true → intervalRightTraceL hS w = 0) := by
  simp only [h1DirichletZeroSubmodule, Submodule.mem_inf]
  cases dirLeft <;> cases dirRight <;> simp [LinearMap.mem_ker]

theorem mem_H1DirichletOneSet_iff {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool)
    (w : W1p volume (intervalOpens S) 2) :
    w ∈ H1DirichletOneSet hS dirLeft dirRight ↔
      (dirLeft = true → intervalLeftTraceL hS w = 1) ∧
      (dirRight = true → intervalRightTraceL hS w = 1) := by
  rfl

/-- Exact translation equivalence between `H1DirichletOneSet` ($u_\Lambda = 1$ on
$\partial\Lambda_D$) and the Hilbert subspace `h1DirichletZeroSubmodule` ($w = 0$ on
$\partial\Lambda_D$). -/
theorem mem_H1DirichletOneSet_iff_sub_const_one {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool)
    [IsFiniteMeasure (volume.restrict (intervalOpens S : Set ℝ))]
    (w : W1p volume (intervalOpens S) 2) :
    w ∈ H1DirichletOneSet hS dirLeft dirRight ↔
      w - W1p.const 1 ∈ h1DirichletZeroSubmodule hS dirLeft dirRight := by
  have hL : intervalLeftTraceL hS (W1p.const 1) = 1 := by
    rw [intervalLeftTraceL_apply, W1p.intervalRepresentativeL_const]; rfl
  have hR : intervalRightTraceL hS (W1p.const 1) = 1 := by
    rw [intervalRightTraceL_apply, W1p.intervalRepresentativeL_const]; rfl
  simp only [H1DirichletOneSet, Set.mem_ofPred_eq, h1DirichletZeroSubmodule, Submodule.mem_inf]
  cases dirLeft <;> cases dirRight <;>
    simp [LinearMap.mem_ker, hL, hR, sub_eq_zero]

private lemma abs_intervalRepresentativeL_le_of_left_zero {S : ℝ} (hS : 0 < S)
    {w : W1p volume (intervalOpens S) 2} (h0 : intervalLeftTraceL hS w = 0)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 S) :
    |W1p.intervalRepresentativeL hS w ⟨s, Set.Ioo_subset_Icc_self hs⟩| ≤
      Real.sqrt S * ‖W1p.gradient w‖ := by
  let s₀ : Set.Icc 0 S := ⟨0, Set.left_mem_Icc.2 hS.le⟩
  let s₁ : Set.Icc 0 S := ⟨s, Set.Ioo_subset_Icc_self hs⟩
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hS w s₀ s₁
  have hw0 : W1p.intervalRepresentativeL hS w s₀ = 0 := by
    rw [intervalLeftTraceL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      W1p.intervalTraceL_apply] at h0
    exact h0
  rw [hw0, sub_zero] at hftc
  have hind_mem : MemLp ((Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume.restrict (Set.Ioo 0 S)) := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
    · exact measurable_const.indicator measurableSet_Ioc
    · filter_upwards with r
      by_cases hr : r ∈ Set.Ioc 0 s <;> simp [hr]
  let indLp : Lp ℝ 2 (volume.restrict (Set.Ioo 0 S)) := hind_mem.toLp _
  have hint_eq : ∫ r in (0 : ℝ)..s, W1p.gradient w r = ⟪indLp, W1p.gradient w⟫ := by
    rw [intervalIntegral.integral_of_le hs.1.le, L2.inner_def]
    have hae : (fun r ↦ ⟪indLp r, W1p.gradient w r⟫) =ᵐ[volume.restrict (Set.Ioo 0 S)]
        (Set.Ioc 0 s).indicator (fun r ↦ W1p.gradient w r) := by
      filter_upwards [hind_mem.coeFn_toLp] with r hr
      rw [RCLike.inner_apply, conj_trivial, hr]
      by_cases hmem : r ∈ Set.Ioc 0 s <;> simp [hmem, mul_comm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc, Set.inter_eq_left.mpr (Set.Ioc_subset_Ioo_right hs.2)]
  have hnorm_ind : ‖indLp‖ ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    have hae2 : (fun r ↦ ‖indLp r‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 S)]
        (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hind_mem.coeFn_toLp] with r hr
      rw [hr]
      by_cases hmem : r ∈ Set.Ioc 0 s <;> simp [hmem]
    rw [integral_congr_ae hae2, integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioo_right hs.2), Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hs.1.le]
    exact hs.2.le
  rw [← hftc, hint_eq]
  exact (abs_real_inner_le_norm indLp (W1p.gradient w)).trans
    (mul_le_mul_of_nonneg_right hnorm_ind (norm_nonneg _))

private lemma abs_intervalRepresentativeL_le_of_right_zero {S : ℝ} (hS : 0 < S)
    {w : W1p volume (intervalOpens S) 2} (hR : intervalRightTraceL hS w = 0)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 S) :
    |W1p.intervalRepresentativeL hS w ⟨s, Set.Ioo_subset_Icc_self hs⟩| ≤
      Real.sqrt S * ‖W1p.gradient w‖ := by
  let s₁ : Set.Icc 0 S := ⟨s, Set.Ioo_subset_Icc_self hs⟩
  let s₂ : Set.Icc 0 S := ⟨S, Set.right_mem_Icc.2 hS.le⟩
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hS w s₁ s₂
  have hwS : W1p.intervalRepresentativeL hS w s₂ = 0 := by
    rw [intervalRightTraceL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      W1p.intervalTraceL_apply] at hR
    exact hR
  rw [hwS, zero_sub] at hftc
  have hind_mem : MemLp ((Set.Ioc s S).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume.restrict (Set.Ioo 0 S)) := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
    · exact measurable_const.indicator measurableSet_Ioc
    · filter_upwards with r
      by_cases hr : r ∈ Set.Ioc s S <;> simp [hr]
  let indLp : Lp ℝ 2 (volume.restrict (Set.Ioo 0 S)) := hind_mem.toLp _
  have hint_eq : ∫ r in s..S, W1p.gradient w r = ⟪indLp, W1p.gradient w⟫ := by
    rw [intervalIntegral.integral_of_le hs.2.le, L2.inner_def]
    have hae : (fun r ↦ ⟪indLp r, W1p.gradient w r⟫) =ᵐ[volume.restrict (Set.Ioo 0 S)]
        (Set.Ioc s S).indicator (fun r ↦ W1p.gradient w r) := by
      filter_upwards [hind_mem.coeFn_toLp] with r hr
      rw [RCLike.inner_apply, conj_trivial, hr]
      by_cases hmem : r ∈ Set.Ioc s S <;> simp [hmem, mul_comm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc]
    have hinter : Set.Ioc s S ∩ Set.Ioo 0 S = Set.Ioo s S := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, ⟨lt_trans hs.1 h1, h2⟩⟩
    rw [hinter, restrict_Ioo_eq_restrict_Ioc]
  have hnorm_ind : ‖indLp‖ ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    have hae2 : (fun r ↦ ‖indLp r‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 S)]
        (Set.Ioc s S).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hind_mem.coeFn_toLp] with r hr
      rw [hr]
      by_cases hmem : r ∈ Set.Ioc s S <;> simp [hmem]
    rw [integral_congr_ae hae2, integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply measurableSet_Ioc]
    have hsub : (volume : Measure ℝ) (Set.Ioc s S ∩ Set.Ioo 0 S) ≤ ENNReal.ofReal S := by
      have hsub1 : Set.Ioc s S ∩ Set.Ioo 0 S ⊆ Set.Ioc 0 S :=
        fun r hr ↦ ⟨lt_trans hs.1 hr.1.1, hr.1.2⟩
      exact (measure_mono hsub1).trans (by rw [Real.volume_Ioc, sub_zero])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub).trans (by simp [hS.le])
  rw [← abs_neg, ← hftc, hint_eq]
  exact (abs_real_inner_le_norm indLp (W1p.gradient w)).trans
    (mul_le_mul_of_nonneg_right hnorm_ind (norm_nonneg _))

/-- **1D Sobolev Poincaré inequality on `(0, S)` with boundary trace zero on at least one endpoint**
(`0 ∈ ∂Λ_D` or `S ∈ ∂Λ_D`): `‖value w‖_{L²(0, S)} ≤ S * ‖gradient w‖_{L²(0, S)}`. -/
theorem sobolev_interval_poincare {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool}
    (hD : dirLeft = true ∨ dirRight = true) {w : W1p volume (intervalOpens S) 2}
    (hw : w ∈ h1DirichletZeroSubmodule hS dirLeft dirRight) :
    ‖W1p.value w‖ ≤ S * ‖W1p.gradient w‖ := by
  have hp : ∀ (s : ℝ) (hs : s ∈ Set.Ioo 0 S),
      (W1p.intervalRepresentativeL hS w ⟨s, Set.Ioo_subset_Icc_self hs⟩) ^ 2 ≤
        S * ‖W1p.gradient w‖ ^ 2 := by
    intro s hs
    have habs : |W1p.intervalRepresentativeL hS w ⟨s, Set.Ioo_subset_Icc_self hs⟩| ≤
        Real.sqrt S * ‖W1p.gradient w‖ := by
      rcases hD with rfl | rfl
      · have h0 : intervalLeftTraceL hS w = 0 := by
          simpa [h1DirichletZeroSubmodule] using hw.1
        exact abs_intervalRepresentativeL_le_of_left_zero hS h0 hs
      · have hR : intervalRightTraceL hS w = 0 := by
          simpa [h1DirichletZeroSubmodule] using hw.2
        exact abs_intervalRepresentativeL_le_of_right_zero hS hR hs
    calc (W1p.intervalRepresentativeL hS w ⟨s, Set.Ioo_subset_Icc_self hs⟩) ^ 2
        = |W1p.intervalRepresentativeL hS w ⟨s, Set.Ioo_subset_Icc_self hs⟩| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt S * ‖W1p.gradient w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = Real.sqrt S ^ 2 * ‖W1p.gradient w‖ ^ 2 := by ring
      _ = S * ‖W1p.gradient w‖ ^ 2 := by rw [Real.sq_sqrt hS.le]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hS.le (norm_nonneg _))]
  apply Real.sqrt_le_sqrt
  have hval : ‖W1p.value w‖ ^ 2 = ∫ s in Set.Ioo 0 S, (W1p.value w s) ^ 2 :=
    (W1p.integral_value_sq_eq_norm_value_sq w).symm
  rw [hval]
  have hae : (fun s ↦ (W1p.value w s) ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 S)]
      (fun s ↦ (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2) := by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hS w] with s hs
    rw [hs]
  rw [integral_congr_ae hae]
  have hle_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 S),
      (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2 ≤
        S * ‖W1p.gradient w‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hproj : Set.projIcc 0 S hS.le s = ⟨s, Set.Ioo_subset_Icc_self hs⟩ :=
      Set.projIcc_of_mem hS.le (Set.Ioo_subset_Icc_self hs)
    rw [hproj]
    exact hp s hs
  have hint_lhs : Integrable (fun s ↦
      (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2)
      (volume.restrict (Set.Ioo 0 S)) := by
    have hsq_int : Integrable (fun s ↦ (W1p.value w s) ^ 2) (volume.restrict (Set.Ioo 0 S)) := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (W1p.value w)).integrable_sq
    exact hsq_int.congr hae
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 S)) := ⟨by simp [Real.volume_Ioo]⟩
  calc ∫ s in Set.Ioo 0 S, (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2
      ≤ ∫ _ in Set.Ioo 0 S, S * ‖W1p.gradient w‖ ^ 2 :=
        integral_mono_ae hint_lhs (integrable_const _) hle_ae
    _ = S * (S * ‖W1p.gradient w‖ ^ 2) := by
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hS.le]
    _ = (S * ‖W1p.gradient w‖) ^ 2 := by ring

/-- Left-endpoint specialization of `sobolev_interval_poincare` on
`h1IntervalZeroLeftSubmodule`. -/
theorem sobolev_interval_poincare_left {S : ℝ} (hS : 0 < S)
    {w : W1p volume (intervalOpens S) 2} (hw : w ∈ h1IntervalZeroLeftSubmodule hS) :
    ‖W1p.value w‖ ≤ S * ‖W1p.gradient w‖ :=
  sobolev_interval_poincare hS (dirLeft := true) (dirRight := false) (Or.inl rfl)
    ⟨hw, trivial⟩

/-- Frontier surface measure $\sigma_\Gamma$ on the transformed Lipschitz interface domain $D'$
via 2-dimensional Euclidean Hausdorff measure `μHE[2]`. -/
abbrev frontierSurfaceMeasure
    (D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :
    Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
  (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] :
      Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict
    (frontier (D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))

/-- Pushforward interface arc-length measure $\nu_\Lambda = (\pi_s)_* \sigma_\Gamma$ on
$\mathbb{R}$ encoding the perimeter weight $|\partial\mathcal{D}(s)|\, ds$. -/
abbrev pushforwardPerimeterMeasure
    (D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) : Measure ℝ :=
  (frontierSurfaceMeasure D').map (fun y ↦ y.fst)

/-- Automatic finiteness of `frontierSurfaceMeasure D'` on any bounded Lipschitz domain via the
frontier trace of the constant function `1`. -/
theorem isFiniteMeasure_frontierSurfaceMeasure
    {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))} {L : ℝ≥0}
    (hD' : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) :
    IsFiniteMeasure (frontierSurfaceMeasure D') := by
  have : IsFiniteMeasure (volume.restrict
      (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  let u1 : W1p volume D' 2 := W1p.const 1
  let tr1 := W1p.frontierTrace (p := 2) (by norm_num) hD' hb u1
  have hae : tr1 =ᵐ[frontierSurfaceMeasure D'] (fun _ ↦ (1 : ℝ)) :=
    W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) (by norm_num) hD' hb continuousOn_const
      (by
        filter_upwards [Lp.coeFn_const 2
          (volume.restrict (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) (1 : ℝ)]
          with x hx
        simpa [u1] using hx)
  have hmem : MemLp (fun _ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ (1 : ℝ)) 2
      (frontierSurfaceMeasure D') :=
    (Lp.memLp tr1).ae_eq hae
  rw [memLp_const_iff (by norm_num) (by norm_num)] at hmem
  exact ⟨hmem.resolve_left one_ne_zero⟩

/-- Bounded Lipschitz trace operator `W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (frontierSurfaceMeasure D')`
on a subdomain `D ≤ Ω` carried by `e3ToProd` onto a bounded Lipschitz domain `D'`. -/
def sobolevTraceOp {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) :
    H1Space Ω →L[ℝ] Lp ℝ 2 (frontierSurfaceMeasure D') :=
  (W1p.frontierTrace (p := 2) (by norm_num) hD'lip hD'bd).comp
    ((W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv hD'eq).comp
      (W1p.restrictL hD))

theorem sobolevTraceOp_apply {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
    (u : H1Space Ω) :
    sobolevTraceOp hD hD'eq hD'lip hD'bd u =
      W1p.frontierTrace (p := 2) (by norm_num) hD'lip hD'bd
        (W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv hD'eq
          (W1p.restrictL hD u)) := by
  rw [sobolevTraceOp]
  rfl

/-- Cross-sectional average projection operator
$\Pi_{\Gamma \to \Lambda} : L^2(\Gamma, \sigma_\Gamma) \toL[\mathbb{R}] L^2(\Lambda, \nu_\Lambda)$
defined as the Hilbert adjoint of pullback along the axial projection $y \mapsto y_1$. -/
def sobolevCrossSectionAvgProj
    (D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :
    Lp ℝ 2 (frontierSurfaceMeasure D') →L[ℝ] Lp ℝ 2 (pushforwardPerimeterMeasure D') :=
  let hmp : MeasurePreserving (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ y.fst)
      (frontierSurfaceMeasure D') (pushforwardPerimeterMeasure D') :=
    ⟨(WithLp.continuous_fst (p := 2) (α := ℝ) (β := EuclideanSpace ℝ (Fin 2))).measurable, rfl⟩
  (Lp.compMeasurePreservingₗᵢ ℝ (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ y.fst)
    hmp).toContinuousLinearMap.adjoint

/-- **Genuine Sobolev trace-average operator** $\mathcal{T}_\Lambda : H^1(\Omega) \toL[\mathbb{R}]
L^2(\Lambda, \nu_\Lambda)$ obtained by composing the Lipschitz boundary trace on
$\Gamma = \partial D$ with the cross-sectional average projection $\Pi_{\Gamma \to \Lambda}$
(`preprint.tex`, line 147). -/
def sobolevTraceAvgOp {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) :
    H1Space Ω →L[ℝ] Lp ℝ 2 (pushforwardPerimeterMeasure D') :=
  (sobolevCrossSectionAvgProj D').comp (sobolevTraceOp hD hD'eq hD'lip hD'bd)

theorem sobolevTraceAvgOp_apply {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
    (u : H1Space Ω) :
    sobolevTraceAvgOp hD hD'eq hD'lip hD'bd u =
      sobolevCrossSectionAvgProj D' (sobolevTraceOp hD hD'eq hD'lip hD'bd u) := by
  rw [sobolevTraceAvgOp]
  rfl

/-- Cross-sectional averaging characterizing identity:
$\langle \mathcal{T}_\Lambda u, f \rangle_{L^2(\Lambda, \nu_\Lambda)} =
\langle u|_\Gamma, f \circ \pi_s \rangle_{L^2(\Gamma, \sigma_\Gamma)}$. -/
theorem sobolevTraceAvgOp_inner_eq {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
    (u : H1Space Ω) (f : Lp ℝ 2 (pushforwardPerimeterMeasure D')) :
    ⟪sobolevTraceAvgOp hD hD'eq hD'lip hD'bd u, f⟫ =
      ⟪sobolevTraceOp hD hD'eq hD'lip hD'bd u,
        Lp.compMeasurePreservingₗᵢ ℝ (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ y.fst)
          ⟨(WithLp.continuous_fst (p := 2) (α := ℝ)
            (β := EuclideanSpace ℝ (Fin 2))).measurable, rfl⟩ f⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma memLp_intervalRepresentative_projIcc {S : ℝ} (hS : 0 < S) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (w : W1p volume (intervalOpens S) 2) :
    MemLp (fun s ↦ W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) 2 ν :=
  MemLp.of_bound (W1p.continuous_intervalRepresentativeL_projIcc hS w).aestronglyMeasurable
    ‖W1p.intervalRepresentativeL hS w‖ (Filter.Eventually.of_forall fun s ↦ by
      simpa only [Real.norm_eq_abs] using
        (W1p.intervalRepresentativeL hS w).norm_coe_le_norm _)

/-- Continuous embedding of 1D Sobolev functions $w \in H^1(0, S)$ into $L^2(\mathbb{R}, \nu)$
for any finite measure `ν : Measure ℝ`, via `W1p.intervalRepresentativeL`. -/
def h1IntervalToLp {S : ℝ} (hS : 0 < S) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    W1p volume (intervalOpens S) 2 →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_intervalRepresentative_projIcc hS ν w).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_intervalRepresentative_projIcc hS ν (u + v)).coeFn_toLp,
          (memLp_intervalRepresentative_projIcc hS ν u).coeFn_toLp,
          (memLp_intervalRepresentative_projIcc hS ν v).coeFn_toLp,
          Lp.coeFn_add ((memLp_intervalRepresentative_projIcc hS ν u).toLp _)
            ((memLp_intervalRepresentative_projIcc hS ν v).toLp _)] with s hs1 hs2 hs3 hadd
        simp only [map_add, ContinuousMap.add_apply, Pi.add_apply] at hs1 hs2 hs3 hadd ⊢
        linarith
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_intervalRepresentative_projIcc hS ν (c • u)).coeFn_toLp,
          (memLp_intervalRepresentative_projIcc hS ν u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_intervalRepresentative_projIcc hS ν u).toLp _)] with
            s hs1 hs2 hsmul
        change ((memLp_intervalRepresentative_projIcc hS ν (c • u)).toLp _) s =
          (c • (memLp_intervalRepresentative_projIcc hS ν u).toLp _) s
        rw [hs1, hsmul, Pi.smul_apply, hs2]
        simp [map_smul, ContinuousMap.smul_apply, smul_eq_mul] }
    (Real.sqrt (ν.real Set.univ) *
      (((S - 0)⁻¹ + 1) * (ENNReal.ofReal (S - 0) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal))
    fun w ↦ by
      have hrep := W1p.norm_intervalRepresentativeL_le hS w
      have hbound : ‖(memLp_intervalRepresentative_projIcc hS ν w).toLp _‖ ≤
          ‖W1p.intervalRepresentativeL hS w‖ * Real.sqrt (ν.real Set.univ) := by
        rw [← Real.sqrt_sq (norm_nonneg _),
          ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
        apply Real.sqrt_le_sqrt
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
        have hae : (fun s ↦ ‖((memLp_intervalRepresentative_projIcc hS ν w).toLp _) s‖ ^ 2) =ᵐ[ν]
            fun s ↦ (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2 := by
          filter_upwards [(memLp_intervalRepresentative_projIcc hS ν w).coeFn_toLp] with s hs
          rw [hs, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hae]
        have hle : ∀ s, (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2 ≤
            ‖W1p.intervalRepresentativeL hS w‖ ^ 2 := fun s ↦ by
          calc _ = |W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)| ^ 2 :=
                (sq_abs _).symm
            _ ≤ ‖W1p.intervalRepresentativeL hS w‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _)
                ((W1p.intervalRepresentativeL hS w).norm_coe_le_norm _) 2
        calc ∫ s, (W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)) ^ 2 ∂ν
            ≤ ∫ _ : ℝ, ‖W1p.intervalRepresentativeL hS w‖ ^ 2 ∂ν :=
              integral_mono_ae
                (by simpa [Real.norm_eq_abs, sq_abs] using
                  (memLp_intervalRepresentative_projIcc hS ν w).integrable_sq)
                (integrable_const _) (Filter.Eventually.of_forall hle)
          _ = ν.real Set.univ * ‖W1p.intervalRepresentativeL hS w‖ ^ 2 := by
              simp [integral_const, smul_eq_mul]
          _ = (‖W1p.intervalRepresentativeL hS w‖ * Real.sqrt (ν.real Set.univ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; ring
      calc _ ≤ ‖W1p.intervalRepresentativeL hS w‖ * Real.sqrt (ν.real Set.univ) := hbound
        _ = Real.sqrt (ν.real Set.univ) * ‖W1p.intervalRepresentativeL hS w‖ := mul_comm _ _
        _ ≤ Real.sqrt (ν.real Set.univ) *
              ((((S - 0)⁻¹ + 1) * (ENNReal.ofReal (S - 0) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) *
                ‖w‖) :=
            mul_le_mul_of_nonneg_left hrep (Real.sqrt_nonneg _)
        _ = _ := by ring

theorem sobolevCrossSectionAvgProj_compMeasurePreserving
    (D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))
    (f : Lp ℝ 2 (pushforwardPerimeterMeasure D')) :
    let hmp : MeasurePreserving (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ y.fst)
        (frontierSurfaceMeasure D') (pushforwardPerimeterMeasure D') :=
      ⟨(WithLp.continuous_fst (p := 2) (α := ℝ) (β := EuclideanSpace ℝ (Fin 2))).measurable, rfl⟩
    sobolevCrossSectionAvgProj D' (Lp.compMeasurePreservingₗᵢ ℝ _ hmp f) = f := by
  intro hmp
  apply ext_inner_right ℝ
  intro g
  rw [sobolevCrossSectionAvgProj, ContinuousLinearMap.adjoint_inner_left]
  exact (Lp.compMeasurePreservingₗᵢ ℝ _ hmp).inner_map_map f g

theorem h1IntervalToLp_const_one {S : ℝ} (hS : 0 < S) (ν : Measure ℝ) [IsFiniteMeasure ν]
    [IsFiniteMeasure (volume.restrict (intervalOpens S : Set ℝ))] :
    h1IntervalToLp hS ν (W1p.const 1 : W1p volume (intervalOpens S) 2) = Lp.const 2 ν (1 : ℝ) := by
  have hrep : W1p.intervalRepresentativeL hS (W1p.const 1 : W1p volume (intervalOpens S) 2) =
      ContinuousMap.const _ (1 : ℝ) := by
    rw [W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (intervalOpens S : Set ℝ)) (1 : ℝ)] with s hs
    simpa [W1p.value_const] using hs
  apply Lp.ext
  filter_upwards [(memLp_intervalRepresentative_projIcc hS ν (W1p.const 1)).coeFn_toLp,
    Lp.coeFn_const (2 : ℝ≥0∞) ν (1 : ℝ)] with s hs1 hs2
  change ((memLp_intervalRepresentative_projIcc hS ν (W1p.const 1)).toLp _) s =
    (Lp.const 2 ν (1 : ℝ)) s
  rw [hs1, hs2, hrep]
  rfl

/-- Concrete nested-ball 3D geometry (`D = B_{1/4}(1/2, 0, 0) ⊂ B_1(0) = Ω ⊂ ℝ³`) with finite
perimeter pushforward measure and a nonzero Lipschitz frontier-trace average `sobolevTraceAvgOp`
mapping constant `1` to `Lp.const 2 _ 1 ≠ 0`. -/
theorem nestedBallSobolevSetup :
    ∃ (Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hD : D ≤ Ω)
      (D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))
      (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _))
      (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith
        (1 : ℝ≥0))
      (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
      (_ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
      (_ : IsFiniteMeasure (pushforwardPerimeterMeasure D')),
      sobolevTraceAvgOp hD hD'eq hD'lip hD'bd (W1p.const 1) =
        Lp.const 2 (pushforwardPerimeterMeasure D') (1 : ℝ) ∧
      sobolevTraceAvgOp hD hD'eq hD'lip hD'bd (W1p.const 1) ≠ 0 := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
  let D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Metric.ball c (1 / 4), Metric.isOpen_ball⟩
  have hc_norm : ‖c‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    simp [c, Fin.sum_univ_three]
  have hD_le : D ≤ Ω := by
    intro x hx; change dist x c < 1 / 4 at hx; change dist x 0 < 1
    rw [dist_zero_right]; rw [dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith [hc_norm]
      _ < 1 := by norm_num
  let D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    ⟨Metric.ball (e3ToProd c) (1 / 4), Metric.isOpen_ball⟩
  have hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _) := by
    ext y; simp only [D', D, Set.mem_preimage, TopologicalSpace.Opens.coe_mk, Metric.mem_ball]
    change dist y (e3ToProd c) < 1 / 4 ↔ dist (e3ToProd.symm y) c < 1 / 4
    rw [← e3ToProd.symm.dist_map y (e3ToProd c), LinearIsometryEquiv.symm_apply_apply]
  have hD'lip :
      (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith (1 : ℝ≥0) :=
    isLipschitzDomainWith_ball (e3ToProd c) (by norm_num) one_pos
  have hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    Metric.isBounded_ball
  have hfinD : IsFiniteMeasure (frontierSurfaceMeasure D') :=
    isFiniteMeasure_frontierSurfaceMeasure hD'lip hD'bd
  have hfinν : IsFiniteMeasure (pushforwardPerimeterMeasure D') := Measure.isFiniteMeasure_map _ _
  have hfinΩ : IsFiniteMeasure (volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict
      (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  let TΛ := sobolevTraceAvgOp hD_le hD'eq hD'lip hD'bd
  let u1Ω : H1Space Ω := W1p.const 1
  let u1D : W1p volume D 2 := W1p.const 1
  have hu1_restrict : W1p.restrictL hD_le u1Ω = u1D := by
    apply W1p.restrictL_eq_of_value_ae_eq
    have hD1 := Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)
    have hΩ1_pre : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) →
        (Lp.const 2 (volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)) x = 1 :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp (by
        filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
          (volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)] with x hx
        exact hx)
    have hΩ1 : ∀ᵐ x ∂volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3))),
        (Lp.const 2 (volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)) x = 1 :=
      (ae_restrict_iff' D.isOpen.measurableSet).mpr (hΩ1_pre.mono fun x hx hxD ↦ hx (hD_le hxD))
    filter_upwards [hD1, hΩ1] with x hx1 hx2
    simp only [u1Ω, u1D, W1p.value_const] at *
    exact hx2.trans hx1.symm
  have hu1_ae : W1p.value (W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv
      hD'eq u1D) =ᵐ[volume.restrict (D' : Set _)] fun _ ↦ (1 : ℝ) := by
    have hmp := e3ToProd.symm.toAffineIsometryEquiv.measurePreserving
    have hD1_eq : W1p.value u1D =ᵐ[volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3)))]
        Function.const _ (1 : ℝ) := by
      simpa [u1D, W1p.value_const] using Lp.coeFn_const (2 : ℝ≥0∞)
        (volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)
    have hD1 : ∀ᵐ x ∂volume, x ∈ (D : Set _) → W1p.value u1D x = 1 :=
      (ae_restrict_iff' D.isOpen.measurableSet).mp hD1_eq
    have hD'1 : ∀ᵐ y ∂volume.restrict (D' : Set _),
        W1p.value u1D (e3ToProd.symm y) = 1 := by
      refine (ae_restrict_iff' D'.isOpen.measurableSet).mpr ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae hD1] with y hy hy_mem
      exact hy (show y ∈ e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _) by
        rw [← hD'eq]; exact hy_mem)
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e3ToProd.symm.toAffineIsometryEquiv
      hD'eq u1D, hD'1] with y hy1 hy2
    exact hy1.trans hy2
  have hu1D_not_w1p0 : u1D ∉ w1p0Submodule volume D 2 := by
    intro hw0
    have hpoin := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (c := c) (R := 1 / 4) subset_rfl hw0
    have hg0 : W1p.gradient u1D = 0 := W1p.gradient_const 1
    rw [hg0, norm_zero, mul_zero] at hpoin
    have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))) (D : Set _) :=
      Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self (by norm_num)⟩
    have hvol_lt : (volume : Measure (EuclideanSpace ℝ (Fin 3))) (D : Set _) < ⊤ := by
      change volume (Metric.ball c (1 / 4)) < ⊤; exact Metric.isBounded_ball.measure_lt_top
    have hne0 : NeZero (volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨fun h ↦ hvol_pos.ne' (by
        have h0 : volume.restrict (↑D : Set (EuclideanSpace ℝ (Fin 3))) Set.univ = 0 := by simp [h]
        simpa [Measure.restrict_apply_univ] using h0)⟩
    have hv_norm : 0 < ‖W1p.value u1D‖ := by
      rw [W1p.value_const, Lp.norm_const 2 _ (1 : ℝ) two_ne_zero, norm_one, one_mul,
        ENNReal.toReal_ofNat, one_div, Measure.real_def, Measure.restrict_apply_univ]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne) _
    linarith
  have htr_ne : sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω ≠ 0 := by
    intro h0
    have hcomp_eq : W1p.compAffineIsometryEquivL e3ToProd.toAffineIsometryEquiv.symm hD'eq u1D =
        W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv hD'eq u1D := by
      apply W1p.ext_value; apply Lp.ext
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae e3ToProd.toAffineIsometryEquiv.symm
          hD'eq u1D,
        W1p.value_compAffineIsometryEquivL_ae e3ToProd.symm.toAffineIsometryEquiv
          hD'eq u1D] with y hy1 hy2
      exact hy1.trans hy2.symm
    have htr0 : W1p.frontierTrace (p := 2) (by norm_num) hD'lip hD'bd
        (W1p.compAffineIsometryEquivL e3ToProd.toAffineIsometryEquiv.symm hD'eq u1D) = 0 := by
      refine (congrArg (W1p.frontierTrace (p := 2) (by norm_num) hD'lip hD'bd)
        (hcomp_eq.trans (congrArg
          (W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv hD'eq)
          hu1_restrict.symm))).trans ?_
      exact (sobolevTraceOp_apply hD_le hD'eq hD'lip hD'bd u1Ω).symm.trans h0
    exact hu1D_not_w1p0 ((W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
      (p := 2) (by norm_num) hD'lip hD'bd e3ToProd.toAffineIsometryEquiv
      (by exact hD'eq) u1D).mpr htr0)
  have hae_tr : sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω =ᵐ[frontierSurfaceMeasure D']
      fun _ ↦ (1 : ℝ) := by
    have htr1_eq : sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω =
        W1p.frontierTrace (p := 2) (by norm_num) hD'lip hD'bd
          (W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv hD'eq u1D) :=
      (sobolevTraceOp_apply hD_le hD'eq hD'lip hD'bd u1Ω).trans
        (congrArg (fun z ↦ W1p.frontierTrace (p := 2) (by norm_num) hD'lip hD'bd
          (W1p.compAffineIsometryEquivL e3ToProd.symm.toAffineIsometryEquiv hD'eq z))
          hu1_restrict)
    rw [htr1_eq]
    exact W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) (by norm_num) hD'lip hD'bd
      continuousOn_const hu1_ae
  let f1 : Lp ℝ 2 (pushforwardPerimeterMeasure D') := Lp.const 2 _ (1 : ℝ)
  let hmp : MeasurePreserving (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ y.fst)
      (frontierSurfaceMeasure D') (pushforwardPerimeterMeasure D') :=
    ⟨(WithLp.continuous_fst (p := 2) (α := ℝ) (β := EuclideanSpace ℝ (Fin 2))).measurable, rfl⟩
  have hpb : Lp.compMeasurePreservingₗᵢ ℝ
      (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ y.fst) hmp f1 =
      sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω := by
    change Lp.compMeasurePreserving _ hmp f1 = sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f1 hmp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_const 2 (pushforwardPerimeterMeasure D') (1 : ℝ)),
      hae_tr] with y hy1 hy2 hy3
    exact (hy1.trans hy2).trans hy3.symm
  have hT_eq : TΛ u1Ω = f1 := by
    dsimp only [TΛ]
    rw [sobolevTraceAvgOp_apply, ← hpb]
    exact sobolevCrossSectionAvgProj_compMeasurePreserving D' f1
  have hT_ne_u1 : TΛ u1Ω ≠ 0 := by
    intro hT0
    have hin : ⟪sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω,
        sobolevTraceOp hD_le hD'eq hD'lip hD'bd u1Ω⟫ = 0 := by
      have hinner := sobolevTraceAvgOp_inner_eq hD_le hD'eq hD'lip hD'bd u1Ω f1
      rw [hT0, inner_zero_left, hpb] at hinner; exact hinner.symm
    exact htr_ne (inner_self_eq_zero.mp hin)
  exact ⟨Ω, D, hD_le, D', hD'eq, hD'lip, hD'bd, hfinΩ, hfinν, hT_eq, hT_ne_u1⟩

end Papers.arxiv_2505_08491

end
