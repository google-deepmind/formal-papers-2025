/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00834.ContinuousFormulation

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Korn's Inequality, Pure-Neumann Coercivity, and Rigid-Body Projection

Establishes coercivity of the heterogeneous elastic energy form on `RigidBodyFreeH1Vec`
(`\ref{eq:elas_constraint}`) and constructs the rigid-motion projection decomposition used to
recover the full weak Neumann elasticity equations (`\ref{eq:elas}`) in Cocke et al.
(`arXiv:2505.00834v1`, Section 2):

1. **Korn's Inequality on `RigidBodyFreeH1Vec`**: combines Korn's second inequality
   (`TauCeti.PDE.korn_second_inequality`), Rellich–Kondrachov compactness
   (`TauCeti.PDE.isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain`), and
   disjointness from infinitesimal rigid motions
   (`disjoint_ker_sobolevSymmStrainL_rigidBodyFreeSubmodule`) to prove
   `korn_rigidBodyFree_inequality`.
2. **Coercivity of `rigidElasticBilin`**: proves `isCoercive_rigidElasticBilin` from
   `korn_rigidBodyFree_inequality` and uniform positive definiteness of `ℂ(x)`.
3. **Rigid-Motion Projection Decomposition**: constructs `rigidMotionH1Vec a B` for
   `x ↦ a + B x` (`Bᵀ = -B`), proves `sobolevSymmStrainL_rigidMotionH1Vec_eq_zero`, and proves
   `exists_rigidMotion_sub_mem_rigidBodyFreeSubmodule` via invertibility of the rotational moment
   operator on skew-symmetric matrices.

## Main declarations

* `Papers.arxiv_2505_00834.korn_rigidBodyFree_inequality`,
  `Papers.arxiv_2505_00834.rigidElasticBilin`,
  `Papers.arxiv_2505_00834.rigidElasticBilin_apply`,
  `Papers.arxiv_2505_00834.isCoercive_rigidElasticBilin`,
  `Papers.arxiv_2505_00834.rigidMotionH1Vec`,
  `Papers.arxiv_2505_00834.value_rigidMotionH1Vec_ae`,
  `Papers.arxiv_2505_00834.sobolevSymmStrainL_rigidMotionH1Vec_eq_zero`,
  `Papers.arxiv_2505_00834.exists_rigidMotion_sub_mem_rigidBodyFreeSubmodule`.

## Source correspondence

* `\label{eq:elas}` (`hedm_strain_recovery.tex:74-81`): `korn_rigidBodyFree_inequality`,
  `isCoercive_rigidElasticBilin`, `exists_rigidMotion_sub_mem_rigidBodyFreeSubmodule`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00834

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section CoercivityAndProjection

/-- Extract `Bornology.IsBounded` from `MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBounded_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) : Bornology.IsBounded Ω :=
  (isBoundedLipschitzDomain_iff.mp hΩ).1

/-- **Korn's inequality on `RigidBodyFreeH1Vec`**: on a bounded connected Lipschitz domain `Ω`,
`‖u‖_{H^1} ≤ c⁻¹ ‖ε(u)‖_{L^2}` for every `u ∈ rigidBodyFreeSubmodule`. -/
theorem korn_rigidBodyFree_inequality {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ rigidBodyFreeSubmodule (isBounded_of_isBoundedLipschitzDomain hΩ),
      c * ‖u‖ ≤ ‖sobolevSymmStrainL u‖ := by
  obtain ⟨C₂, hC₂, hkorn2⟩ := korn_second_inequality hd hΩ
  have hcomp : IsCompactOperator (sobolevHkVecCastLEL (Ω := Ω) (Nat.zero_le 1)) :=
    isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain hd hΩ Nat.zero_lt_one
  have hcomp_val : IsCompactOperator (sobolevH1VecValueL (Ω := Ω)) := by
    have heq : (sobolevH1VecValueL (Ω := Ω) : SobolevH1Vec Ω → _) =
        (sobolevHkVecCastLEL (Ω := Ω) (Nat.zero_le 1) : SobolevHkVec Ω 1 → SobolevHkVec Ω 0) := by
      funext u
      refine PiLp.ext fun i ↦ ?_
      have h1 := sobolevHkVecCastLEL_apply (Ω := Ω) (Nat.zero_le 1) (u : SobolevHkVec Ω 1) i
      rw [wkpCastLEL_succ (le_refl 0), wkpCastLEL_refl, ContinuousLinearMap.id_comp,
        Wkp.lowerOrderL_apply, Wkp.lowerOrder_zero] at h1
      rw [sobolevH1VecValueL_apply]
      exact h1.symm
    rw [heq]
    exact hcomp
  let K_op : SobolevH1Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (1 / Real.sqrt C₂) • sobolevH1VecValueL (Ω := Ω)
  have hK_comp : IsCompactOperator K_op := hcomp_val.smul (1 / Real.sqrt C₂)
  have hbound : ∀ u : SobolevH1Vec Ω,
      ‖u‖ ≤ (1 / Real.sqrt C₂) * ‖sobolevSymmStrainL u‖ + ‖K_op u‖ := by
    intro u
    have hsq : (Real.sqrt C₂ * ‖u‖) ^ 2 ≤
        (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖) ^ 2 := by
      calc (Real.sqrt C₂ * ‖u‖) ^ 2
          = C₂ * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC₂.le]
        _ ≤ ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2 := hkorn2 u
        _ ≤ (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖) ^ 2 := by
            nlinarith [norm_nonneg (sobolevSymmStrainL u), norm_nonneg (sobolevH1VecValueL u)]
    have hlin : Real.sqrt C₂ * ‖u‖ ≤ ‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖ :=
      le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsqrt_pos : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂
    have hK_norm : ‖K_op u‖ = (1 / Real.sqrt C₂) * ‖sobolevH1VecValueL u‖ := by
      dsimp only [K_op]
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hK_norm, one_div]
    calc ‖u‖ = (Real.sqrt C₂)⁻¹ * (Real.sqrt C₂ * ‖u‖) := by
            field_simp [hsqrt_pos.ne']
      _ ≤ (Real.sqrt C₂)⁻¹ * (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (Real.sqrt C₂)⁻¹ * ‖sobolevSymmStrainL u‖ +
            (Real.sqrt C₂)⁻¹ * ‖sobolevH1VecValueL u‖ := by ring
  exact ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (T := sobolevSymmStrainL (Ω := Ω)) hK_comp hbound
    (isClosed_rigidBodyFreeSubmodule (isBounded_of_isBoundedLipschitzDomain hΩ))
    (disjoint_ker_sobolevSymmStrainL_rigidBodyFreeSubmodule
      (isBounded_of_isBoundedLipschitzDomain hΩ) hconn)

/-- Restriction of the heterogeneous elastic bilinear form `heteroElasticBilin C` to the
rigid-body-free Hilbert space `RigidBodyFreeH1Vec`. -/
def rigidElasticBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d) :
    RigidBodyFreeH1Vec hb →L[ℝ] RigidBodyFreeH1Vec hb →L[ℝ] ℝ :=
  (heteroElasticBilin C).bilinearComp
    (rigidBodyFreeSubmodule hb).subtypeL (rigidBodyFreeSubmodule hb).subtypeL

/-- Evaluation of `rigidElasticBilin`. -/
@[simp]
theorem rigidElasticBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d) (u v : RigidBodyFreeH1Vec hb) :
    rigidElasticBilin hb C u v = heteroElasticBilin C u.1 v.1 := by
  simp [rigidElasticBilin]

/-- Coercivity of `rigidElasticBilin` on `RigidBodyFreeH1Vec` via Korn's inequality and uniform
positive definiteness of `ℂ(x)`. -/
theorem isCoercive_rigidElasticBilin {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d) :
    IsCoercive (rigidElasticBilin (isBounded_of_isBoundedLipschitzDomain hΩ) C) := by
  obtain ⟨cK, hcK, hkorn⟩ := korn_rigidBodyFree_inequality hd hΩ hconn
  refine ⟨C.coerciveConst * cK ^ 2, mul_pos C.coerciveConst_pos (sq_pos_of_pos hcK), fun u ↦ ?_⟩
  rw [rigidElasticBilin_apply]
  have h1 := heteroElasticBilin_strain_coercive C u.1
  have h2 := hkorn u.1 u.2
  have h2_sq : cK ^ 2 * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u.1‖ ^ 2 := by
    calc cK ^ 2 * ‖u‖ ^ 2 = (cK * ‖u.1‖) ^ 2 := by rw [mul_pow, Submodule.norm_coe]
      _ ≤ ‖sobolevSymmStrainL u.1‖ ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg hcK.le (norm_nonneg _)),
              abs_of_nonneg (norm_nonneg _)]
            exact h2)
  calc C.coerciveConst * cK ^ 2 * ‖u‖ * ‖u‖
      = C.coerciveConst * (cK ^ 2 * ‖u‖ ^ 2) := by ring
    _ ≤ C.coerciveConst * ‖sobolevSymmStrainL u.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2_sq C.coerciveConst_pos.le
    _ ≤ heteroElasticBilin C u.1 u.1 := h1

/-- Construction of an infinitesimal rigid-body displacement `x ↦ a + B x` (`Bᵀ = -B`) as an
element of `SobolevH1Vec Ω` on any bounded open domain `Ω`. -/
def rigidMotionH1Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (a : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) : SobolevH1Vec Ω :=
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  WithLp.toLp 2 fun i : Fin d ↦
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ a i + ∑ j : Fin d, B i j * x j
    let g_vec : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ B i j
    let hmem : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      let M : ℝ := |a i| + ∑ j : Fin d, |B i j| * max R 0
      refine MemLp.mono' (memLp_const M) ?_ ?_
      · have hsum_cont :
            Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, B i j * x j) := by
          refine Finset.univ.induction_on continuous_const fun k s hk ih ↦ ?_
          simp_rw [Finset.sum_insert hk]
          exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)).add ih
        exact (continuous_const.add hsum_cont).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have h1 := hR hx; rw [mem_closedBall_zero_iff] at h1
        rw [Real.norm_eq_abs]
        dsimp only [f, M]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le x j).trans (h1.trans (le_max_left R 0))) (abs_nonneg _)
    W1p.mk (hmem.toLp f) (Lp.const 2 _ g_vec) <| by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        ∑ j : Fin d,
          B i j • (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt f L x := by
        intro x
        have hLf : (fun y : EuclideanSpace ℝ (Fin d) ↦ L y) =
            fun y ↦ ∑ j : Fin d, B i j * y j := by
          ext y
          simp only [L, sum_apply, smul_apply, smul_eq_mul]
          rfl
        simpa only [f, zero_add, hLf] using (hasFDerivAt_const (a i) x).fun_add L.hasFDerivAt
      have hL_eq : L = innerSL ℝ g_vec := by
        ext v
        simp only [L, sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g_vec]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change B i j * v.ofLp j = v.ofLp j * B i j
        ring
      have hloc : LocallyIntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ f x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
        have hfeq : (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ f x) = fun _ ↦ L :=
          funext fun x ↦ (hfderiv x).fderiv
        rw [hfeq]
        exact locallyIntegrableOn_const L
      have hdiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ f x :=
        fun x _ ↦ (hfderiv x).differentiableAt
      have hw : HasWeakFDerivOn volume Ω f (fun x ↦ fderiv ℝ f x) :=
        hasWeakFDerivOn_of_differentiableOn hloc hdiff
      refine (hw.congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_vec] with x hx
      rw [(hfderiv x).fderiv, hL_eq, hx]
      rfl

/-- Pointwise a.e. value of `rigidMotionH1Vec`. -/
theorem value_rigidMotionH1Vec_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (a : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    W1p.value (rigidMotionH1Vec hb a B i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ a i + ∑ j : Fin d, B i j * x j := by
  dsimp only [rigidMotionH1Vec]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- A skew-symmetric rigid-body displacement has identically zero symmetric strain. -/
theorem sobolevSymmStrainL_rigidMotionH1Vec_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (a : Fin d → ℝ) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB_skew : ∀ i j : Fin d, B i j = -B j i) :
    sobolevSymmStrainL (rigidMotionH1Vec hb a B) = 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  rw [sobolevSymmStrainL_apply, PiLp.zero_apply, PiLp.zero_apply, smul_eq_zero]
  right
  have hderiv (p q : Fin d) :
      w1pPartialDerivL q (rigidMotionH1Vec hb a B p) =
        Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (B p q) := by
    refine Lp.ext_iff.mpr ?_
    have hg_ae :
        (W1p.gradient (rigidMotionH1Vec hb a B p) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun _ ↦ WithLp.toLp 2 fun k : Fin d ↦ B p k := by
      dsimp only [rigidMotionH1Vec]
      rw [W1p.gradient_mk]
      exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) _
    filter_upwards [w1pPartialDerivL_apply_ae q (rigidMotionH1Vec hb a B p),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (B p q),
      hg_ae] with x h1 h2 h3
    rw [h1, h2, h3, EuclideanSpace.inner_single_right]
    simp
  rw [hderiv i j, hderiv j i, hB_skew i j]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [Lp.coeFn_add
    (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (-B j i))
    (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (B j i)),
    Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (-B j i),
    Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (B j i),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2 h3 h4
  change (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (-B j i) +
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (B j i)) x =
    ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
      EuclideanSpace ℝ (Fin d) → ℝ) x
  rw [h1, Pi.add_apply, h2, h3, h4]
  simp

private def skewMatrixSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {B | ∀ i j : Fin d, B i j = -B j i}
  add_mem' {A B} hA hB i j := by simp [hA i j, hB i j]; ring
  zero_mem' i j := by simp
  smul_mem' c {A} hA i j := by simp [hA i j]

/-- Every displacement `v ∈ H¹(Ω; ℝ^d)` on a nonempty bounded open domain admits a unique
infinitesimal rigid-body motion `r(x) = a + B x` (`Bᵀ = -B`) whose subtraction lands in
`rigidBodyFreeSubmodule hb`. -/
theorem exists_rigidMotion_sub_mem_rigidBodyFreeSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (v : SobolevH1Vec Ω) :
    ∃ (a : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      (∀ i j : Fin d, B i j = -B j i) ∧
      v - rigidMotionH1Vec hb a B ∈ rigidBodyFreeSubmodule hb := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  let volΩ : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let xBar : Fin d → ℝ := fun j ↦ volΩ⁻¹ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j
  have hint_coord (j : Fin d) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine (integrableOn_const (hs := hb.measure_lt_top.ne) (C := max R 0)).mono'
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have h1 := hR hx; rw [mem_closedBall_zero_iff] at h1
    rw [Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x j).trans (h1.trans (le_max_left R 0))
  have hint_yc (j : Fin d) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x j - xBar j)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (hint_coord j).sub (integrableOn_const hb.measure_lt_top.ne)
  have hint_prod_yc (i k : Fin d) :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - xBar i) * (x k - xBar k))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine ((hint_yc k).norm.const_mul (max R 0 + |xBar i|)).mono'
      ((hint_yc i).aestronglyMeasurable.mul (hint_yc k).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have h1 := hR hx; rw [mem_closedBall_zero_iff] at h1
    have hxi : |x i| ≤ max R 0 := (PiLp.norm_apply_le x i).trans (h1.trans (le_max_left R 0))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left hxi _)) (abs_nonneg _)
  let rotOp : skewMatrixSubmodule d →ₗ[ℝ] skewMatrixSubmodule d :=
    { toFun := fun B ↦
        ⟨Matrix.of fun i j ↦
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ((x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
             (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))),
         fun i j ↦ by
           simp only [Matrix.of_apply]
           have hneg : (fun x : EuclideanSpace ℝ (Fin d) ↦
               (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
               (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))) =
               fun x ↦ -((x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k)) -
                 (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k))) := by
             ext x; ring
           rw [hneg, integral_neg]⟩
      map_add' := fun A B ↦ by
        ext i j
        simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
        have hint_mk (M : skewMatrixSubmodule d) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
            (x i - xBar i) * (∑ k : Fin d, M.1 j k * (x k - xBar k)) -
            (x j - xBar j) * (∑ k : Fin d, M.1 i k * (x k - xBar k)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
          have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
              (x i - xBar i) * (∑ k : Fin d, M.1 j k * (x k - xBar k)) -
              (x j - xBar j) * (∑ k : Fin d, M.1 i k * (x k - xBar k))) =
              fun x ↦ ∑ k : Fin d, (M.1 j k * ((x i - xBar i) * (x k - xBar k)) -
                M.1 i k * ((x j - xBar j) * (x k - xBar k))) := by
            ext x
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
          rw [heq]
          refine integrable_finset_sum_aux Finset.univ _ fun k _ ↦ ?_
          exact ((hint_prod_yc i k).const_mul _).sub ((hint_prod_yc j k).const_mul _)
        rw [← integral_add (hint_mk A) (hint_mk B)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp_rw [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c A ↦ by
        ext i j
        simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          RingHom.id_apply]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring }
  have hrot_inj : Function.Injective rotOp := by
    rw [injective_iff_map_eq_zero]
    intro B hB
    let a0 : Fin d → ℝ := fun i ↦ -∑ j : Fin d, B.1 i j * xBar j
    have hmean0 (i : Fin d) :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (a0 i + ∑ j : Fin d, B.1 i j * x j) = 0 := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ a0 i + ∑ j : Fin d, B.1 i j * x j) =
          fun x ↦ ∑ j : Fin d, B.1 i j * (x j - xBar j) := by
        ext x; dsimp only [a0]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq, integral_finset_sum_aux Finset.univ _ fun j _ ↦ (hint_yc j).const_mul _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, integral_sub (hint_coord j) (integrableOn_const hb.measure_lt_top.ne),
        setIntegral_const, smul_eq_mul]
      dsimp only [xBar, volΩ]
      have hmul : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j := by
        rw [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
      rw [hmul, sub_self, mul_zero]
    have hmom0 (i j : Fin d) (_ : i < j) :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (x i * (a0 j + ∑ k : Fin d, B.1 j k * x k) -
           x j * (a0 i + ∑ k : Fin d, B.1 i k * x k)) = 0 := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
          x i * (a0 j + ∑ k : Fin d, B.1 j k * x k) -
          x j * (a0 i + ∑ k : Fin d, B.1 i k * x k)) =
          fun x ↦ ((x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
            (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))) +
            (xBar i * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
             xBar j * (∑ k : Fin d, B.1 i k * (x k - xBar k))) := by
        ext x; dsimp only [a0]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have hBij := congrArg (fun M : skewMatrixSubmodule d ↦ M.1 i j) hB
      simp only [rotOp, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Matrix.zero_apply,
        Matrix.of_apply] at hBij
      have hlin_zero (p : Fin d) :
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ∑ k : Fin d, B.1 p k * (x k - xBar k) = 0 := by
        have h1 := hmean0 p
        have heq' : (fun x : EuclideanSpace ℝ (Fin d) ↦ a0 p + ∑ k : Fin d, B.1 p k * x k) =
            fun x ↦ ∑ k : Fin d, B.1 p k * (x k - xBar k) := by
          ext x; dsimp only [a0]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
        rwa [heq'] at h1
      have hint_term1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
          (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
          (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
        have heq1 : (fun x : EuclideanSpace ℝ (Fin d) ↦
            (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
            (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))) =
            fun x ↦ ∑ k : Fin d, (B.1 j k * ((x i - xBar i) * (x k - xBar k)) -
              B.1 i k * ((x j - xBar j) * (x k - xBar k))) := by
          ext x
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [heq1]
        refine integrable_finset_sum_aux Finset.univ _ fun k _ ↦ ?_
        exact ((hint_prod_yc i k).const_mul _).sub ((hint_prod_yc j k).const_mul _)
      let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
        (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))
      let g2a : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        xBar i * (∑ k : Fin d, B.1 j k * (x k - xBar k))
      let g2b : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        xBar j * (∑ k : Fin d, B.1 i k * (x k - xBar k))
      have hint_g2a : IntegrableOn g2a (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        (integrable_finset_sum_aux Finset.univ _ fun k _ ↦ (hint_yc k).const_mul _).const_mul _
      have hint_g2b : IntegrableOn g2b (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        (integrable_finset_sum_aux Finset.univ _ fun k _ ↦ (hint_yc k).const_mul _).const_mul _
      rw [heq, integral_add (f := f1) (g := fun x ↦ g2a x - g2b x)
          hint_term1 (hint_g2a.sub hint_g2b),
        integral_sub (f := g2a) (g := g2b) hint_g2a hint_g2b]
      have hf1_0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f1 x = 0 := hBij
      have hg2a_0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g2a x = 0 := by
        dsimp only [g2a]; rw [integral_const_mul, hlin_zero j, mul_zero]
      have hg2b_0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g2b x = 0 := by
        dsimp only [g2b]; rw [integral_const_mul, hlin_zero i, mul_zero]
      rw [hf1_0, hg2a_0, hg2b_0]; ring
    obtain ⟨_, hB0⟩ := rigidMotion_eq_zero_of_moments_zero hb hne a0 B.1 B.2 hmean0 hmom0
    exact Subtype.ext hB0
  have hrot_surj : Function.Surjective rotOp :=
    (LinearMap.injective_iff_surjective (f := rotOp)).mp hrot_inj
  let targetMat : skewMatrixSubmodule d :=
    ⟨Matrix.of fun i j ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x),
     fun i j ↦ by
       simp only [Matrix.of_apply]
       have hneg : (fun x : EuclideanSpace ℝ (Fin d) ↦
           (x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x) =
           fun x ↦ -((x j - xBar j) * W1p.value (v i) x -
             (x i - xBar i) * W1p.value (v j) x) := by
         ext x; ring
       rw [hneg, integral_neg]⟩
  obtain ⟨B, hB_eq⟩ := hrot_surj targetMat
  let a : Fin d → ℝ := fun i ↦
    volΩ⁻¹ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (v i) x) -
      ∑ j : Fin d, B.1 i j * xBar j
  refine ⟨a, B.1, B.2, (mem_rigidBodyFreeSubmodule_iff hb _).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
        W1p.value ((v - rigidMotionH1Vec hb a B.1) i) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ W1p.value (v i) x - (a i + ∑ j : Fin d, B.1 i j * x j) := by
      have hv_sub : (v - rigidMotionH1Vec hb a B.1) i = v i - rigidMotionH1Vec hb a B.1 i := rfl
      have hval_sub : W1p.value (v i - rigidMotionH1Vec hb a B.1 i) =
          W1p.value (v i) - W1p.value (rigidMotionH1Vec hb a B.1 i) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      rw [hv_sub, hval_sub]
      filter_upwards [Lp.coeFn_sub (W1p.value (v i)) (W1p.value (rigidMotionH1Vec hb a B.1 i)),
        value_rigidMotionH1Vec_ae hb a B.1 i] with x hsub hx
      rw [hsub, Pi.sub_apply, hx]
    rw [integral_congr_ae hae]
    have hint_vi : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ W1p.value (v i) x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      (Lp.memLp (W1p.value (v i))).integrable one_le_two
    have hint_ri :
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ a i + ∑ j : Fin d, B.1 i j * x j)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      (integrableOn_const hb.measure_lt_top.ne).add
        (integrable_finset_sum_aux Finset.univ _ fun j _ ↦ (hint_coord j).const_mul _)
    rw [integral_sub (f := fun x ↦ W1p.value (v i) x)
        (g := fun x ↦ a i + ∑ j : Fin d, B.1 i j * x j) hint_vi hint_ri,
      integral_add (f := fun _ ↦ a i) (g := fun x ↦ ∑ j : Fin d, B.1 i j * x j)
        (integrableOn_const hb.measure_lt_top.ne)
        (integrable_finset_sum_aux Finset.univ _ fun j _ ↦ (hint_coord j).const_mul _),
      setIntegral_const, smul_eq_mul,
      integral_finset_sum_aux Finset.univ _ fun j _ ↦ (hint_coord j).const_mul _]
    simp_rw [integral_const_mul]
    dsimp only [a, xBar, volΩ]
    have hmul : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (v i) x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (v i) x := by
      rw [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
    have hsum_eq : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        (∑ j : Fin d, B.1 i j *
          ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j)) =
        ∑ j : Fin d, B.1 i j * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
            (B.1 i j * ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j))
          = B.1 i j * ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
              (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹) *
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j) := by ring
        _ = B.1 i j * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j := by
            rw [mul_inv_cancel₀ hvol_pos.ne', one_mul]
    nlinarith
  · intro i j _
    let vBar : Fin d → ℝ := fun p ↦
      volΩ⁻¹ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (v p) x
    have ha_shift (p : Fin d) : a p + ∑ k : Fin d, B.1 p k * xBar k = vBar p := by
      dsimp only [a, vBar]; ring
    have hyc_zero (p : Fin d) :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (x p - xBar p) = 0 := by
      rw [integral_sub (hint_coord p) (integrableOn_const hb.measure_lt_top.ne),
        setIntegral_const, smul_eq_mul]
      dsimp only [xBar, volΩ]
      have hmul : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x p) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x p := by
        rw [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
      rw [hmul, sub_self]
    have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
        x i * W1p.value ((v - rigidMotionH1Vec hb a B.1) j) x -
        x j * W1p.value ((v - rigidMotionH1Vec hb a B.1) i) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (((x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x) -
          ((x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
           (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k)))) +
          ((xBar i * (W1p.value (v j) x - (a j + ∑ k : Fin d, B.1 j k * x k)) -
            xBar j * (W1p.value (v i) x - (a i + ∑ k : Fin d, B.1 i k * x k))) +
           (vBar i * (x j - xBar j) - vBar j * (x i - xBar i))) := by
      have hvj : (v - rigidMotionH1Vec hb a B.1) j = v j - rigidMotionH1Vec hb a B.1 j := rfl
      have hvi : (v - rigidMotionH1Vec hb a B.1) i = v i - rigidMotionH1Vec hb a B.1 i := rfl
      have hvalj : W1p.value (v j - rigidMotionH1Vec hb a B.1 j) =
          W1p.value (v j) - W1p.value (rigidMotionH1Vec hb a B.1 j) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      have hvali : W1p.value (v i - rigidMotionH1Vec hb a B.1 i) =
          W1p.value (v i) - W1p.value (rigidMotionH1Vec hb a B.1 i) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      rw [hvj, hvi, hvalj, hvali]
      filter_upwards [Lp.coeFn_sub (W1p.value (v j)) (W1p.value (rigidMotionH1Vec hb a B.1 j)),
        Lp.coeFn_sub (W1p.value (v i)) (W1p.value (rigidMotionH1Vec hb a B.1 i)),
        value_rigidMotionH1Vec_ae hb a B.1 j,
        value_rigidMotionH1Vec_ae hb a B.1 i] with x hsubj hsubi h1 h2
      rw [hsubj, hsubi, Pi.sub_apply, Pi.sub_apply, h1, h2]
      have hsum_j : ∑ k : Fin d, B.1 j k * (x k - xBar k) =
          (∑ k : Fin d, B.1 j k * x k) - ∑ k : Fin d, B.1 j k * xBar k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsum_i : ∑ k : Fin d, B.1 i k * (x k - xBar k) =
          (∑ k : Fin d, B.1 i k * x k) - ∑ k : Fin d, B.1 i k * xBar k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      let sxj : ℝ := ∑ k : Fin d, B.1 j k * x k
      let sxi : ℝ := ∑ k : Fin d, B.1 i k * x k
      let sbj : ℝ := ∑ k : Fin d, B.1 j k * xBar k
      let sbi : ℝ := ∑ k : Fin d, B.1 i k * xBar k
      change x i * (W1p.value (v j) x - (a j + sxj)) - x j * (W1p.value (v i) x - (a i + sxi)) =
        (((x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x) -
          ((x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
           (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k)))) +
          ((xBar i * (W1p.value (v j) x - (a j + sxj)) -
            xBar j * (W1p.value (v i) x - (a i + sxi))) +
           (vBar i * (x j - xBar j) - vBar j * (x i - xBar i)))
      rw [hsum_j, hsum_i, ← ha_shift i, ← ha_shift j]
      change x i * (W1p.value (v j) x - (a j + sxj)) - x j * (W1p.value (v i) x - (a i + sxi)) =
        (((x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x) -
          ((x i - xBar i) * (sxj - sbj) - (x j - xBar j) * (sxi - sbi))) +
          ((xBar i * (W1p.value (v j) x - (a j + sxj)) -
            xBar j * (W1p.value (v i) x - (a i + sxi))) +
           ((a i + sbi) * (x j - xBar j) - (a j + sbj) * (x i - xBar i)))
      ring
    rw [integral_congr_ae hae]
    have hint_v_mom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        (x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
      have hy_lp (p : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x p - xBar p) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
        refine MemLp.mono' (memLp_const (max R 0 + |xBar p|))
          (hint_yc p).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have h1 := hR hx; rw [mem_closedBall_zero_iff] at h1
        have hxp : |x p| ≤ max R 0 := (PiLp.norm_apply_le x p).trans (h1.trans (le_max_left R 0))
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add_left hxp _)
      exact ((hy_lp i).integrable_mul (Lp.memLp (W1p.value (v j)))).sub
        ((hy_lp j).integrable_mul (Lp.memLp (W1p.value (v i))))
    have hint_B_mom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
        (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
          (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))) =
          fun x ↦ ∑ k : Fin d, (B.1 j k * ((x i - xBar i) * (x k - xBar k)) -
            B.1 i k * ((x j - xBar j) * (x k - xBar k))) := by
        ext x
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [heq]
      refine integrable_finset_sum_aux Finset.univ _ fun k _ ↦ ?_
      exact ((hint_prod_yc i k).const_mul _).sub ((hint_prod_yc j k).const_mul _)
    have hint_res (p : Fin d) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        W1p.value (v p) x - (a p + ∑ k : Fin d, B.1 p k * x k))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      ((Lp.memLp (W1p.value (v p))).integrable one_le_two).sub
        ((integrableOn_const hb.measure_lt_top.ne).add
          (integrable_finset_sum_aux Finset.univ _ fun k _ ↦ (hint_coord k).const_mul _))
    have hres_zero (p : Fin d) :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (W1p.value (v p) x - (a p + ∑ k : Fin d, B.1 p k * x k)) = 0 := by
      rw [integral_sub (f := fun x ↦ W1p.value (v p) x)
          (g := fun x ↦ a p + ∑ k : Fin d, B.1 p k * x k)
          ((Lp.memLp (W1p.value (v p))).integrable one_le_two)
          ((integrableOn_const hb.measure_lt_top.ne).add
            (integrable_finset_sum_aux Finset.univ _ fun k _ ↦ (hint_coord k).const_mul _)),
        integral_add (f := fun _ ↦ a p) (g := fun x ↦ ∑ k : Fin d, B.1 p k * x k)
          (integrableOn_const hb.measure_lt_top.ne)
          (integrable_finset_sum_aux Finset.univ _ fun k _ ↦ (hint_coord k).const_mul _),
        setIntegral_const, smul_eq_mul,
        integral_finset_sum_aux Finset.univ _ fun k _ ↦ (hint_coord k).const_mul _]
      simp_rw [integral_const_mul]
      dsimp only [a, xBar, volΩ]
      have hmul : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (v p) x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (v p) x := by
        rw [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
      have hsum_eq : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          (∑ k : Fin d, B.1 p k *
            ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x k)) =
          ∑ k : Fin d, B.1 p k * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
              (B.1 p k * ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x k))
            = B.1 p k * ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
                (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹) *
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x k) := by ring
          _ = B.1 p k * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x k := by
              rw [mul_inv_cancel₀ hvol_pos.ne', one_mul]
      nlinarith
    have hBij := congrArg (fun M : skewMatrixSubmodule d ↦ M.1 i j) hB_eq
    simp only [rotOp, targetMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at hBij
    let t_v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (x i - xBar i) * W1p.value (v j) x - (x j - xBar j) * W1p.value (v i) x
    let t_B : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (x i - xBar i) * (∑ k : Fin d, B.1 j k * (x k - xBar k)) -
      (x j - xBar j) * (∑ k : Fin d, B.1 i k * (x k - xBar k))
    let r_j : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      xBar i * (W1p.value (v j) x - (a j + ∑ k : Fin d, B.1 j k * x k))
    let r_i : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      xBar j * (W1p.value (v i) x - (a i + ∑ k : Fin d, B.1 i k * x k))
    let c_j : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ vBar i * (x j - xBar j)
    let c_i : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ vBar j * (x i - xBar i)
    have hint_c : IntegrableOn (fun x ↦ c_j x - c_i x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      ((hint_yc j).const_mul _).sub ((hint_yc i).const_mul _)
    rw [integral_add (f := fun x ↦ t_v x - t_B x)
          (g := fun x ↦ (r_j x - r_i x) + (c_j x - c_i x))
          (hint_v_mom.sub hint_B_mom)
          ((((hint_res j).const_mul _).sub ((hint_res i).const_mul _)).add hint_c),
      integral_sub (f := t_v) (g := t_B) hint_v_mom hint_B_mom,
      integral_add (f := fun x ↦ r_j x - r_i x) (g := fun x ↦ c_j x - c_i x)
        (((hint_res j).const_mul _).sub ((hint_res i).const_mul _)) hint_c,
      integral_sub (f := r_j) (g := r_i)
        ((hint_res j).const_mul _) ((hint_res i).const_mul _),
      integral_sub (f := c_j) (g := c_i)
        ((hint_yc j).const_mul _) ((hint_yc i).const_mul _)]
    have htvB : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), t_B x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), t_v x := hBij
    have hrj : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), r_j x = 0 := by
      dsimp only [r_j]; rw [integral_const_mul, hres_zero j, mul_zero]
    have hri : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), r_i x = 0 := by
      dsimp only [r_i]; rw [integral_const_mul, hres_zero i, mul_zero]
    have hcj : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), c_j x = 0 := by
      dsimp only [c_j]; rw [integral_const_mul, hyc_zero j, mul_zero]
    have hci : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), c_i x = 0 := by
      dsimp only [c_i]; rw [integral_const_mul, hyc_zero i, mul_zero]
    rw [htvB, hrj, hri, hcj, hci]; ring

end CoercivityAndProjection

end Papers.arxiv_2505_00834
