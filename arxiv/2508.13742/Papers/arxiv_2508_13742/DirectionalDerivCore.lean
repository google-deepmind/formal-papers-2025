/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.BoundaryBehavior
public import Papers.arxiv_2508_13742.OperatorFunction

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.AbsMax

/-!
# Slope Functions, Directional Derivatives, and Bidisc Examples

Formalizes the core Section 9 directional-derivative and slope-function engine (`DirDerivs.tex`),
Remark 9.2, the compiled-source unimodular-constant counterexample
(`φ ≡ 1`), and
the bidisc `B`-point and `C`-point examples (`intro.tex:80-86`, `singularitiesSAd.tex:49-64`) of
Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler class of the
polydisc* (`arXiv:2508.13742v2`), under standard Lean axioms:

* **Part A (Slope function & directional derivatives)**: `slopeFn`, `hasFDerivAt_slopeFn`,
  `fderiv_slopeFn_apply`, `differentiableOn_slopeFn`, `slopeFn_self`, `re_neg_slopeFn_nonneg`,
  `re_neg_slopeFn_pos`, `isNTApproach_segment_of_mem_posHalfSpace`,
  `HasNTLimit.tendsto_sub_smul_of_mem_posHalfSpace`, `generalizedModel_boundary_eq`,
  `directionalDeriv_of_desingularizedModel`, `directionalderivtheorem_strict_re_counterexample`,
  `isCarapoint_of_exists_slopeFn`, `juliaLiminf_eq_of_exists_slopeFn`.
* **Part B (Bidisc `B`-point and `C`-point examples)**: `HasAngularGradient.hasNTLimit`,
  `HasAngularGradient.hasDirDeriv_of_mem_posHalfSpace`, `amyBPointFn`, `introBidiscFn`,
  `isSchurOn_amyBPointFn`, `isSchurAgler_amyBPointFn`, `isBPoint_amyBPointFn_one`,
  `hasNTLimit_amyBPointFn_one`, `not_continuousAt_amyBPointFn_one`, `hasDirDeriv_amyBPointFn_one`,
  `isDirectionallyDifferentiableAt_amyBPointFn_one`, `isSchurOn_introBidiscFn`,
  `isSchurAgler_introBidiscFn`, `isCarapoint_introBidiscFn_one`,
  `not_hasAngularGradient_introBidiscFn_one`, `amyCPointFn`, `isSchurOn_amyCPointFn`,
  `isSchurAgler_amyCPointFn`, `isCPointOfFun_amyCPointFn_one`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u v

/-! ### Part A: Slope Function and Directional Derivatives -/

section SlopeFunction

variable {d : ℕ} {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The **slope function** `h(z) = -⟨((1 / (τ̄ z))_Y)⁻¹ u(τ), u(τ)⟩_M` associated with a positive
partition `Y`, boundary point `τ`, and boundary model vector `uτ` (`DirDerivs.tex:32`). -/
def slopeFn (Y : Fin d → (M →L[ℂ] M)) (τ : Fin d → ℂ) (uτ : M) (z : Fin d → ℂ) : ℂ :=
  -⟪uτ, Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)) uτ⟫_ℂ

/-- Definitional formula for `slopeFn`. -/
theorem slopeFn_def (Y : Fin d → (M →L[ℂ] M)) (τ : Fin d → ℂ) (uτ : M) :
    slopeFn Y τ uτ =
      fun z ↦ -⟪uτ, Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)) uτ⟫_ℂ := by
  unfold slopeFn; rfl

/-- Pointwise evaluation of `slopeFn`. -/
@[simp] theorem slopeFn_apply (Y : Fin d → (M →L[ℂ] M)) (τ : Fin d → ℂ) (uτ : M) (z : Fin d → ℂ) :
    slopeFn Y τ uτ z =
      -⟪uτ, Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)) uτ⟫_ℂ :=
  congrFun (slopeFn_def Y τ uτ) z

private lemma star_mul_mem_rightHalfPolydisc {τ z : Fin d → ℂ} (hz : z ∈ posHalfSpace τ) :
    (fun j ↦ star (τ j) * z j) ∈ rightHalfPolydisc d :=
  mem_rightHalfPolydisc.mpr fun j ↦ by simpa [mul_comm] using mem_posHalfSpace.mp hz j

private lemma star_mul_self_eq_one_of_torus {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (j : Fin d) : star (τ j) * τ j = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, mem_distinguishedTorus.mp hτ j]; norm_num

private lemma star_mul_self_eq_one_of_norm {ω : ℂ} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hω]; norm_num

private lemma mul_star_self_eq_one_of_norm {ω : ℂ} (hω : ‖ω‖ = 1) : ω * star ω = 1 := by
  rw [mul_comm]; exact star_mul_self_eq_one_of_norm hω

/-- Evaluating `slopeFn Y τ uτ` at `τ ∈ 𝕋^d` yields `-‖uτ‖²` (`DirDerivs.tex:107-112`). -/
theorem slopeFn_self {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (uτ : M) :
    slopeFn Y τ uτ τ = -((‖uτ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : aglerTupleOp Y (fun j ↦ (star (τ j) * τ j)⁻¹) = 1 := by
    rw [aglerTupleOp_def]
    simp_rw [star_mul_self_eq_one_of_torus hτ, inv_one, one_smul]
    exact (isPositivePartition_iff.mp hY).2.2
  rw [slopeFn_apply, h1, Ring.inverse_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

variable [CompleteSpace M]

/-- Explicit Fréchet derivative of `slopeFn Y τ uτ` on `posHalfSpace τ`
(`DirDerivs.tex:97-102`). -/
theorem hasFDerivAt_slopeFn {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (uτ : M) (hz : z ∈ posHalfSpace τ) :
    HasFDerivAt (slopeFn Y τ uτ)
      ((-((innerSL ℂ uτ).comp (ContinuousLinearMap.apply ℂ M uτ))).comp
        (sandwichTupleCLM Y
          (Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)))
          (fun j ↦ (star (τ j) * z j ^ 2)⁻¹))) z := by
  let Lτ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦ star (τ j) * w j
      map_add' := fun u v ↦ funext fun j ↦ mul_add _ _ _
      map_smul' := fun c u ↦ funext fun j ↦ by simp [mul_left_comm] }
  let Φ : (M →L[ℂ] M) →L[ℂ] ℂ := -((innerSL ℂ uτ).comp (ContinuousLinearMap.apply ℂ M uτ))
  have hinv := hasFDerivAt_inv_aglerTupleOp_inv hY (star_mul_mem_rightHalfPolydisc hz)
  have hcomp := (Φ.hasFDerivAt.comp (Lτ z) hinv).comp z Lτ.hasFDerivAt
  have hfun : ((⇑Φ ∘ (fun w ↦ Ring.inverse (aglerTupleOp Y (fun j ↦ (w j)⁻¹)))) ∘ ⇑Lτ) =
      slopeFn Y τ uτ := funext fun w ↦ by simp [Φ, Lτ, slopeFn_apply]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext x
  simp only [Φ, comp_apply, neg_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    sandwichTupleCLM_apply]
  congr 2; congr 1
  simp only [aglerTupleOp_apply, Lτ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : star (τ j) ≠ 0 := fun h0 ↦ by have := mem_posHalfSpace.mp hz j; simp [h0] at this
  congr 1; field_simp [hne]

/-- Pointwise Fréchet derivative formula for `slopeFn Y τ uτ` (`DirDerivs.tex:102`). -/
theorem fderiv_slopeFn_apply {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (uτ : M) (hz : z ∈ posHalfSpace τ) (x : Fin d → ℂ) :
    fderiv ℂ (slopeFn Y τ uτ) z x =
      -⟪uτ, Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹))
        (aglerTupleOp Y (fun j ↦ x j / (star (τ j) * z j ^ 2))
          (Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)) uτ))⟫_ℂ := by
  rw [(hasFDerivAt_slopeFn hY uτ hz).fderiv]
  simp only [comp_apply, neg_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    sandwichTupleCLM_apply]
  congr 2; congr 1
  simp [aglerTupleOp_apply, div_eq_mul_inv, mul_comm]

/-- `slopeFn Y τ uτ` is complex differentiable on `posHalfSpace τ` (`DirDerivs.tex:97-102`). -/
theorem differentiableOn_slopeFn {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    (τ : Fin d → ℂ) (uτ : M) :
    DifferentiableOn ℂ (slopeFn Y τ uτ) (posHalfSpace τ) :=
  fun _ hz ↦ (hasFDerivAt_slopeFn hY uτ hz).differentiableAt.differentiableWithinAt

private lemma inv_star_mul_re_pos {τ z : Fin d → ℂ} (hz : z ∈ posHalfSpace τ) (j : Fin d) :
    0 < ((star (τ j) * z j)⁻¹).re := by
  rw [Complex.inv_re]
  have hre : 0 < (star (τ j) * z j).re := by simpa [mul_comm] using mem_posHalfSpace.mp hz j
  have hne : star (τ j) * z j ≠ 0 := fun h0 ↦ by rw [h0] at hre; simp at hre
  exact div_pos hre (Complex.normSq_pos.mpr hne)

/-- Nonnegativity `0 ≤ (-slopeFn Y τ uτ z).re` for all `z ∈ posHalfSpace τ`. -/
theorem re_neg_slopeFn_nonneg {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (uτ : M) (hz : z ∈ posHalfSpace τ) :
    0 ≤ (-slopeFn Y τ uτ z).re := by
  set A := aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)
  set w := Ring.inverse A uτ
  have hA : IsUnit A :=
    hY.isUnit_aglerTupleOp_inv_of_mem_rightHalfPolydisc (star_mul_mem_rightHalfPolydisc hz)
  have hAw : A w = uτ := by simpa [w] using congrArg (· uτ) (Ring.mul_inverse_cancel A hA)
  have heq : (-slopeFn Y τ uτ z).re = (⟪w, A w⟫_ℂ).re := by
    rw [slopeFn_apply, neg_neg]; change (⟪uτ, w⟫_ℂ).re = (⟪w, A w⟫_ℂ).re
    rw [← hAw, ← inner_conj_symm, Complex.conj_re]
  rw [heq]
  simpa [A] using hY.le_re_inner_aglerTupleOp (w := fun j ↦ (star (τ j) * z j)⁻¹) (c := 0)
    (fun j ↦ (inv_star_mul_re_pos hz j).le) w

/-- Strict positivity `0 < (-slopeFn Y τ uτ z).re` for all `z ∈ posHalfSpace τ` whenever
`uτ ≠ 0` (`DirDerivs.tex:155-178`). -/
theorem re_neg_slopeFn_pos {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} {uτ : M} (huτ : uτ ≠ 0) (hz : z ∈ posHalfSpace τ) :
    0 < (-slopeFn Y τ uτ z).re := by
  have hd : 0 < d := by
    by_contra hd0
    have hd' : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd'
    have h10 : (1 : M →L[ℂ] M) = 0 := by simpa using (isPositivePartition_iff.mp hY).2.2.symm
    exact huτ (by simpa using congrArg (· uτ) h10)
  set A := aglerTupleOp Y (fun j ↦ (star (τ j) * z j)⁻¹)
  set w := Ring.inverse A uτ
  have hA : IsUnit A :=
    hY.isUnit_aglerTupleOp_inv_of_mem_rightHalfPolydisc (star_mul_mem_rightHalfPolydisc hz)
  have hAw : A w = uτ := by simpa [w] using congrArg (· uτ) (Ring.mul_inverse_cancel A hA)
  have hw0 : w ≠ 0 := fun h0 ↦ huτ (by rw [← hAw, h0, map_zero])
  have heq : (-slopeFn Y τ uτ z).re = (⟪w, A w⟫_ℂ).re := by
    rw [slopeFn_apply, neg_neg]; change (⟪uτ, w⟫_ℂ).re = (⟪w, A w⟫_ℂ).re
    rw [← hAw, ← inner_conj_symm, Complex.conj_re]
  rw [heq]
  let c : ℝ := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ ((star (τ j) * z j)⁻¹).re)
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun j _ ↦ inv_star_mul_re_pos hz j
  have hcoer := hY.le_re_inner_aglerTupleOp (w := fun j ↦ (star (τ j) * z j)⁻¹) (c := c)
    (fun j ↦ Finset.inf'_le (fun i ↦ ((star (τ i) * z i)⁻¹).re) (Finset.mem_univ j)) w
  exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hw0))).trans_le hcoer

end SlopeFunction

/-! ### Non-Tangential Segments and Directional Derivatives from Desingularized Models -/

section DirectionalDerivFromModel

variable {d : ℕ}

private lemma norm_sq_sub_ofReal_mul {τ δ : ℂ} (hτ : ‖τ‖ = 1) (t : ℝ) :
    ‖τ - (t : ℂ) * δ‖ ^ 2 = 1 - 2 * t * (δ * star τ).re + t ^ 2 * ‖δ‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hτ, one_pow,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
  have hre : (τ * starRingEnd ℂ ((t : ℂ) * δ)).re = t * (δ * star τ).re := by
    rw [map_mul, Complex.conj_ofReal,
      show τ * ((t : ℂ) * starRingEnd ℂ δ) = (t : ℂ) * starRingEnd ℂ (δ * star τ) by
        simp [RCLike.star_def]; ring,
      Complex.re_ofReal_mul, Complex.conj_re]
  rw [hre]; ring

/-- For `τ ∈ 𝕋^d` and `δ ∈ posHalfSpace τ`, there exists `t₀ > 0` such that the inward segment
`{τ - t • δ | t ∈ (0, t₀)}` approaches `τ` non-tangentially. -/
theorem isNTApproach_segment_of_mem_posHalfSpace {τ δ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hδ : δ ∈ posHalfSpace τ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      IsNTApproach ((fun t : ℝ ↦ τ - (t : ℂ) • δ) '' Set.Ioo (0 : ℝ) t₀) τ := by
  have hlim : Tendsto (fun t : ℝ ↦ τ - (t : ℂ) • δ) (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
    simpa using tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).smul_const δ)
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, isNTApproach_iff.mpr
      ⟨fun _ _ ↦ mem_polydisc.mpr fun j ↦ Fin.elim0 j,
        mem_closure_of_tendsto hlim
          (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact ⟨t, ht, rfl⟩),
        1, zero_lt_one, fun z _ ↦ by
          have hz : z = τ := funext fun j ↦ Fin.elim0 j
          have h0 : ‖τ‖ = 0 := by rw [Pi.norm_def]; simp
          rw [hz, sub_self, norm_zero, h0]; norm_num⟩⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let m : ℝ := Finset.univ.inf' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j ↦ (δ j * star (τ j)).re)
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun j _ ↦ mem_posHalfSpace.mp hδ j
  let K : ℝ := ‖δ‖ ^ 2 + 1
  have hK : 0 < K := by positivity
  let t₀ : ℝ := min (1 / m) (m / K)
  have ht₀ : 0 < t₀ := lt_min (one_div_pos.mpr hm) (div_pos hm hK)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      τ - (t : ℂ) • δ ∈ polydisc d ∧ t * m / 2 ≤ 1 - ‖τ - (t : ℂ) • δ‖ := fun t ⟨ht0, htt0⟩ ↦ by
    have htm1 : t * m < 1 := (lt_div_iff₀ hm).mp (htt0.trans_le (min_le_left _ _))
    have htK : t * K < m := (lt_div_iff₀ hK).mp (htt0.trans_le (min_le_right _ _))
    have hpos : 0 ≤ 1 - t * m / 2 := by linarith
    have hcoord : ∀ j : Fin d, ‖(τ - (t : ℂ) • δ) j‖ ≤ 1 - t * m / 2 := fun j ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) hpos).mp ?_
      change ‖τ j - (t : ℂ) * δ j‖ ^ 2 ≤ (1 - t * m / 2) ^ 2
      rw [norm_sq_sub_ofReal_mul (mem_distinguishedTorus.mp hτ j) t]
      have hmj : m ≤ (δ j * star (τ j)).re :=
        Finset.inf'_le (fun i ↦ (δ i * star (τ i)).re) (Finset.mem_univ j)
      have hδj : ‖δ j‖ ^ 2 ≤ K := by
        have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm δ j)
        linarith
      have h1 : t * ‖δ j‖ ^ 2 ≤ t * K := mul_le_mul_of_nonneg_left hδj ht0.le
      nlinarith [sq_nonneg (t * m / 2)]
    have hnorm : ‖τ - (t : ℂ) • δ‖ ≤ 1 - t * m / 2 :=
      (pi_norm_le_iff_of_nonneg hpos).mpr hcoord
    exact ⟨mem_polydisc.mpr fun j ↦ (hcoord j).trans_lt (by nlinarith), by linarith⟩
  refine ⟨t₀, ht₀, isNTApproach_iff.mpr ⟨fun _ ⟨t, ht, h⟩ ↦ h ▸ (hbound t ht).1,
    mem_closure_of_tendsto hlim
      (by filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht; exact ⟨t, ht, rfl⟩),
    2 * (‖δ‖ + 1) / m, by positivity, fun _ ⟨t, ht, h⟩ ↦ ?_⟩⟩
  rw [← h, sub_sub_cancel_left, norm_neg, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht.1.le]
  have hmul : t * ‖δ‖ ≤ (2 * (‖δ‖ + 1) / m) * (t * m / 2) := by
    rw [show (2 * (‖δ‖ + 1) / m) * (t * m / 2) = t * (‖δ‖ + 1) by field_simp [hm.ne']]
    nlinarith [ht.1]
  exact hmul.trans (mul_le_mul_of_nonneg_left (hbound t ht).2 (by positivity))

/-- A function with non-tangential limit `L` at `τ ∈ 𝕋^d` converges to `L` along every inward
ray `t ↦ τ - t • δ` (`δ ∈ posHalfSpace τ`) as `t → 0⁺`. -/
theorem HasNTLimit.tendsto_sub_smul_of_mem_posHalfSpace {E : Type*} [TopologicalSpace E]
    {f : (Fin d → ℂ) → E} {τ δ : Fin d → ℂ} {L : E} (hf : HasNTLimit f τ L)
    (hτ : τ ∈ distinguishedTorus d) (hδ : δ ∈ posHalfSpace τ) :
    Tendsto (fun t : ℝ ↦ f (τ - (t : ℂ) • δ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨t₀, ht₀, hS⟩ := isNTApproach_segment_of_mem_posHalfSpace hτ hδ
  refine (hasNTLimit_iff.mp hf _ hS).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).smul_const δ)
  · filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht; exact ⟨t, ht, rfl⟩

private lemma HasNTLimit.tendsto_radial {E : Type*} [TopologicalSpace E]
    {f : (Fin d → ℂ) → E} {τ : Fin d → ℂ} {L : E} (hf : HasNTLimit f τ L)
    (hτ : τ ∈ polydiscBoundary d) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) • τ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  refine (hasNTLimit_iff.mp hf _ (isNTApproach_radial hτ)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const τ
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact ⟨r, hr, rfl⟩

/-- Boundary limit model identity `1 - ω̄ φ(z) = ⟨u(τ), (1 - I(z)) u(z)⟩` (`DirDerivs.tex:58`,
eq. `\label{generalizedmodelslopes}`). -/
theorem generalizedModel_boundary_eq {φ : (Fin d → ℂ) → ℂ} {M : Type v}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (gm : GeneralizedModel φ M) {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hτb : τ ∈ polydiscBoundary d)
    (hI : ∀ z ∈ polydisc d, gm.I z = desingInnerOp Y τ z)
    {uτ : M} (huτ : HasNTLimit gm.u τ uτ) {ω : ℂ} (hω : HasNTLimit φ τ ω)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    1 - star ω * φ z = ⟪uτ, (1 - gm.I z) (gm.u z)⟫_ℂ := by
  have hlhs : Tendsto (fun r : ℝ ↦ 1 - star (φ ((r : ℂ) • τ)) * φ z) (𝓝[<] (1 : ℝ))
      (𝓝 (1 - star ω * φ z)) :=
    tendsto_const_nhds.sub ((hω.tendsto_radial hτb).star.mul_const (φ z))
  have hvec : Tendsto (fun r : ℝ ↦ gm.u z - (r : ℂ) • gm.I z (gm.u z)) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 - gm.I z) (gm.u z))) := by
    rw [show (1 - gm.I z) (gm.u z) = gm.u z - ((1 : ℝ) : ℂ) • gm.I z (gm.u z) by simp]
    exact tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const _)
  have hrhs : Tendsto (fun r : ℝ ↦ ⟪gm.u ((r : ℂ) • τ), gm.u z - (r : ℂ) • gm.I z (gm.u z)⟫_ℂ)
      (𝓝[<] (1 : ℝ)) (𝓝 ⟪uτ, (1 - gm.I z) (gm.u z)⟫_ℂ) :=
    (huτ.tendsto_radial hτb).inner (𝕜 := ℂ) hvec
  have heq : (fun r : ℝ ↦ 1 - star (φ ((r : ℂ) • τ)) * φ z) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ ⟪gm.u ((r : ℂ) • τ), gm.u z - (r : ℂ) • gm.I z (gm.u z)⟫_ℂ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_pol := smul_mem_polydisc_of_mem_polydiscBoundary hτb hr.1.le hr.2
    rw [gm.model_eq _ hr_pol z hz, hI _ hr_pol, desingInnerOp_smul_self hY hτ (ne_of_lt hr.2)]
    congr 1
    have hadj1 : ContinuousLinearMap.adjoint (1 : M →L[ℂ] M) = 1 := ContinuousLinearMap.adjoint_id
    rw [sub_apply, one_apply_eq_self, comp_apply, ContinuousLinearMap.adjoint.map_smulₛₗ,
      hadj1, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      smul_apply, one_apply_eq_self]
  exact tendsto_nhds_unique hlhs (hrhs.congr' heq.symm)

private lemma desingInnerOp_sub_one_on_ray {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ δ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hδ : δ ∈ posHalfSpace τ) {t : ℝ}
    (ht : 0 < t) :
    desingInnerOp Y τ (τ - (t : ℂ) • δ) - 1 =
      -(t : ℂ) • Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * δ j)⁻¹)) := by
  set A := aglerTupleOp Y (fun j ↦ (star (τ j) * δ j)⁻¹)
  have hA : IsUnit A :=
    hY.isUnit_aglerTupleOp_inv_of_mem_rightHalfPolydisc (star_mul_mem_rightHalfPolydisc hδ)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hW : aglerTupleOp Y (fun j ↦ (1 - star (τ j) * (τ - (t : ℂ) • δ) j)⁻¹) =
      (t : ℂ)⁻¹ • A := by
    have hcoeff : ∀ j : Fin d,
        (1 - star (τ j) * (τ - (t : ℂ) • δ) j)⁻¹ = (t : ℂ)⁻¹ * (star (τ j) * δ j)⁻¹ := fun j ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        star_mul_self_eq_one_of_torus hτ j, sub_sub_cancel, mul_left_comm, mul_inv]
    simp_rw [aglerTupleOp_def, hcoeff, ← smul_smul, ← Finset.smul_sum]; rfl
  let u : (M →L[ℂ] M)ˣ :=
    { val := (t : ℂ)⁻¹ • A
      inv := (t : ℂ) • Ring.inverse A
      val_inv := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ htc, one_smul, Ring.mul_inverse_cancel A hA]
      inv_val := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ htc, one_smul, Ring.inverse_mul_cancel A hA] }
  rw [desingInnerOp_def, sub_sub_cancel_left, hW, show (t : ℂ)⁻¹ • A = ↑u from rfl,
    Ring.inverse_unit]
  simp [u]

/-- **Section 9 core theorem (`\label{directionalderivtheorem}`, given a desingularized model).**
If `φ ∈ SA_d`, `τ ∈ 𝕋^d` is a carapoint of `φ`, and `(M, u, I)` is a generalized model of `φ` with
`I = desingInnerOp Y τ`, `HasNTLimit gm.u τ uτ`, and `HasNTLimit φ τ ω` (`‖ω‖ = 1`), then the slope
function `h = slopeFn Y τ uτ` satisfies analyticity on `posHalfSpace τ`, `0 ≤ (-h z).re` (and
strict positivity iff `φ` is non-constant on `polydisc d`, equivalently `uτ ≠ 0`),
`h τ = -juliaLiminf φ τ`, and `HasDirDeriv φ τ (-δ) ω (ω * h δ)` for all `δ ∈ posHalfSpace τ`. -/
theorem directionalDeriv_of_desingularizedModel {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hcara : IsCarapoint φ τ)
    {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (gm : GeneralizedModel φ M) {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    (hI : ∀ z ∈ polydisc d, gm.I z = desingInnerOp Y τ z)
    {uτ : M} (huτ : HasNTLimit gm.u τ uτ) {ω : ℂ} (hω1 : ‖ω‖ = 1) (hω : HasNTLimit φ τ ω) :
    DifferentiableOn ℂ (slopeFn Y τ uτ) (posHalfSpace τ) ∧
    (∀ z ∈ posHalfSpace τ, 0 ≤ (-slopeFn Y τ uτ z).re) ∧
    ((¬ ∃ c : ℂ, ∀ z ∈ polydisc d, φ z = c) ↔ uτ ≠ 0) ∧
    (uτ ≠ 0 → ∀ z ∈ posHalfSpace τ, 0 < (-slopeFn Y τ uτ z).re) ∧
    (((‖uτ‖ ^ 2 : ℝ) : EReal) = juliaLiminf φ τ) ∧
    slopeFn Y τ uτ τ = -((juliaLiminf φ τ).toReal : ℂ) ∧
    (∀ δ ∈ posHalfSpace τ, HasDirDeriv φ τ (-δ) ω (ω * slopeFn Y τ uτ δ)) ∧
    IsDirectionallyDifferentiableAt φ τ ω := by
  have hτb : τ ∈ polydiscBoundary d := (isCarapoint_iff.mp hcara).2.1
  have hnorm_eq : ((‖uτ‖ ^ 2 : ℝ) : EReal) = juliaLiminf φ τ := by
    obtain ⟨α, _, _, hα, _, _, _⟩ := hcara.exists_seq_tendsto_juliaLiminf
    have hrad_α := tendsto_radial_quotient_eq_juliaLiminf hφ (isCarapoint_iff_isBPoint.mp hcara) hα
    have hφ_rad : Tendsto (fun r : ℝ ↦ ‖φ ((r : ℂ) • τ)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa [hω1] using (hω.tendsto_radial hτb).norm
    have hu_rad : Tendsto (fun r : ℝ ↦ ‖gm.u ((r : ℂ) • τ)‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (‖uτ‖ ^ 2)) :=
      ((huτ.tendsto_radial hτb).norm).pow 2
    have hfac : Tendsto (fun r : ℝ ↦ (1 + r) / (1 + ‖φ ((r : ℂ) • τ)‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hnum : Tendsto (fun r : ℝ ↦ (1 : ℝ) + r) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hden : Tendsto (fun r : ℝ ↦ (1 : ℝ) + ‖φ ((r : ℂ) • τ)‖) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
        tendsto_const_nhds.add hφ_rad
      simpa [Pi.div_def, div_self (by norm_num : (1 : ℝ) + 1 ≠ 0)] using
        hnum.div hden (by norm_num : (1 : ℝ) + 1 ≠ 0)
    have hrad_u : Tendsto (fun r : ℝ ↦ (1 - ‖φ ((r : ℂ) • τ)‖) / (1 - r)) (𝓝[<] (1 : ℝ))
        (𝓝 (‖uτ‖ ^ 2)) := by
      refine (by simpa using hfac.mul hu_rad :
        Tendsto (fun r : ℝ ↦ (1 + r) / (1 + ‖φ ((r : ℂ) • τ)‖) * ‖gm.u ((r : ℂ) • τ)‖ ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 (‖uτ‖ ^ 2))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hr_pol := smul_mem_polydisc_of_mem_polydiscBoundary hτb hr.1.le hr.2
      have hdiag := gm.diag_eq hr_pol
      rw [hI _ hr_pol, desingInnerOp_smul_self hY hτ (ne_of_lt hr.2), smul_apply, one_apply_eq_self,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_pow] at hdiag
      have h1r : 1 - r ≠ 0 := by linarith [hr.2]
      have h1φ : 1 + ‖φ ((r : ℂ) • τ)‖ ≠ 0 := by linarith [norm_nonneg (φ ((r : ℂ) • τ))]
      field_simp [h1r, h1φ]; nlinarith
    rw [tendsto_nhds_unique hrad_u hrad_α, hα]
  have hnonconst : (¬ ∃ c : ℂ, ∀ z ∈ polydisc d, φ z = c) ↔ uτ ≠ 0 := by
    rw [not_iff_not]
    constructor
    · rintro ⟨c, hc⟩
      have hcω : c = ω := tendsto_nhds_unique
        (tendsto_const_nhds.congr' <| by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          exact (hc _ (smul_mem_polydisc_of_mem_polydiscBoundary hτb hr.1.le hr.2)).symm)
        (hω.tendsto_radial hτb)
      subst hcω
      have hrad0 : Tendsto (fun r : ℝ ↦ (1 - ‖φ ((r : ℂ) • τ)‖) / (1 - r)) (𝓝[<] (1 : ℝ))
          (𝓝 0) := tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [hc _ (smul_mem_polydisc_of_mem_polydiscBoundary hτb hr.1.le hr.2), hω1, sub_self,
          zero_div]
      have hrad_u := tendsto_radial_quotient_eq_juliaLiminf hφ (isCarapoint_iff_isBPoint.mp hcara)
        hnorm_eq.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hrad_u hrad0))
    · intro hu0
      refine ⟨ω, fun z hz ↦ ?_⟩
      have hbd := generalizedModel_boundary_eq gm hY hτ hτb hI huτ hω hz
      rw [hu0, inner_zero_left] at hbd
      have hmul : ω * star ω = 1 := mul_star_self_eq_one_of_norm hω1
      calc φ z = (ω * star ω) * φ z := by rw [hmul, one_mul]
        _ = ω - ω * (1 - star ω * φ z) := by ring
        _ = ω := by rw [hbd, mul_zero, sub_zero]
  have hdir : ∀ δ ∈ posHalfSpace τ, HasDirDeriv φ τ (-δ) ω (ω * slopeFn Y τ uτ δ) := fun δ hδ ↦ by
    rw [hasDirDeriv_iff]
    set B := Ring.inverse (aglerTupleOp Y (fun j ↦ (star (τ j) * δ j)⁻¹))
    have hrem : Tendsto (fun t : ℝ ↦ -ω * ⟪uτ, B (gm.u (τ - (t : ℂ) • δ) - uτ)⟫_ℂ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hu_ray : Tendsto (fun t : ℝ ↦ gm.u (τ - (t : ℂ) • δ) - uτ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (huτ.tendsto_sub_smul_of_mem_posHalfSpace hτ hδ).sub
          (tendsto_const_nhds (x := uτ))
      have hB : Tendsto (fun t : ℝ ↦ B (gm.u (τ - (t : ℂ) • δ) - uτ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def] using (B.continuous.tendsto 0).comp hu_ray
      simpa using ((tendsto_const_nhds (x := uτ)).inner hB).const_mul (-ω)
    have htot : Tendsto
        (fun t : ℝ ↦ ω * slopeFn Y τ uτ δ + -ω * ⟪uτ, B (gm.u (τ - (t : ℂ) • δ) - uτ)⟫_ℂ)
        (𝓝[>] (0 : ℝ)) (𝓝 (ω * slopeFn Y τ uτ δ)) := by
      simpa using tendsto_const_nhds.add hrem
    refine htot.congr' ?_
    obtain ⟨t₀, ht₀, hS⟩ := isNTApproach_segment_of_mem_posHalfSpace hτ hδ
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have hz_pol : τ - (t : ℂ) • δ ∈ polydisc d := (isNTApproach_iff.mp hS).1 ⟨t, ht, rfl⟩
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hbd := generalizedModel_boundary_eq gm hY hτ hτb hI huτ hω hz_pol
    have hdiff : φ (τ - (t : ℂ) • δ) - ω =
        ω * ⟪uτ, (gm.I (τ - (t : ℂ) • δ) - 1) (gm.u (τ - (t : ℂ) • δ))⟫_ℂ := by
      have hmul : ω * star ω = 1 := mul_star_self_eq_one_of_norm hω1
      have h1 : φ (τ - (t : ℂ) • δ) - ω = -ω * (1 - star ω * φ (τ - (t : ℂ) • δ)) := by
        calc φ (τ - (t : ℂ) • δ) - ω = (ω * star ω) * φ (τ - (t : ℂ) • δ) - ω := by
              rw [hmul, one_mul]
          _ = -ω * (1 - star ω * φ (τ - (t : ℂ) • δ)) := by ring
      rw [h1, hbd, show (1 - gm.I (τ - (t : ℂ) • δ)) (gm.u (τ - (t : ℂ) • δ)) =
        -((gm.I (τ - (t : ℂ) • δ) - 1) (gm.u (τ - (t : ℂ) • δ))) by simp,
        inner_neg_right, neg_mul, mul_neg, neg_neg]
    have hBsplit : B (gm.u (τ - (t : ℂ) • δ)) = B uτ + B (gm.u (τ - (t : ℂ) • δ) - uτ) := by
      rw [← map_add, add_sub_cancel]
    rw [show τ + (t : ℂ) • (-δ) = τ - (t : ℂ) • δ by simp [sub_eq_add_neg], hdiff, hI _ hz_pol,
      desingInnerOp_sub_one_on_ray hY hτ hδ ht.1]
    simp only [neg_smul, neg_apply, smul_apply, inner_neg_right, inner_smul_right, slopeFn_apply]
    change ω * -⟪uτ, B uτ⟫_ℂ + -ω * ⟪uτ, B (gm.u (τ - (t : ℂ) • δ) - uτ)⟫_ℂ =
      ω * -((t : ℂ) * ⟪uτ, B (gm.u (τ - (t : ℂ) • δ))⟫_ℂ) / (t : ℂ)
    rw [hBsplit, inner_add_right]
    field_simp [htc]; ring
  refine ⟨differentiableOn_slopeFn hY τ uτ, fun z hz ↦ re_neg_slopeFn_nonneg hY uτ hz, hnonconst,
    fun hu0 z hz ↦ re_neg_slopeFn_pos hY hu0 hz, hnorm_eq, ?_, hdir,
    isDirectionallyDifferentiableAt_iff.mpr fun δ hδ ↦
      ⟨ω * slopeFn Y τ uτ (-δ), by simpa using hdir (-δ) hδ⟩⟩
  rw [slopeFn_self hY hτ uτ, ← hnorm_eq, EReal.toReal_coe]

/-! ### Unimodular-Constant Counterexample and Remark 9.2 -/

/-- **Unimodular-constant counterexample (`intro.tex:189`, `DirDerivs.tex:21`).** For `d > 0` and
`τ ∈ 𝕋^d`, the unimodular constant `φ ≡ 1` lies in `SA_d`, has `τ` as a carapoint with
non-tangential limit `1`, and every slope function `h` on `posHalfSpace τ` satisfies `h z = 0` and
`(-h z).re = 0` everywhere, refuting strict positivity `0 < (-h z).re` for unimodular constants. -/
theorem directionalderivtheorem_strict_re_counterexample (hd : 0 < d) {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) :
    let φ : (Fin d → ℂ) → ℂ := fun _ ↦ (1 : ℂ)
    IsSchurAgler.{u} φ ∧ IsCarapoint φ τ ∧ HasNTLimit φ τ 1 ∧
      ∀ h : (Fin d → ℂ) → ℂ, (∀ δ ∈ posHalfSpace τ, HasDirDeriv φ τ (-δ) 1 (1 * h δ)) →
        ∀ z ∈ posHalfSpace τ, h z = 0 ∧ (-h z).re = 0 := by
  intro φ
  let m : PolydiscAglerDecomp φ (PiLp 2 (fun _ : Fin d ↦ ℂ)) :=
    { decomp := OrthogonalDecomp.piLp (fun _ : Fin d ↦ ℂ)
      v := fun _ ↦ 0
      differentiableOn_v := differentiableOn_const 0
      model_eq := fun _ _ _ _ ↦ by simp [φ] }
  have hSA : IsSchurAgler.{u} φ := m.isSchurAgler
  have hτb : τ ∈ polydiscBoundary d := distinguishedTorus_subset_polydiscBoundary hd hτ
  have hcara : IsCarapoint φ τ := by
    rw [isCarapoint_iff_isBPoint]
    obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial hτb)
    exact isBPoint_iff.mpr ⟨hSA.isSchurOn_polydisc, hτb, _, 0, hz_pol, hz_lim,
      fun _ ↦ by simp [juliaQuotient_apply, φ]⟩
  refine ⟨hSA, hcara, hasNTLimit_iff.mpr fun _ _ ↦ tendsto_const_nhds, fun h hh z hz ↦ ?_⟩
  have h1 : Tendsto (fun t : ℝ ↦ (φ (τ + (t : ℂ) • (-z)) - 1) / (t : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (h z)) := by simpa using hasDirDeriv_iff.mp (hh z hz)
  have h0 : Tendsto (fun t : ℝ ↦ (φ (τ + (t : ℂ) • (-z)) - 1) / (t : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by simp [φ]
  have hhz : h z = 0 := tendsto_nhds_unique h1 h0
  exact ⟨hhz, by simp [hhz]⟩

private lemma tendsto_one_sub_nhdsLT :
    Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id (x := 𝓝 (1 : ℝ))).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1); exact sub_pos.mpr hr

private lemma tendsto_radial_quotient_of_dirDeriv {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ}
    {ω L : ℂ} (hω : ‖ω‖ = 1) (hdir : HasDirDeriv φ τ (-τ) ω (ω * L)) :
    Tendsto (fun r : ℝ ↦ (1 - ‖φ ((r : ℂ) • τ)‖) / (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 (-L).re) := by
  let g : ℝ → ℂ := fun t ↦ (φ (τ + (t : ℂ) • (-τ)) - ω) / (t : ℂ)
  let q : ℝ → ℂ := fun t ↦ star ω * g t
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h1 := (hasDirDeriv_iff.mp hdir).const_mul (star ω)
    rwa [← mul_assoc, star_mul_self_eq_one_of_norm hω, one_mul] at h1
  have hφ_eq : ∀ {t : ℝ}, 0 < t →
      φ (τ + (t : ℂ) • (-τ)) = ω * (1 + (t : ℂ) * q t) := fun {t} ht ↦ by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hg : φ (τ + (t : ℂ) • (-τ)) = ω + (t : ℂ) * g t := by
      dsimp [g]; rw [mul_div_cancel₀ _ htc]; ring
    rw [hg]; dsimp [q]
    calc ω + (t : ℂ) * g t = ω + (ω * star ω) * ((t : ℂ) * g t) := by
          rw [mul_star_self_eq_one_of_norm hω, one_mul]
      _ = ω * (1 + (t : ℂ) * (star ω * g t)) := by ring
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖φ (τ + (t : ℂ) • (-τ))‖) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ ‖(1 : ℂ) + (t : ℂ) * q t‖) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add
        (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul hq)).norm
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hφ_eq ht, norm_mul, hω, one_mul]
  have hsq_lim : Tendsto (fun t : ℝ ↦ (1 - ‖φ (τ + (t : ℂ) • (-τ))‖ ^ 2) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (-L).re)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -2 * (q t).re - t * ‖q t‖ ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (-L).re)) := by
      have hre := (Complex.continuous_re.tendsto L).comp hq
      simpa [neg_re, mul_neg, neg_mul] using (hre.const_mul (-2 : ℝ)).sub
        ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (hq.norm.pow 2))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsq : ‖φ (τ + (t : ℂ) • (-τ))‖ ^ 2 = 1 + 2 * t * (q t).re + t ^ 2 * ‖q t‖ ^ 2 := by
      rw [hφ_eq ht, norm_mul, hω, one_mul]
      have := norm_sq_sub_ofReal_mul (τ := (1 : ℂ)) (δ := -q t) (by simp) t
      simp only [mul_neg, sub_neg_eq_add, star_one, mul_one, neg_re, norm_neg] at this; linarith
    rw [hsq]; field_simp [ht.ne']; ring
  have hquot_gt : Tendsto (fun t : ℝ ↦ (1 - ‖φ (τ + (t : ℂ) • (-τ))‖) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (-L).re) := by
    have hdiv := hsq_lim.div (tendsto_const_nhds.add hnorm_lim) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    rw [show 2 * (-L).re / (1 + 1) = (-L).re by ring] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Pi.div_apply]
    have hden : 1 + ‖φ (τ + (t : ℂ) • (-τ))‖ ≠ 0 := by
      linarith [norm_nonneg (φ (τ + (t : ℂ) • (-τ)))]
    field_simp [ht.ne', hden]; ring
  refine (hquot_gt.comp tendsto_one_sub_nhdsLT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  have hpt : τ + ((1 - r : ℝ) : ℂ) • (-τ) = (r : ℂ) • τ := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
  simp only [Function.comp_apply, hpt]

private lemma im_eq_zero_of_radial_dirDeriv {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurOn (polydisc d) φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) {ω L : ℂ} (hω : ‖ω‖ = 1)
    (hdir : HasDirDeriv φ τ (-τ) ω (ω * L)) : L.im = 0 := by
  let g : ℂ → ℂ := fun z ↦ star ω * φ (z • τ)
  have hLτ : Differentiable ℂ (fun z : ℂ ↦ z • τ) := differentiable_id.smul_const τ
  have hmaps_pol : MapsTo (fun z : ℂ ↦ z • τ) (ball (0 : ℂ) 1) (polydisc d) := fun z hz ↦
    mem_polydisc.mpr fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mem_distinguishedTorus.mp hτ j, mul_one]
      exact mem_ball_zero_iff.mp hz
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (hφ.differentiableOn.comp hLτ.differentiableOn hmaps_pol).const_mul (star ω)
  have hg_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    simp only [g, norm_mul, norm_star, hω, one_mul]; exact hφ.norm_le_one (hmaps_pol hz)
  have hquot_g : Tendsto (fun t : ℝ ↦ (g ((1 - t : ℝ) : ℂ) - 1) / (t : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 L) := by
    have h1 := (hasDirDeriv_iff.mp hdir).const_mul (star ω)
    rw [← mul_assoc, star_mul_self_eq_one_of_norm hω, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hpt : τ + (t : ℂ) • (-τ) = ((1 - t : ℝ) : ℂ) • τ := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
    rw [hpt, show star ω * ((φ (((1 - t : ℝ) : ℂ) • τ) - ω) / (t : ℂ)) =
      (star ω * φ (((1 - t : ℝ) : ℂ) • τ) - star ω * ω) / (t : ℂ) by ring,
      star_mul_self_eq_one_of_norm hω]
  by_cases hconst : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · obtain ⟨z₀, hz₀, hgz₀⟩ := hconst
    have heqOn : Set.EqOn g (Function.const ℂ (g z₀)) (ball (0 : ℂ) 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hg_diff hz₀ fun z hz ↦ (hg_bd z hz).trans_eq hgz₀.symm
    have hg1 : Tendsto (fun t : ℝ ↦ g ((1 - t : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hmul : Tendsto (fun t : ℝ ↦ (t : ℂ) * ((g ((1 - t : ℝ) : ℂ) - 1) / (t : ℂ)) + 1)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul
          hquot_g).add (tendsto_const_nhds (x := (1 : ℂ)))
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [htc]; ring
    have hmem_t : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ((1 - t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 :=
      fun {t} ht ↦ by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
    have hgz0_eq : g z₀ = 1 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact (heqOn (hmem_t ht)).symm)
      hg1
    have hL0 : L = 0 := tendsto_nhds_unique hquot_g <| tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [heqOn (hmem_t ht), Function.const_apply, hgz0_eq, sub_self, zero_div]
    simp [hL0]
  · push Not at hconst
    have hmaps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr ((hg_bd z hz).lt_of_ne (hconst z hz))
    have hrad_g : Tendsto (fun r : ℝ ↦ (1 - ‖g (r : ℂ)‖) / (1 - r)) (𝓝[<] (1 : ℝ))
        (𝓝 (-L).re) := by
      refine (tendsto_radial_quotient_of_dirDeriv hω hdir).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r _; simp [g, hω]
    have hlt_top : Complex.lowerDilationLim g 1 < ⊤ := by
      rw [Complex.lowerDilationLim_def]
      have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[ball (0 : ℂ) 1] 1) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
      have hrad_er : Tendsto (fun r : ℝ ↦ (((1 - ‖g (r : ℂ)‖) / (1 - ‖(r : ℂ)‖) : ℝ) : EReal))
          (𝓝[<] (1 : ℝ)) (𝓝 (((-L).re : ℝ) : EReal)) := by
        refine ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hrad_g).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        simp [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact ((liminf_le_liminf_of_le hpath).trans_eq hrad_er.liminf_eq).trans_lt
        (EReal.coe_lt_top _)
    have htfae := Complex.julia_caratheodory_tfae hg_diff hmaps (by simp : ‖(1 : ℂ)‖ = 1)
    obtain ⟨η, c, hang⟩ := (htfae.out 1 3).mp hlt_top
    have hη_rad : Tendsto (fun r : ℝ ↦ g (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
      simpa using hang.hasNontangentialLimit.tendsto_radial (by simp : ‖(1 : ℂ)‖ = 1)
    have h1_rad : Tendsto (fun r : ℝ ↦ g (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hq' : Tendsto (fun r : ℝ ↦ (g (r : ℂ) - 1) / ((1 - r : ℝ) : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 L) :=
        (hquot_g.comp tendsto_one_sub_nhdsLT).congr fun r ↦ by
          simp [Function.comp_apply, sub_sub_cancel]
      have hmul : Tendsto (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) * ((g (r : ℂ) - 1) / ((1 - r : ℝ) : ℂ))
          + 1) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        simpa using (((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_sub_nhdsLT.mono_right nhdsWithin_le_nhds)).mul hq').add
            (tendsto_const_nhds (x := (1 : ℂ)))
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
      have hne : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
      field_simp [hne]; ring
    have hη1 : η = 1 := tendsto_nhds_unique hη_rad h1_rad
    subst hη1
    have hdiv_c : Tendsto (fun r : ℝ ↦ (1 - g (r : ℂ)) / (1 - (r : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 c) := by
      simpa using hang.tendsto_radial_div
    have hdiv_L : Tendsto (fun r : ℝ ↦ (1 - g (r : ℂ)) / (1 - (r : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 (-L)) := by
      refine (hquot_g.neg.comp tendsto_one_sub_nhdsLT).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r _
      simp only [Function.comp_apply, sub_sub_cancel, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have heq : -L = c := tendsto_nhds_unique hdiv_L hdiv_c
    have him : (-L).im = 0 := by
      rw [heq, (hang.eq_real_of_fixedPt hg_diff hmaps).2, Complex.ofReal_im]
    simpa [neg_im] using him

/-- **Remark 9.2 (`\label{Carapoint-2}`, `DirDerivs.tex:187-192`, Schur version).** If `φ` is a
Schur function on `polydisc d` (`d > 0`) admitting a slope function `h` at `τ ∈ 𝕋^d` with
unimodular boundary value `ω`, then `τ` is a carapoint of `φ`, `(h τ).im = 0`, and
`juliaLiminf φ τ ≤ ((-h τ).re : EReal)`. -/
theorem isCarapoint_of_exists_slopeFn {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurOn (polydisc d) φ)
    (hd : 0 < d) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) {ω : ℂ} (hω : ‖ω‖ = 1)
    {h : (Fin d → ℂ) → ℂ} (hdir : ∀ δ ∈ posHalfSpace τ, HasDirDeriv φ τ (-δ) ω (ω * h δ)) :
    IsCarapoint φ τ ∧ (h τ).im = 0 ∧ juliaLiminf φ τ ≤ ((-h τ).re : EReal) := by
  have hτb : τ ∈ polydiscBoundary d := distinguishedTorus_subset_polydiscBoundary hd hτ
  have hdir_self := hdir τ (self_mem_posHalfSpace hτ)
  have hrad := tendsto_radial_quotient_of_dirDeriv hω hdir_self
  have him := im_eq_zero_of_radial_dirDeriv hφ hτ hω hdir_self
  have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) • τ) (𝓝[<] (1 : ℝ)) (𝓝[polydisc d] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const τ
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact smul_mem_polydisc_of_mem_polydiscBoundary hτb hr.1.le hr.2
  have hle : juliaLiminf φ τ ≤ ((-h τ).re : EReal) := by
    have h1 := juliaLiminf_le_liminf_comp (φ := φ) hpath
    have hrad_er : Tendsto (fun r : ℝ ↦ (juliaQuotient φ ((r : ℂ) • τ) : EReal)) (𝓝[<] (1 : ℝ))
        (𝓝 (((-h τ).re : ℝ) : EReal)) := by
      refine ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hrad).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      simp [Function.comp_apply, juliaQuotient_apply, norm_smul,
        Real.norm_of_nonneg hr.1.le, norm_eq_one_of_mem_polydiscBoundary hτb]
    exact h1.trans_eq hrad_er.liminf_eq
  exact ⟨isCarapoint_iff.mpr ⟨hφ, hτb, hle.trans_lt (EReal.coe_lt_top _)⟩, him, hle⟩

/-- **Remark 9.2 (`\label{Carapoint-2}`, Schur--Agler exact equality).** For `φ ∈ SA_d`, the
existence of a slope function `h` at `τ ∈ 𝕋^d` implies `IsCarapoint φ τ`,
`juliaLiminf φ τ = ((-h τ).re : EReal)`, and `h τ = -((juliaLiminf φ τ).toReal : ℂ)`. -/
theorem juliaLiminf_eq_of_exists_slopeFn {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurAgler.{u} φ)
    (hd : 0 < d) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) {ω : ℂ} (hω : ‖ω‖ = 1)
    {h : (Fin d → ℂ) → ℂ} (hdir : ∀ δ ∈ posHalfSpace τ, HasDirDeriv φ τ (-δ) ω (ω * h δ)) :
    IsCarapoint φ τ ∧ juliaLiminf φ τ = ((-h τ).re : EReal) ∧
      h τ = -((juliaLiminf φ τ).toReal : ℂ) := by
  obtain ⟨hcara, him, _⟩ := isCarapoint_of_exists_slopeFn hφ.isSchurOn_polydisc hd hτ hω hdir
  obtain ⟨α, _, _, hα, _, _, _⟩ := hcara.exists_seq_tendsto_juliaLiminf
  have hrad1 := tendsto_radial_quotient_eq_juliaLiminf hφ (isCarapoint_iff_isBPoint.mp hcara) hα
  have hrad2 := tendsto_radial_quotient_of_dirDeriv hω (hdir τ (self_mem_posHalfSpace hτ))
  have hlim : juliaLiminf φ τ = ((-h τ).re : EReal) := by
    rw [hα, tendsto_nhds_unique hrad1 hrad2]
  exact ⟨hcara, hlim, Complex.ext (by simp [hlim]) (by simp [him])⟩

end DirectionalDerivFromModel

/-! ### Part B: Angular Gradient Helpers and Bidisc Examples -/

section AngularGradientHelpers

variable {d : ℕ}

private lemma tendsto_finset_sum_complex {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every function with an angular gradient `η` and boundary value `ω` at `τ ∈ ∂𝔻^d` has
non-tangential limit `ω` at `τ`. -/
theorem HasAngularGradient.hasNTLimit {φ : (Fin d → ℂ) → ℂ} {τ : Fin d → ℂ}
    (hτ : τ ∈ polydiscBoundary d) {ω : ℂ} {η : Fin d → ℂ} (h : HasAngularGradient φ τ ω η) :
    HasNTLimit φ τ ω := by
  refine hasNTLimit_iff.mpr fun S hS ↦ ?_
  have hq := hasNTLimit_iff.mp (hasAngularGradient_iff.mp h).2 S hS
  have hnorm : Tendsto (fun z : Fin d → ℂ ↦ (‖z - τ‖ : ℂ)) (𝓝[S] τ) (𝓝 0) := by
    have h1 : Tendsto (fun z : Fin d → ℂ ↦ ‖z - τ‖) (𝓝[S] τ) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 τ)).mono_left nhdsWithin_le_nhds).sub
        (tendsto_const_nhds (x := τ))).norm
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h1
  have hlin : Tendsto (fun z : Fin d → ℂ ↦ ∑ j : Fin d, η j * (z j - τ j)) (𝓝[S] τ) (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _j : Fin d, (0 : ℂ) by simp]
    exact tendsto_finset_sum_complex Finset.univ fun j _ ↦ by
      have hj : Tendsto (fun z : Fin d → ℂ ↦ z j - τ j) (𝓝[S] τ) (𝓝 0) := by
        simpa using (((continuous_apply j).tendsto τ).mono_left nhdsWithin_le_nhds).sub
          (tendsto_const_nhds (x := τ j))
      simpa using hj.const_mul (η j)
  have htot : Tendsto
      (fun z ↦ (‖z - τ‖ : ℂ) * ((φ z - ω - ∑ j, η j * (z j - τ j)) / (‖z - τ‖ : ℂ)) +
        ∑ j, η j * (z j - τ j) + ω) (𝓝[S] τ) (𝓝 ω) := by
    simpa using ((hnorm.mul hq).add hlin).add (tendsto_const_nhds (x := ω))
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ τ := fun heq ↦ by
    have hlt := norm_lt_one_of_mem_polydisc ((isNTApproach_iff.mp hS).1 hz)
    rw [heq, norm_eq_one_of_mem_polydiscBoundary hτ] at hlt
    exact lt_irrefl 1 hlt
  have hn0 : (‖z - τ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  field_simp [hn0]; ring

/-- If `φ` has angular gradient `η` at `τ ∈ 𝕋^d` (`d > 0`), then its directional derivative along
every inward direction `-δ` (`δ ∈ posHalfSpace τ`) equals `-∑ j, η j * δ j`. -/
theorem HasAngularGradient.hasDirDeriv_of_mem_posHalfSpace {φ : (Fin d → ℂ) → ℂ}
    (hd : 0 < d) {τ δ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hδ : δ ∈ posHalfSpace τ)
    {ω : ℂ} {η : Fin d → ℂ} (h : HasAngularGradient φ τ ω η) :
    HasDirDeriv φ τ (-δ) ω (-(∑ j : Fin d, η j * δ j)) := by
  have hδne : δ ≠ 0 := fun h0 ↦ by have := mem_posHalfSpace.mp hδ ⟨0, hd⟩; simp [h0] at this
  have hδn : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hδne)
  have hray := (hasAngularGradient_iff.mp h).2.tendsto_sub_smul_of_mem_posHalfSpace hτ hδ
  have htot : Tendsto
      (fun t : ℝ ↦ (‖δ‖ : ℂ) *
          ((φ (τ - (t : ℂ) • δ) - ω - ∑ j, η j * ((τ - (t : ℂ) • δ) j - τ j)) /
            (‖(τ - (t : ℂ) • δ) - τ‖ : ℂ)) - ∑ j, η j * δ j)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(∑ j : Fin d, η j * δ j))) := by
    simpa using (hray.const_mul (‖δ‖ : ℂ)).sub tendsto_const_nhds
  rw [hasDirDeriv_iff]
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hnorm : (‖(τ - (t : ℂ) • δ) - τ‖ : ℂ) = (t : ℂ) * (‖δ‖ : ℂ) := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Complex.ofReal_mul]
  have hsum : ∑ j : Fin d, η j * ((τ - (t : ℂ) • δ) j - τ j) = -(t : ℂ) * ∑ j : Fin d, η j * δ j :=
    by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [show τ + (t : ℂ) • (-δ) = τ - (t : ℂ) • δ by simp [sub_eq_add_neg], hnorm, hsum]
  field_simp [htc, hδn]; ring

end AngularGradientHelpers

/-! ### Example 2.6 and `intro.tex:80-86` -/

section BidiscBPointExample

private lemma differentiableOn_polydisc_div {f g : (Fin 2 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc 2)) (hg : DifferentiableOn ℂ g (polydisc 2))
    (hne : ∀ z ∈ polydisc 2, g z ≠ 0) : DifferentiableOn ℂ (fun z ↦ f z / g z) (polydisc 2) :=
  fun z hz ↦ by
    have hfz := hf.differentiableAt ((isOpen_polydisc 2).mem_nhds hz)
    have hgz := hg.differentiableAt ((isOpen_polydisc 2).mem_nhds hz)
    have hprod : DifferentiableAt ℂ (fun w ↦ f w * (g w)⁻¹) z :=
      hfz.mul (hgz.inv (hne z hz))
    have hdiv : DifferentiableAt ℂ (fun w ↦ f w / g w) z := by
      simpa [div_eq_mul_inv] using hprod
    exact hdiv.differentiableWithinAt

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    simp [Function.comp_apply, add_assoc]; norm_num

private lemma radial_one_sub_bounds (n : ℕ) :
    0 < (1 : ℝ) - 1 / ((n : ℝ) + 2) ∧ (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩

/-- The rational inner function `φ(z) = (z₀/2 + z₁/2 - z₀ z₁) / (1 - z₀/2 - z₁/2)` on `𝔻²`
from Example 2.6 (`singularitiesSAd.tex:49-55`). -/
def amyBPointFn (z : Fin 2 → ℂ) : ℂ :=
  ((1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 - z 0 * z 1) /
    (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1)

/-- Definitional formula for `amyBPointFn`. -/
theorem amyBPointFn_def :
    amyBPointFn = fun z : Fin 2 → ℂ ↦
      ((1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 - z 0 * z 1) /
        (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1) := by
  unfold amyBPointFn; rfl

/-- Pointwise evaluation of `amyBPointFn`. -/
@[simp] theorem amyBPointFn_apply (z : Fin 2 → ℂ) :
    amyBPointFn z =
      ((1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 - z 0 * z 1) /
        (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1) :=
  congrFun amyBPointFn_def z

/-- The rational inner function `ψ(z) = (2 z₀ z₁ - z₀ - z₁) / (2 - z₀ - z₁)` on `𝔻²` from
`intro.tex:80-86`. -/
def introBidiscFn (z : Fin 2 → ℂ) : ℂ :=
  (2 * z 0 * z 1 - z 0 - z 1) / (2 - z 0 - z 1)

/-- Definitional formula for `introBidiscFn`. -/
theorem introBidiscFn_def :
    introBidiscFn = fun z : Fin 2 → ℂ ↦ (2 * z 0 * z 1 - z 0 - z 1) / (2 - z 0 - z 1) := by
  unfold introBidiscFn; rfl

/-- Pointwise evaluation of `introBidiscFn`. -/
@[simp] theorem introBidiscFn_apply (z : Fin 2 → ℂ) :
    introBidiscFn z = (2 * z 0 * z 1 - z 0 - z 1) / (2 - z 0 - z 1) :=
  congrFun introBidiscFn_def z

/-- `introBidiscFn` is the negative of `amyBPointFn` everywhere. -/
theorem introBidiscFn_eq_neg_amyBPointFn (z : Fin 2 → ℂ) :
    introBidiscFn z = -amyBPointFn z := by
  rw [introBidiscFn_apply, amyBPointFn_apply,
    show (2 : ℂ) * z 0 * z 1 - z 0 - z 1 =
      -(2 * ((1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 - z 0 * z 1)) by ring,
    show (2 : ℂ) - z 0 - z 1 = 2 * (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1) by ring,
    neg_div, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]

private lemma amyBPoint_den_ne_zero {z : Fin 2 → ℂ} (hz : z ∈ polydisc 2) :
    1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1 ≠ 0 := by
  intro h0
  have hsum : (1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 = 1 :=
    (sub_eq_zero.mp (by linear_combination h0)).symm
  have htri := norm_add_le ((1 / 2 : ℂ) * z 0) ((1 / 2 : ℂ) * z 1)
  rw [hsum, norm_one, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri
  linarith [mem_polydisc.mp hz 0, mem_polydisc.mp hz 1]

private lemma amyBPoint_normSq_identity (a b : ℂ) :
    Complex.normSq (2 - a - b) - Complex.normSq (a + b - 2 * a * b) =
      2 * (1 - Complex.normSq a) * Complex.normSq (1 - b) +
        2 * (1 - Complex.normSq b) * Complex.normSq (1 - a) := by
  simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    re_ofNat, im_ofNat, one_re, one_im]
  ring

private lemma amyBPointFn_eq_div2 (z : Fin 2 → ℂ) :
    amyBPointFn z = (z 0 + z 1 - 2 * z 0 * z 1) / (2 - z 0 - z 1) := by
  rw [amyBPointFn_apply,
    show z 0 + z 1 - 2 * z 0 * z 1 =
      2 * ((1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 - z 0 * z 1) by ring,
    show (2 : ℂ) - z 0 - z 1 = 2 * (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]

/-- `amyBPointFn` is a Schur function on `polydisc 2`. -/
theorem isSchurOn_amyBPointFn : IsSchurOn (polydisc 2) amyBPointFn := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have h0 : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ z 0) (polydisc 2) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiable.differentiableOn
    have h1 : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ z 1) (polydisc 2) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiable.differentiableOn
    exact differentiableOn_polydisc_div
      (((h0.const_mul _).add (h1.const_mul _)).sub (h0.mul h1))
      (((differentiableOn_const 1).sub (h0.const_mul _)).sub (h1.const_mul _))
      fun z hz ↦ amyBPoint_den_ne_zero hz
  · rw [amyBPointFn_eq_div2, norm_div]
    have hden0 : (2 : ℂ) - z 0 - z 1 ≠ 0 := fun h ↦ amyBPoint_den_ne_zero hz <|
      (mul_eq_zero.mp (show (2 : ℂ) * (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1) = 0 by
        linear_combination h)).resolve_left (by norm_num)
    rw [div_le_one (norm_pos_iff.mpr hden0)]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have h0 : Complex.normSq (z 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [mem_polydisc.mp hz 0, norm_nonneg (z 0)]
    have h1 : Complex.normSq (z 1) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [mem_polydisc.mp hz 1, norm_nonneg (z 1)]
    have hid := amyBPoint_normSq_identity (z 0) (z 1)
    have hnn := add_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * (1 - Complex.normSq (z 0)))
        (Complex.normSq_nonneg (1 - z 1)))
      (mul_nonneg (by linarith : 0 ≤ 2 * (1 - Complex.normSq (z 1)))
        (Complex.normSq_nonneg (1 - z 0)))
    linarith

/-- `amyBPointFn` belongs to the bidisc Schur--Agler class `SA₂`. -/
theorem isSchurAgler_amyBPointFn : IsSchurAgler.{u} amyBPointFn :=
  isSchurOn_amyBPointFn.isSchurAgler_two

/-- `introBidiscFn` is a Schur function on `polydisc 2`. -/
theorem isSchurOn_introBidiscFn : IsSchurOn (polydisc 2) introBidiscFn := by
  rw [show introBidiscFn = fun z ↦ -amyBPointFn z from funext introBidiscFn_eq_neg_amyBPointFn]
  exact ⟨isSchurOn_amyBPointFn.differentiableOn.neg, fun z hz ↦ by
    simpa using isSchurOn_amyBPointFn.norm_le_one hz⟩

/-- `introBidiscFn` belongs to the bidisc Schur--Agler class `SA₂`. -/
theorem isSchurAgler_introBidiscFn : IsSchurAgler.{u} introBidiscFn :=
  isSchurOn_introBidiscFn.isSchurAgler_two

private lemma one_mem_distinguishedTorus_two : (1 : Fin 2 → ℂ) ∈ distinguishedTorus 2 :=
  mem_distinguishedTorus.mpr fun _ ↦ by simp

private lemma one_mem_polydiscBoundary_two : (1 : Fin 2 → ℂ) ∈ polydiscBoundary 2 :=
  distinguishedTorus_subset_polydiscBoundary Nat.two_pos one_mem_distinguishedTorus_two

private lemma amyBPointFn_radial {r : ℝ} (hr : r ≠ 1) :
    amyBPointFn ((r : ℂ) • (1 : Fin 2 → ℂ)) = (r : ℂ) := by
  rw [amyBPointFn_eq_div2]
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 :=
    fun h ↦ hr (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    show (2 : ℂ) - (r : ℂ) - (r : ℂ) = 2 * (1 - (r : ℂ)) by ring,
    show (r : ℂ) + (r : ℂ) - 2 * (r : ℂ) * (r : ℂ) = (r : ℂ) * (2 * (1 - (r : ℂ))) by ring]
  exact mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) h1r)

/-- `(1, 1)` is a `B`-point (and carapoint) for `amyBPointFn` (Example 2.6). -/
theorem isBPoint_amyBPointFn_one : IsBPoint amyBPointFn (1 : Fin 2 → ℂ) := by
  obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial one_mem_polydiscBoundary_two)
  refine isBPoint_iff.mpr ⟨isSchurOn_amyBPointFn, one_mem_polydiscBoundary_two, _, 1, hz_pol,
    hz_lim, fun n ↦ ?_⟩
  obtain ⟨hr0, hr1⟩ := radial_one_sub_bounds n
  rw [juliaQuotient_apply, amyBPointFn_radial hr1.ne, Complex.norm_real,
    Real.norm_of_nonneg hr0.le, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    norm_eq_one_of_mem_polydiscBoundary one_mem_polydiscBoundary_two, mul_one,
    div_self (sub_pos.mpr hr1).ne']

/-- `(1, 1)` is a carapoint for `introBidiscFn` (`intro.tex:80-86`). -/
theorem isCarapoint_introBidiscFn_one : IsCarapoint introBidiscFn (1 : Fin 2 → ℂ) := by
  obtain ⟨_, hτ, z, M, hz_pol, hz_lim, hM⟩ := isBPoint_iff.mp isBPoint_amyBPointFn_one
  refine isCarapoint_iff_isBPoint.mpr (isBPoint_iff.mpr
    ⟨isSchurOn_introBidiscFn, hτ, z, M, hz_pol, hz_lim, fun n ↦ ?_⟩)
  rw [juliaQuotient_apply, introBidiscFn_eq_neg_amyBPointFn, norm_neg, ← juliaQuotient_apply]
  exact hM n

/-- `amyBPointFn` has non-tangential limit `1` at `(1, 1)` (Example 2.6). -/
theorem hasNTLimit_amyBPointFn_one : HasNTLimit amyBPointFn (1 : Fin 2 → ℂ) 1 := by
  refine hasNTLimit_iff.mpr fun S hS ↦ ?_
  obtain ⟨hsub, _, c, hc, hbd⟩ := isNTApproach_iff.mp hS
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hupper : Tendsto (fun z : Fin 2 → ℂ ↦ c * ‖z - 1‖) (𝓝[S] 1) (𝓝 0) := by
    have h1 : Tendsto (fun z : Fin 2 → ℂ ↦ ‖z - 1‖) (𝓝[S] 1) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 (1 : Fin 2 → ℂ))).mono_left nhdsWithin_le_nhds).sub
        (tendsto_const_nhds (x := (1 : Fin 2 → ℂ)))).norm
    simpa using h1.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_pol : z ∈ polydisc 2 := hsub hz
  have hden0 : (2 : ℂ) - z 0 - z 1 ≠ 0 := fun h ↦ amyBPoint_den_ne_zero hz_pol <|
    (mul_eq_zero.mp (show (2 : ℂ) * (1 - (1 / 2 : ℂ) * z 0 - (1 / 2 : ℂ) * z 1) = 0 by
      linear_combination h)).resolve_left (by norm_num)
  have hdiff : amyBPointFn z - 1 = (-2 * (1 - z 0) * (1 - z 1)) / (2 - z 0 - z 1) := by
    rw [amyBPointFn_eq_div2]; field_simp [hden0]; ring
  rw [hdiff, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden0)]
  have hre0 : 1 - ‖z‖ ≤ (1 - z 0).re := by
    simp; linarith [Complex.re_le_norm (z 0), norm_le_pi_norm z 0]
  have hre1 : 1 - ‖z‖ ≤ (1 - z 1).re := by
    simp; linarith [Complex.re_le_norm (z 1), norm_le_pi_norm z 1]
  have hden_ge : 2 * (1 - ‖z‖) ≤ ‖(2 : ℂ) - z 0 - z 1‖ := by
    have hre_den : (2 - z 0 - z 1).re = (1 - z 0).re + (1 - z 1).re := by simp; ring
    linarith [Complex.re_le_norm ((2 : ℂ) - z 0 - z 1)]
  have hnum_le : ‖(-2 : ℂ) * (1 - z 0) * (1 - z 1)‖ ≤ 2 * ‖z - 1‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, sq]
    have hc0 : ‖1 - z 0‖ ≤ ‖z - 1‖ := by rw [norm_sub_rev]; exact norm_le_pi_norm (z - 1) 0
    have hc1 : ‖1 - z 1‖ ≤ ‖z - 1‖ := by rw [norm_sub_rev]; exact norm_le_pi_norm (z - 1) 1
    linarith [mul_le_mul hc0 hc1 (norm_nonneg _) (norm_nonneg _)]
  calc ‖(-2 : ℂ) * (1 - z 0) * (1 - z 1)‖ ≤ 2 * ‖z - 1‖ ^ 2 := hnum_le
    _ = 2 * ‖z - 1‖ * ‖z - 1‖ := by ring
    _ ≤ 2 * ‖z - 1‖ * (c * (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left (hbd z hz) (by positivity)
    _ = c * ‖z - 1‖ * (2 * (1 - ‖z‖)) := by ring
    _ ≤ c * ‖z - 1‖ * ‖(2 : ℂ) - z 0 - z 1‖ :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- `introBidiscFn` has non-tangential limit `-1` at `(1, 1)`. -/
theorem hasNTLimit_introBidiscFn_one : HasNTLimit introBidiscFn (1 : Fin 2 → ℂ) (-1) :=
  hasNTLimit_iff.mpr fun S hS ↦
    ((hasNTLimit_iff.mp hasNTLimit_amyBPointFn_one S hS).neg).congr fun z ↦
      (introBidiscFn_eq_neg_amyBPointFn z).symm

/-- `amyBPointFn` does not extend continuously to `polydisc 2 ∪ {(1, 1)}` (Example 2.6). -/
theorem not_continuousAt_amyBPointFn_one :
    ¬ ∃ ψ : (Fin 2 → ℂ) → ℂ, ContinuousOn ψ (insert (1 : Fin 2 → ℂ) (polydisc 2)) ∧
      ∀ z ∈ polydisc 2, ψ z = amyBPointFn z := by
  rintro ⟨ψ, hcont, hψ⟩
  have hψ1 : ψ 1 = 1 := by
    obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial one_mem_polydiscBoundary_two)
    have hlim1 := (hcont 1 (mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall fun n ↦ mem_insert_of_mem _
        (hz_pol n)⟩)
    have h1r : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub tendsto_one_div_add_two
    have hlim2 : Tendsto (fun n : ℕ ↦ ψ (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • (1 : Fin 2 → ℂ)))
        atTop (𝓝 1) := by
      refine (by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1r :
        Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1)).congr fun n ↦ ?_
      rw [hψ _ (hz_pol n), amyBPointFn_radial (radial_one_sub_bounds n).2.ne]
    exact tendsto_nhds_unique hlim1 hlim2
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let w : ℕ → Fin 2 → ℂ := fun n ↦
    ![(((1 - t n ^ 2 : ℝ) : ℂ) + (t n : ℂ) * Complex.I) / ((1 + t n ^ 2 : ℝ) : ℂ),
      (((1 - t n ^ 2 : ℝ) : ℂ) - (t n : ℂ) * Complex.I) / ((1 + t n ^ 2 : ℝ) : ℂ)]
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have hw_pol : ∀ n, w n ∈ polydisc 2 := fun n ↦ mem_polydisc.mpr fun j ↦ by
    have hden_pos : 0 < 1 + t n ^ 2 := by positivity
    refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← Complex.normSq_eq_norm_sq]
    fin_cases j <;>
      · dsimp [w]
        rw [map_div₀, Complex.normSq_ofReal, div_lt_one (by positivity)]
        simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
          ofReal_re, ofReal_im, I_re, I_im]
        nlinarith [ht_pos n]
  have hw_lim : Tendsto w atTop (𝓝 (1 : Fin 2 → ℂ)) := tendsto_pi_nhds.mpr fun j ↦ by
    have ht_c : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 0) := by
      simpa [t, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_two
    have hden : Tendsto (fun n ↦ ((1 + t n ^ 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (ht_c.pow 2)
    have hnum0 : Tendsto (fun n ↦ ((1 - t n ^ 2 : ℝ) : ℂ) + (t n : ℂ) * Complex.I) atTop
        (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (ht_c.pow 2)).add
        (ht_c.mul_const Complex.I)
    have hnum1 : Tendsto (fun n ↦ ((1 - t n ^ 2 : ℝ) : ℂ) - (t n : ℂ) * Complex.I) atTop
        (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (ht_c.pow 2)).sub
        (ht_c.mul_const Complex.I)
    fin_cases j
    · simpa [w, Pi.div_def] using hnum0.div hden one_ne_zero
    · simpa [w, Pi.div_def] using hnum1.div hden one_ne_zero
  have hval : ∀ n, amyBPointFn (w n) =
      (((1 - 2 * t n ^ 2) / (2 * (1 + t n ^ 2)) : ℝ) : ℂ) := fun n ↦ by
    rw [amyBPointFn_eq_div2]
    have h1t : (1 : ℂ) + (t n : ℂ) ^ 2 ≠ 0 := by
      have : ((1 + t n ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simpa using this
    have htc : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
    have hden : (2 : ℂ) - w n 0 - w n 1 = 4 * (t n : ℂ) ^ 2 / (1 + (t n : ℂ) ^ 2) := by
      dsimp [w]; push_cast; field_simp [h1t]; ring
    have hnum : w n 0 + w n 1 - 2 * w n 0 * w n 1 =
        (2 * (t n : ℂ) ^ 2 - 4 * (t n : ℂ) ^ 4) / (1 + (t n : ℂ) ^ 2) ^ 2 := by
      dsimp [w]; push_cast; field_simp [h1t]
      linear_combination (2 * (t n : ℂ) ^ 2) * Complex.I_sq
    rw [hnum, hden]; push_cast; field_simp [h1t, htc]; ring
  have hlim_w1 := (hcont 1 (mem_insert _ _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun n ↦ mem_insert_of_mem _
      (hw_pol n)⟩)
  have hlim_w2 : Tendsto (fun n ↦ ψ (w n)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    have hr : Tendsto (fun n ↦ (1 - 2 * t n ^ 2) / (2 * (1 + t n ^ 2))) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hnum : Tendsto (fun n ↦ (1 : ℝ) - 2 * t n ^ 2) atTop (𝓝 1) := by
        simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_one_div_add_two.pow 2).const_mul 2)
      have hden : Tendsto (fun n ↦ (2 : ℝ) * (1 + t n ^ 2)) atTop (𝓝 2) := by
        simpa [t] using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_two.pow 2)).const_mul 2
      simpa [Pi.div_def] using hnum.div hden two_ne_zero
    exact ((Complex.continuous_ofReal.tendsto _).comp hr).congr fun n ↦ by
      simp only [Function.comp_apply, hψ _ (hw_pol n), hval n]
  have hre := congrArg Complex.re (hψ1 ▸ tendsto_nhds_unique hlim_w1 hlim_w2)
  norm_num at hre

/-- Explicit directional derivative of `amyBPointFn` at `(1, 1)` along every inward direction `-δ`
(`δ ∈ posHalfSpace 1`, Example 2.6). -/
theorem hasDirDeriv_amyBPointFn_one {δ : Fin 2 → ℂ} (hδ : δ ∈ posHalfSpace (1 : Fin 2 → ℂ)) :
    HasDirDeriv amyBPointFn 1 (-δ) 1 (-(2 * δ 0 * δ 1 / (δ 0 + δ 1))) := by
  have hsum_ne : δ 0 + δ 1 ≠ 0 := fun h0 ↦ by
    have hre0 : 0 < (δ 0).re := by simpa using mem_posHalfSpace.mp hδ 0
    have hre1 : 0 < (δ 1).re := by simpa using mem_posHalfSpace.mp hδ 1
    have := congrArg Complex.re h0; simp only [add_re, zero_re] at this; linarith
  rw [hasDirDeriv_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [amyBPointFn_eq_div2]
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]
  rw [show (2 : ℂ) - (1 + -((t : ℂ) * δ 0)) - (1 + -((t : ℂ) * δ 1)) = (t : ℂ) * (δ 0 + δ 1) by
    ring]
  field_simp [htc, hsum_ne]; ring

/-- `amyBPointFn` is directionally differentiable at `(1, 1)` (Example 2.6). -/
theorem isDirectionallyDifferentiableAt_amyBPointFn_one :
    IsDirectionallyDifferentiableAt amyBPointFn 1 1 :=
  isDirectionallyDifferentiableAt_iff.mpr fun δ hδ ↦
    ⟨-(2 * (-δ) 0 * (-δ) 1 / ((-δ) 0 + (-δ) 1)), by simpa using hasDirDeriv_amyBPointFn_one hδ⟩

/-- Explicit directional derivative of `introBidiscFn` at `(1, 1)` along `-δ`
(`δ ∈ posHalfSpace 1`). -/
theorem hasDirDeriv_introBidiscFn_one {δ : Fin 2 → ℂ} (hδ : δ ∈ posHalfSpace (1 : Fin 2 → ℂ)) :
    HasDirDeriv introBidiscFn 1 (-δ) (-1) (2 * δ 0 * δ 1 / (δ 0 + δ 1)) := by
  rw [hasDirDeriv_iff]
  have h := (hasDirDeriv_iff.mp (hasDirDeriv_amyBPointFn_one hδ)).neg
  rw [neg_neg] at h
  exact h.congr fun t ↦ by rw [introBidiscFn_eq_neg_amyBPointFn]; ring

/-- `introBidiscFn` is not non-tangentially differentiable (has no angular gradient) at `(1, 1)`
(`intro.tex:80-86`). -/
theorem not_hasAngularGradient_introBidiscFn_one :
    ¬ ∃ (ω : ℂ) (η : Fin 2 → ℂ), HasAngularGradient introBidiscFn (1 : Fin 2 → ℂ) ω η := by
  rintro ⟨ω, η, hgrad⟩
  have hω : ω = -1 := (hgrad.hasNTLimit one_mem_polydiscBoundary_two).unique
    one_mem_polydiscBoundary_two hasNTLimit_introBidiscFn_one
  subst hω
  have heq : ∀ δ : Fin 2 → ℂ, δ ∈ posHalfSpace (1 : Fin 2 → ℂ) →
      -(η 0 * δ 0 + η 1 * δ 1) = 2 * δ 0 * δ 1 / (δ 0 + δ 1) := fun δ hδ ↦ by
    have h1 := hasDirDeriv_iff.mp
      (hgrad.hasDirDeriv_of_mem_posHalfSpace Nat.two_pos one_mem_distinguishedTorus_two hδ)
    have h2 := hasDirDeriv_iff.mp (hasDirDeriv_introBidiscFn_one hδ)
    simpa [Fin.sum_univ_two] using tendsto_nhds_unique h1 h2
  have h11 := heq ![1, 1] (mem_posHalfSpace.mpr fun j ↦ by fin_cases j <;> simp)
  have h12 := heq ![1, 2] (mem_posHalfSpace.mpr fun j ↦ by fin_cases j <;> norm_num)
  have h21 := heq ![2, 1] (mem_posHalfSpace.mpr fun j ↦ by fin_cases j <;> norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h11 h12 h21
  have hcontr : (3 : ℂ) = 8 / 3 := by
    calc (3 : ℂ) = 3 * (2 / (1 + 1)) := by norm_num
      _ = 3 * -(η 0 + η 1) := by rw [← h11]
      _ = -(η 0 + η 1 * 2) + -(η 0 * 2 + η 1) := by ring
      _ = 2 * 2 / (1 + 2) + 2 * 2 / (2 + 1) := by rw [h12, h21]
      _ = 8 / 3 := by norm_num
  norm_num at hcontr

/-- `introBidiscFn` does not have a `C`-point at `(1, 1)`. -/
theorem not_isCPointOfFun_introBidiscFn_one : ¬ IsCPointOfFun introBidiscFn (1 : Fin 2 → ℂ) := by
  intro h
  obtain ⟨_, ω, η, _, hgrad⟩ := isCPointOfFun_iff.mp h
  exact not_hasAngularGradient_introBidiscFn_one ⟨ω, η, hgrad⟩

end BidiscBPointExample

/-! ### Example 2.8 (`singularitiesSAd.tex:60-64`, `C`-Point on `𝔻²`) -/

section BidiscCPointExample

/-- The rational function
`φ(z) = (-4 z₀ z₁² + z₁² + 3 z₀ z₁ - z₀ + z₁) / (z₁² - z₀ z₁ - z₀ - 3 z₁ + 4)` on `𝔻²` from
Example 2.8 (`singularitiesSAd.tex:60-64`). -/
def amyCPointFn (z : Fin 2 → ℂ) : ℂ :=
  (-4 * z 0 * z 1 ^ 2 + z 1 ^ 2 + 3 * z 0 * z 1 - z 0 + z 1) /
    (z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4)

/-- Definitional formula for `amyCPointFn`. -/
theorem amyCPointFn_def :
    amyCPointFn = fun z : Fin 2 → ℂ ↦
      (-4 * z 0 * z 1 ^ 2 + z 1 ^ 2 + 3 * z 0 * z 1 - z 0 + z 1) /
        (z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4) := by
  unfold amyCPointFn; rfl

/-- Pointwise evaluation of `amyCPointFn`. -/
@[simp] theorem amyCPointFn_apply (z : Fin 2 → ℂ) :
    amyCPointFn z =
      (-4 * z 0 * z 1 ^ 2 + z 1 ^ 2 + 3 * z 0 * z 1 - z 0 + z 1) /
        (z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4) :=
  congrFun amyCPointFn_def z

private lemma amyCPoint_A_gt_B {b : ℂ} (hb : ‖b‖ < 1) :
    ‖(1 : ℂ) + b‖ < ‖(4 : ℂ) - 3 * b + b ^ 2‖ := by
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hid : Complex.normSq ((4 : ℂ) - 3 * b + b ^ 2) - Complex.normSq ((1 : ℂ) + b) =
      4 * (1 - Complex.normSq b) +
        (4 * (1 - b.re) - (3 / 4 : ℝ) * (1 - Complex.normSq b)) ^ 2 +
        (7 / 16 : ℝ) * (1 - Complex.normSq b) ^ 2 := by
    simp only [Complex.normSq_apply, sq, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      re_ofNat, im_ofNat, one_re, one_im]
    ring
  have h1b : 0 < 1 - Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
  nlinarith [sq_nonneg (4 * (1 - b.re) - (3 / 4 : ℝ) * (1 - Complex.normSq b)),
    sq_nonneg (1 - Complex.normSq b)]

private lemma amyCPoint_den_ne_zero {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) :
    b ^ 2 - a * b - a - 3 * b + 4 ≠ 0 := fun h0 ↦ by
  have heq : (4 : ℂ) - 3 * b + b ^ 2 = a * (1 + b) := by linear_combination h0
  have hle : ‖a * (1 + b)‖ ≤ ‖(1 : ℂ) + b‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha
  linarith [amyCPoint_A_gt_B hb, heq ▸ hle]

private lemma amyCPoint_norm_le_one_of_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    ‖amyCPointFn ![a, b]‖ ≤ 1 := by
  rw [amyCPointFn_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_div]
  rw [div_le_one (norm_pos_iff.mpr (amyCPoint_den_ne_zero ha.le hb))]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  let Z : ℂ := ((1 + Complex.normSq b : ℝ) : ℂ) - b + star b
  have hns_a : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  have hid : Complex.normSq (b ^ 2 - a * b - a - 3 * b + 4) -
      Complex.normSq (-4 * a * b ^ 2 + b ^ 2 + 3 * a * b - a + b) =
      (1 - Complex.normSq b) *
        (16 * (1 - b.re + Complex.normSq b) - 8 * (star a * Z).re) := by
    simp only [Z, Complex.normSq_apply, sq, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      neg_re, neg_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, Complex.star_def, conj_re, conj_im]
    linear_combination
      -(16 * (b.re * b.re + b.im * b.im) ^ 2 - 24 * b.re * (b.re * b.re + b.im * b.im) +
        16 * b.re ^ 2 - 8 * b.re) * hns_a
  have hZ_bound : ‖Z‖ ≤ 2 * (1 - b.re + Complex.normSq b) := by
    have hpos : 0 ≤ 2 * (1 - b.re + Complex.normSq b) := by
      linarith [(Complex.re_le_norm b).trans hb.le, Complex.normSq_nonneg b]
    refine (sq_le_sq₀ (norm_nonneg Z) hpos).mp ?_
    rw [← Complex.normSq_eq_norm_sq]
    have hdiff : (2 * (1 - b.re + Complex.normSq b)) ^ 2 - Complex.normSq Z =
        2 * (2 * (1 - b.re) - (1 - Complex.normSq b)) ^ 2 + (1 - Complex.normSq b) ^ 2 := by
      simp only [Z, Complex.normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im,
        Complex.star_def, conj_re, conj_im]
      ring
    nlinarith [sq_nonneg (2 * (1 - b.re) - (1 - Complex.normSq b)),
      sq_nonneg (1 - Complex.normSq b)]
  have hcs : (star a * Z).re ≤ 2 * (1 - b.re + Complex.normSq b) :=
    (Complex.re_le_norm _).trans <| by rw [norm_mul, norm_star, ha, one_mul]; exact hZ_bound
  have h1b : 0 ≤ 1 - Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
  linarith [mul_nonneg h1b (by linarith : 0 ≤ 16 * (1 - b.re + Complex.normSq b) -
    8 * (star a * Z).re)]

/-- `amyCPointFn` is a Schur function on `polydisc 2` (Example 2.8). -/
theorem isSchurOn_amyCPointFn : IsSchurOn (polydisc 2) amyCPointFn := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have h0 : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ z 0) (polydisc 2) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiable.differentiableOn
    have h1 : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ z 1) (polydisc 2) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiable.differentiableOn
    exact differentiableOn_polydisc_div
      (((((h0.const_mul (-4 : ℂ)).mul (h1.pow 2)).add (h1.pow 2)).add
        ((h0.const_mul (3 : ℂ)).mul h1)).sub h0 |>.add h1)
      (((((h1.pow 2).sub (h0.mul h1)).sub h0).sub (h1.const_mul 3)).add (differentiableOn_const 4))
      fun z hz ↦ amyCPoint_den_ne_zero (mem_polydisc.mp hz 0).le (mem_polydisc.mp hz 1)
  · have hb : ‖z 1‖ < 1 := mem_polydisc.mp hz 1
    let f : ℂ → ℂ := fun a ↦ amyCPointFn ![a, z 1]
    have hdiff_cl : DifferentiableOn ℂ f (closedBall (0 : ℂ) 1) := by
      have hid : DifferentiableOn ℂ (fun a : ℂ ↦ a) (closedBall (0 : ℂ) 1) := differentiableOn_id
      have hc : DifferentiableOn ℂ (fun _ : ℂ ↦ z 1) (closedBall (0 : ℂ) 1) :=
        differentiableOn_const _
      have hf_eq : f = fun a ↦
          (-4 * a * z 1 ^ 2 + z 1 ^ 2 + 3 * a * z 1 - a + z 1) /
            (z 1 ^ 2 - a * z 1 - a - 3 * z 1 + 4) := funext fun a ↦ by simp [f, amyCPointFn_apply]
      rw [hf_eq]
      exact (((((hid.const_mul (-4 : ℂ)).mul (hc.pow 2)).add (hc.pow 2)).add
          ((hid.const_mul (3 : ℂ)).mul hc)).sub hid |>.add hc).div
        (((((hc.pow 2).sub (hid.mul hc)).sub hid).sub (hc.const_mul 3)).add
          (differentiableOn_const 4))
        fun a ha ↦ amyCPoint_den_ne_zero (mem_closedBall_zero_iff.mp ha) hb
    have hdc : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
      ⟨hdiff_cl.mono ball_subset_closedBall,
        by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hdiff_cl.continuousOn⟩
    have hfront : ∀ a ∈ frontier (ball (0 : ℂ) 1), ‖f a‖ ≤ 1 := fun a ha ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at ha
      exact amyCPoint_norm_le_one_of_unit ha hb
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfront
      (by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
          exact (mem_polydisc.mp hz 0).le)
    have hvec : ![z 0, z 1] = z := by ext j; fin_cases j <;> rfl
    simpa [f, hvec] using hle

/-- `amyCPointFn` belongs to the bidisc Schur--Agler class `SA₂`. -/
theorem isSchurAgler_amyCPointFn : IsSchurAgler.{u} amyCPointFn :=
  isSchurOn_amyCPointFn.isSchurAgler_two

private lemma amyCPointFn_radial {r : ℝ} (hr : r ≠ 1) :
    amyCPointFn ((r : ℂ) • (1 : Fin 2 → ℂ)) = ((r ^ 2 : ℝ) : ℂ) := by
  rw [amyCPointFn_apply]
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 :=
    fun h ↦ hr (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Complex.ofReal_pow,
    show (r : ℂ) ^ 2 - (r : ℂ) * (r : ℂ) - (r : ℂ) - 3 * (r : ℂ) + 4 = 4 * (1 - (r : ℂ)) by ring,
    show -4 * (r : ℂ) * (r : ℂ) ^ 2 + (r : ℂ) ^ 2 + 3 * (r : ℂ) * (r : ℂ) - (r : ℂ) + (r : ℂ) =
      (r : ℂ) ^ 2 * (4 * (1 - (r : ℂ))) by ring]
  exact mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) h1r)

/-- `(1, 1)` is a `C`-point for `amyCPointFn` with boundary value `1` and angular gradient `(0, 2)`
(Example 2.8, `singularitiesSAd.tex:60-64`). -/
theorem isCPointOfFun_amyCPointFn_one : IsCPointOfFun amyCPointFn (1 : Fin 2 → ℂ) := by
  have hcara : IsCarapoint amyCPointFn (1 : Fin 2 → ℂ) := by
    rw [isCarapoint_iff_isBPoint]
    obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial one_mem_polydiscBoundary_two)
    refine isBPoint_iff.mpr ⟨isSchurOn_amyCPointFn, one_mem_polydiscBoundary_two, _, 2, hz_pol,
      hz_lim, fun n ↦ ?_⟩
    obtain ⟨hr0, hr1⟩ := radial_one_sub_bounds n
    let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    rw [juliaQuotient_apply, amyCPointFn_radial hr1.ne, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg r), norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      norm_eq_one_of_mem_polydiscBoundary one_mem_polydiscBoundary_two, mul_one,
      show (1 - r ^ 2) / (1 - r) = 1 + r by field_simp [h1r]; ring]
    linarith
  let η : Fin 2 → ℂ := ![0, 2]
  have hgrad : HasAngularGradient amyCPointFn (1 : Fin 2 → ℂ) 1 η := by
    refine hasAngularGradient_iff.mpr ⟨norm_one, hasNTLimit_iff.mpr fun S hS ↦ ?_⟩
    obtain ⟨hsub, _, c, hc, hbd⟩ := isNTApproach_iff.mp hS
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hupper : Tendsto (fun z : Fin 2 → ℂ ↦ 2 * c * ‖z - 1‖) (𝓝[S] 1) (𝓝 0) := by
      have h1 : Tendsto (fun z : Fin 2 → ℂ ↦ ‖z - 1‖) (𝓝[S] 1) (𝓝 0) := by
        simpa using (((tendsto_id (x := 𝓝 (1 : Fin 2 → ℂ))).mono_left nhdsWithin_le_nhds).sub
          (tendsto_const_nhds (x := (1 : Fin 2 → ℂ)))).norm
      simpa using h1.const_mul (2 * c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    have hball : ball (1 : Fin 2 → ℂ) (1 / c) ∈ 𝓝[S] 1 :=
      nhdsWithin_le_nhds (ball_mem_nhds 1 (one_div_pos.mpr hc))
    filter_upwards [self_mem_nhdsWithin, hball] with z hz hzb
    have hz_pol : z ∈ polydisc 2 := hsub hz
    have hnorm_lt : ‖z - 1‖ < 1 / c := by simpa [dist_eq_norm] using mem_ball.mp hzb
    have hzne1 : z ≠ 1 := fun h ↦ by have := mem_polydisc.mp hz_pol 0; simp [h] at this
    have hnorm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne1)
    set u : ℂ := 1 - z 0; set v : ℂ := 1 - z 1
    have hu_le : ‖u‖ ≤ ‖z - 1‖ := by rw [norm_sub_rev]; exact norm_le_pi_norm (z - 1) 0
    have hv_le : ‖v‖ ≤ ‖z - 1‖ := by rw [norm_sub_rev]; exact norm_le_pi_norm (z - 1) 1
    have hden_eq : z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4 = 2 * u + 2 * v - u * v + v ^ 2 := by
      dsimp [u, v]; ring
    have hden_ne : z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4 ≠ 0 :=
      amyCPoint_den_ne_zero (mem_polydisc.mp hz_pol 0).le (mem_polydisc.mp hz_pol 1)
    have hdiff_eq : amyCPointFn z - 1 - ∑ j : Fin 2, η j * (z j - (1 : Fin 2 → ℂ) j) =
        (2 * v ^ 2 * (u + v)) / (z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4) := by
      rw [amyCPointFn_apply, Fin.sum_univ_two]
      simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply, zero_mul, zero_add]
      rw [sub_sub, eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
      dsimp [u, v]; ring
    have hre_u : 1 - ‖z‖ ≤ u.re := by
      dsimp [u]; simp; linarith [Complex.re_le_norm (z 0), norm_le_pi_norm z 0]
    have hre_v : 1 - ‖z‖ ≤ v.re := by
      dsimp [v]; simp; linarith [Complex.re_le_norm (z 1), norm_le_pi_norm z 1]
    have hre_rem : -(-u * v + v ^ 2).re ≤ 2 * ‖z - 1‖ ^ 2 := by
      have hrem : ‖-u * v + v ^ 2‖ ≤ 2 * ‖z - 1‖ ^ 2 := by
        calc ‖-u * v + v ^ 2‖ ≤ ‖-u * v‖ + ‖v ^ 2‖ := norm_add_le _ _
          _ = ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by simp [norm_pow]
          _ ≤ ‖z - 1‖ * ‖z - 1‖ + ‖z - 1‖ ^ 2 := add_le_add
              (mul_le_mul hu_le hv_le (norm_nonneg _) (norm_nonneg _))
              ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv_le)
          _ = 2 * ‖z - 1‖ ^ 2 := by ring
      have h2 : (u * v - v ^ 2).re ≤ ‖u * v - v ^ 2‖ := Complex.re_le_norm _
      rw [show u * v - v ^ 2 = -(-u * v + v ^ 2) by ring, norm_neg] at h2
      have h1 : -(-u * v + v ^ 2).re = (-( -u * v + v ^ 2)).re := by simp
      linarith
    have hden_ge : (2 / c) * ‖z - 1‖ ≤ ‖z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4‖ := by
      rw [hden_eq]
      refine le_trans ?_ (Complex.re_le_norm _)
      have hsplit : (2 * u + 2 * v - u * v + v ^ 2).re =
          2 * u.re + 2 * v.re + (-u * v + v ^ 2).re := by simp; ring
      have h1z : ‖z - 1‖ / c ≤ 1 - ‖z‖ := (div_le_iff₀ hc).mpr (by linarith [hbd z hz])
      have hlt2 : 2 * ‖z - 1‖ ^ 2 ≤ (2 / c) * ‖z - 1‖ := by
        have hcm : ‖z - 1‖ * c ≤ 1 := ((lt_div_iff₀ hc).mp hnorm_lt).le
        rw [show (2 / c) * ‖z - 1‖ = (2 * ‖z - 1‖) / c by ring, le_div_iff₀ hc]
        nlinarith
      have h4 : (2 / c) * ‖z - 1‖ + (2 / c) * ‖z - 1‖ ≤ 2 * u.re + 2 * v.re := by
        have : (2 / c) * ‖z - 1‖ + (2 / c) * ‖z - 1‖ = 4 * (‖z - 1‖ / c) := by ring
        linarith
      linarith
    have hnum_le : ‖2 * v ^ 2 * (u + v)‖ ≤ 4 * ‖z - 1‖ ^ 3 := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow]
      have hprod := mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv_le)
        ((norm_add_le u v).trans (by linarith : ‖u‖ + ‖v‖ ≤ 2 * ‖z - 1‖))
        (norm_nonneg _) (sq_nonneg _)
      nlinarith
    rw [hdiff_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_div, div_le_iff₀ (mul_pos (norm_pos_iff.mpr hden_ne) hnorm_pos)]
    calc ‖2 * v ^ 2 * (u + v)‖ ≤ 4 * ‖z - 1‖ ^ 3 := hnum_le
      _ = 2 * c * ‖z - 1‖ * ((2 / c) * ‖z - 1‖ * ‖z - 1‖) := by field_simp [hc.ne']; ring
      _ ≤ 2 * c * ‖z - 1‖ * (‖z 1 ^ 2 - z 0 * z 1 - z 0 - 3 * z 1 + 4‖ * ‖z - 1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden_ge hnorm_pos.le)
            (by positivity)
  exact isCPointOfFun_iff.mpr
    ⟨hcara, 1, η, hgrad.hasNTLimit one_mem_polydiscBoundary_two, hgrad⟩

end BidiscCPointExample

end Papers.arxiv_2508_13742
