module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2505_01975.WeakCompactness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linearized State-Transition Flow, First Variations, and Costate Variational Calculus

This module establishes the variational calculus shared by the Pontryagin optimality proofs in
Eldesoukey, Abdelgalil, and Georgiou, *Collective steering: Tracer-informed dynamics*
(`arXiv:2505.01975v2`): the linearized state-transition flow, Duhamel's variation-of-constants
formula, quantitative Lipschitz and quadratic remainder bounds, strict Fréchet differentiability of
the terminal state-transition map on finite-dimensional perturbation spaces, first variations of
fixed-weight and state-dependent quadratic action integrals, costate integration by parts,
$L^2([0, 1])$ Du Bois-Reymond lemmas, and linear Lagrange multiplier existence. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».linStateTransition`,
  `Papers.«arxiv-2505.01975».linStateTransitionEndCLM`:
  linearized state-transition flow and continuous linear endpoint differential.
* `Papers.«arxiv-2505.01975».stateTransition_eq_add_mul_intervalIntegral`,
  `Papers.«arxiv-2505.01975».exists_lipschitz_and_quad_remainder_stateTransition_of_affine`,
  `Papers.«arxiv-2505.01975».hasStrictFDerivAt_stateTransition_one_of_affine`:
  Duhamel identity, quantitative remainder bounds, and strict Fréchet differentiability of
  $p \mapsto \Phi(K_0 + \delta K(p))_1$ at `0`.
* `Papers.«arxiv-2505.01975».hasDerivAt_integral_trace_quad_fixed`,
  `Papers.«arxiv-2505.01975».hasDerivAt_integral_trace_stateTransition_quad`:
  first variations of the fixed-weight and state-dependent action integrals.
* `Papers.«arxiv-2505.01975».trace_terminal_mul_linStateTransition_eq_integral`,
  `Papers.«arxiv-2505.01975».ae_eq_zero_of_integral_trace_transpose_mul_eq_zero`,
  `Papers.«arxiv-2505.01975».ae_eq_transpose_of_integral_trace_skew_mul_eq_zero`,
  `Papers.«arxiv-2505.01975».exists_linear_multiplier_of_ker_le`:
  costate integration by parts, $L^2$ Du Bois-Reymond lemmas, and linear Lagrange multipliers.

## Source correspondence

* Section III.A (`\label{sec:problem1}`, lines 328–391 of `main.tex`):
  Pontryagin optimality infrastructure (`\label{prop:proptracer}`).
* Section III.B (`\label{sec:problem 2}`, lines 511–569 of `main.tex`):
  Pontryagin optimality infrastructure (`\label{thm:existence-of-solutions-problem-2}`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius NNReal Papers.arxiv_2505_01975.Frobenius
  Topology

namespace Papers.arxiv_2505_01975

section LinearizedStateTransition

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) : ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Linearized state-transition response on `[0, 1]` at nominal gain `K₀` in direction `Δ`. -/
noncomputable def linStateTransition {n : ℕ} (K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  stateTransition K₀ t * ∫ s in (0 : ℝ)..t, (stateTransition K₀ s)⁻¹ * Δ s * stateTransition K₀ s

theorem linStateTransition_def {n : ℕ} (K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    linStateTransition K₀ Δ t = stateTransition K₀ t *
      ∫ s in (0 : ℝ)..t, (stateTransition K₀ s)⁻¹ * Δ s * stateTransition K₀ s := rfl

@[simp, grind =]
theorem linStateTransition_zero {n : ℕ} (K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    linStateTransition K₀ Δ 0 = 0 := by simp [linStateTransition]

@[simp]
theorem linStateTransition_zero_right {n : ℕ} (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    linStateTransition K₀ 0 t = 0 := by simp [linStateTransition]

private lemma integrableOn_conj_stateTransition {n : ℕ}
    {K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΔ : IntegrableOn Δ (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun s ↦ (stateTransition K₀ s)⁻¹ * Δ s * stateTransition K₀ s)
      (Icc (0 : ℝ) 1) := by
  have hinv_cont : ContinuousOn (fun s ↦ (stateTransition K₀ s)⁻¹) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_inv_stateTransition K₀).continuousOn
  exact integrableOn_matrix_mul_right_of_continuousOn
    (integrableOn_matrix_mul_left_of_continuousOn hinv_cont hΔ)
    (continuousOn_stateTransition (K := K₀))

/-- Absolute continuity of `linStateTransition K₀ Δ` on `[0, 1]` for integrable `Δ`. -/
theorem absolutelyContinuousOnInterval_linStateTransition {n : ℕ}
    {K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΔ : IntegrableOn Δ (Icc (0 : ℝ) 1)) :
    AbsolutelyContinuousOnInterval (linStateTransition K₀ Δ) 0 1 := by
  have hg_ii := intervalIntegrable_sub_Icc
    (integrableOn_conj_stateTransition (K₀ := K₀) hΔ) (right_mem_Icc.mpr zero_le_one)
  have hint_ac := hg_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hmul_c1 : ContDiff ℝ 1
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
    (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n) (r := Fin n)).contDiff
  exact ((absolutelyContinuousOnInterval_stateTransition
    (K := K₀)).prodMk hint_ac).comp_of_contDiffAt
    (φ := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2)
    fun _ _ ↦ hmul_c1.contDiffAt

/-- Continuity of `linStateTransition K₀ Δ` on `[0, 1]` for integrable `Δ`. -/
theorem continuousOn_linStateTransition {n : ℕ}
    {K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΔ : IntegrableOn Δ (Icc (0 : ℝ) 1)) :
    ContinuousOn (linStateTransition K₀ Δ) (Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using
    (absolutelyContinuousOnInterval_linStateTransition (K₀ := K₀) hΔ).continuousOn

/-- Almost-everywhere linear variational ODE satisfied by `linStateTransition K₀ Δ` on `[0, 1]`. -/
theorem ae_hasDerivAt_linStateTransition {n : ℕ} {K₀ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK₀ : IntegrableOn K₀ (Icc (0 : ℝ) 1)) (hΔ : IntegrableOn Δ (Icc (0 : ℝ) 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (linStateTransition K₀ Δ)
        (K₀ t * linStateTransition K₀ Δ t + Δ t * stateTransition K₀ t) t := by
  set g : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ (stateTransition K₀ s)⁻¹ * Δ s * stateTransition K₀ s
  have hg_ii := intervalIntegrable_sub_Icc
    (integrableOn_conj_stateTransition (K₀ := K₀) hΔ) (right_mem_Icc.mpr zero_le_one)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_stateTransition hK₀),
    hg_ii.ae_hasDerivAt_integral] with t hdΦ hdg ht
  refine (hasDerivAt_matrix_mul (hdΦ ht)
    (hdg (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht) 0 left_mem_uIcc)).congr_deriv ?_
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition K₀ ht)
  have hcancel : stateTransition K₀ t * g t = Δ t * stateTransition K₀ t := by
    calc stateTransition K₀ t * ((stateTransition K₀ t)⁻¹ * Δ t * stateTransition K₀ t)
      _ = (stateTransition K₀ t * (stateTransition K₀ t)⁻¹) * (Δ t * stateTransition K₀ t) := by
          simp only [Matrix.mul_assoc]
      _ = Δ t * stateTransition K₀ t := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hcancel, linStateTransition_def, Matrix.mul_assoc]

theorem linStateTransition_add {n : ℕ} (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {Δ₁ Δ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΔ₁ : IntegrableOn Δ₁ (Icc (0 : ℝ) 1))
    (hΔ₂ : IntegrableOn Δ₂ (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    linStateTransition K₀ (fun s ↦ Δ₁ s + Δ₂ s) t =
      linStateTransition K₀ Δ₁ t + linStateTransition K₀ Δ₂ t := by
  have hi1 := intervalIntegrable_sub_Icc (integrableOn_conj_stateTransition (K₀ := K₀) hΔ₁) ht
  have hi2 := intervalIntegrable_sub_Icc (integrableOn_conj_stateTransition (K₀ := K₀) hΔ₂) ht
  simp only [linStateTransition_def, Matrix.mul_add, Matrix.add_mul]
  rw [intervalIntegral.integral_add hi1 hi2, Matrix.mul_add]

theorem linStateTransition_smul {n : ℕ} (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (Δ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    linStateTransition K₀ (fun s ↦ c • Δ s) t = c • linStateTransition K₀ Δ t := by
  simp only [linStateTransition_def, Matrix.mul_smul, Matrix.smul_mul,
    intervalIntegral.integral_smul]

theorem linStateTransition_sub {n : ℕ} (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {Δ₁ Δ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΔ₁ : IntegrableOn Δ₁ (Icc (0 : ℝ) 1))
    (hΔ₂ : IntegrableOn Δ₂ (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    linStateTransition K₀ (fun s ↦ Δ₁ s - Δ₂ s) t =
      linStateTransition K₀ Δ₁ t - linStateTransition K₀ Δ₂ t := by
  have hi1 := intervalIntegrable_sub_Icc (integrableOn_conj_stateTransition (K₀ := K₀) hΔ₁) ht
  have hi2 := intervalIntegrable_sub_Icc (integrableOn_conj_stateTransition (K₀ := K₀) hΔ₂) ht
  simp only [linStateTransition_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [intervalIntegral.integral_sub hi1 hi2, Matrix.mul_sub]

/-- **Exact Duhamel variation-of-constants formula for `stateTransition`.** -/
theorem stateTransition_eq_add_mul_intervalIntegral {n : ℕ} {K₀ K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK₀ : IntegrableOn K₀ (Icc (0 : ℝ) 1)) (hK : IntegrableOn K (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stateTransition K t = stateTransition K₀ t + stateTransition K₀ t *
      ∫ s in (0 : ℝ)..t, (stateTransition K₀ s)⁻¹ * (K s - K₀ s) * stateTransition K s := by
  set Φ₀ := stateTransition K₀; set Φ := stateTransition K
  set Q : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Φ₀ s)⁻¹ * Φ s
  set g : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Φ₀ s)⁻¹ * (K s - K₀ s) * Φ s
  have hmul_c1 : ContDiff ℝ 1
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
    (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n) (r := Fin n)).contDiff
  have hQ_ac : AbsolutelyContinuousOnInterval Q 0 1 :=
    ((absolutelyContinuousOnInterval_inv_stateTransition K₀).prodMk
      (absolutelyContinuousOnInterval_stateTransition (K := K))).comp_of_contDiffAt
      (φ := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2)
      fun _ _ ↦ hmul_c1.contDiffAt
  have hinv_cont : ContinuousOn (fun s ↦ (Φ₀ s)⁻¹) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_inv_stateTransition K₀).continuousOn
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) := integrableOn_matrix_mul_right_of_continuousOn
    (integrableOn_matrix_mul_left_of_continuousOn hinv_cont (hK.sub hK₀))
    (continuousOn_stateTransition (K := K))
  have hQ_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt Q (g s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_inv_stateTransition hK₀),
      (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_stateTransition hK)]
      with s hd_inv hd_Φ hs
    refine (hasDerivAt_matrix_mul (hd_inv hs) (hd_Φ hs)).congr_deriv ?_
    ext i j; simp [g, Φ₀, Φ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; ring
  have hQ_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hg_int).mp ⟨hQ_ac, hQ_ae⟩ t ht
  have hQ0 : Q 0 = 1 := by simp [Q, Φ₀, Φ]
  rw [hQ0] at hQ_eq
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition K₀ ht)
  calc Φ t
    _ = Φ₀ t * Q t := by
        dsimp [Q]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    _ = Φ₀ t + Φ₀ t * ∫ s in (0 : ℝ)..t, g s := by rw [hQ_eq, Matrix.mul_add, Matrix.mul_one]

private lemma exists_l2_and_l1_bound_of_linear_finiteDimensional {p q : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin p) (Fin q) ℝ)} (hδK : ∀ x, IsSquareIntegrableOn (δK x)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x : P, ∫ t in (0 : ℝ)..1, ‖δK x t‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2) ∧
      (∀ x : P, ∫ t in (0 : ℝ)..1, ‖δK x t‖ ≤ C * ‖x‖) := by
  let b := Module.finBasis ℝ P
  let L_coord := b.equivFun.toLinearMap.toContinuousLinearMap
  let g : ℝ → ℝ := fun t ↦ ∑ i : Fin (Module.finrank ℝ P), ‖δK (b i) t‖
  have hg_memLp : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hδK (b i)).norm
  have hg_sq_int : IntegrableOn (fun t ↦ g t ^ 2) (Icc (0 : ℝ) 1) := by
    refine Integrable.congr
      ((memLp_two_iff_integrable_sq_norm hg_memLp.aestronglyMeasurable).mp hg_memLp)
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hg_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
    rw [← integral_Icc_eq_intervalIntegral zero_le_one]; exact integral_nonneg fun t ↦ sq_nonneg _
  set S_g : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2)
  set C : ℝ := ‖L_coord‖ * S_g
  have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hS_g_sq : S_g ^ 2 = ∫ t in (0 : ℝ)..1, g t ^ 2 := Real.sq_sqrt hg_int_nn
  have hpt : ∀ (x : P) (t : ℝ), ‖δK x t‖ ≤ (‖L_coord‖ * ‖x‖) * g t := fun x t ↦ by
    have hδ_sum : δK x t = ∑ i : Fin (Module.finrank ℝ P), b.equivFun x i • δK (b i) t := by
      conv_lhs => rw [(b.sum_equivFun x).symm]
      rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    rw [hδ_sum]
    calc ‖∑ i, b.equivFun x i • δK (b i) t‖
      _ ≤ ∑ i, |b.equivFun x i| * ‖δK (b i) t‖ := by
          simpa [norm_smul] using norm_sum_le Finset.univ (fun i ↦ b.equivFun x i • δK (b i) t)
      _ ≤ ∑ i, (‖L_coord‖ * ‖x‖) * ‖δK (b i) t‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            ((norm_le_pi_norm (L_coord x) i).trans (L_coord.le_opNorm x)) (norm_nonneg _)
      _ = (‖L_coord‖ * ‖x‖) * g t := by rw [← Finset.mul_sum]
  have hl2 : ∀ x : P, ∫ t in (0 : ℝ)..1, ‖δK x t‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hi1 := intervalIntegrable_sub_Icc (hδK x).integrableOn_norm_sq h1_mem
    have hi2 := (intervalIntegrable_sub_Icc hg_sq_int h1_mem).const_mul ((‖L_coord‖ * ‖x‖) ^ 2)
    have hmono : ∫ t in (0 : ℝ)..1, ‖δK x t‖ ^ 2 ≤
        (‖L_coord‖ * ‖x‖) ^ 2 * ∫ t in (0 : ℝ)..1, g t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun t _ ↦ by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpt x t) 2
    exact hmono.trans_eq (by dsimp [C]; rw [← hS_g_sq]; ring)
  exact ⟨C, hC_nn, hl2, fun x ↦ ((intervalIntegral_norm_le_sqrt (hδK x)).trans
    (Real.sqrt_le_sqrt (hl2 x))).trans_eq
    (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hC_nn (norm_nonneg x))])⟩

/-- Continuous linear endpoint derivative `p ↦ linStateTransition K₀ (δK p) 1` on a
finite-dimensional real normed space `P`. -/
noncomputable def linStateTransitionEndCLM {n : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)) : P →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (∑ i : Fin (Module.finrank ℝ P),
    ((Module.finBasis ℝ P).coord i).smulRight
      (linStateTransition K₀ (δK (Module.finBasis ℝ P i)) 1)).toContinuousLinearMap

theorem linStateTransitionEndCLM_def {n : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)) :
    linStateTransitionEndCLM K₀ δK = (∑ i : Fin (Module.finrank ℝ P),
      ((Module.finBasis ℝ P).coord i).smulRight
        (linStateTransition K₀ (δK (Module.finBasis ℝ P i)) 1)).toContinuousLinearMap := rfl

@[grind =]
theorem linStateTransitionEndCLM_apply {n : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)}
    (hδK : ∀ p, IsSquareIntegrableOn (δK p)) (p : P) :
    linStateTransitionEndCLM K₀ δK p = linStateTransition K₀ (δK p) 1 := by
  let b := Module.finBasis ℝ P
  have hp : p = ∑ i : Fin (Module.finrank ℝ P), b.coord i p • b i := (b.sum_repr p).symm
  have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ P))) (c : Fin (Module.finrank ℝ P) → ℝ),
      linStateTransition K₀ (δK (∑ i ∈ s, c i • b i)) 1 =
        ∑ i ∈ s, c i • linStateTransition K₀ (δK (b i)) 1 := by
    classical intro s c; induction s using Finset.induction_on with
    | empty => simp [map_zero]
    | @insert a s ha ih =>
        have hsum_eq : δK (∑ i ∈ insert a s, c i • b i) =
            fun t ↦ c a • δK (b a) t + δK (∑ i ∈ s, c i • b i) t := by
          rw [Finset.sum_insert ha, map_add, map_smul]; rfl
        rw [hsum_eq, linStateTransition_add K₀ ((hδK (b a)).const_smul (c a)).integrableOn
          (hδK (∑ i ∈ s, c i • b i)).integrableOn (right_mem_Icc.mpr zero_le_one),
          linStateTransition_smul, ih, Finset.sum_insert ha]
  dsimp [linStateTransitionEndCLM]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [← hlin Finset.univ (fun i ↦ b.coord i p), ← hp]

@[simp]
theorem linStateTransitionEndCLM_apply_memLp {n : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)}
    (hδK : ∀ p, MemLp (δK p) 2 (volume.restrict (Icc (0 : ℝ) 1))) (p : P) :
    linStateTransitionEndCLM K₀ δK p = linStateTransition K₀ (δK p) 1 :=
  linStateTransitionEndCLM_apply K₀ (fun q ↦ isSquareIntegrableOn_iff.mpr (hδK q)) p

/-- **Quantitative Lipschitz and second-order Fréchet remainder bounds on `[0, 1]`** for
`stateTransition (K₀ + δK p)` on the closed unit ball of `P`. -/
theorem exists_lipschitz_and_quad_remainder_stateTransition_of_affine {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)} (hδK : ∀ p, IsSquareIntegrableOn (δK p)) :
    ∃ C_lip C_rem : ℝ, 0 ≤ C_lip ∧ 0 ≤ C_rem ∧
      (∀ p ∈ Metric.closedBall (0 : P) 1, ∀ q ∈ Metric.closedBall (0 : P) 1,
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖stateTransition (fun s ↦ K₀ s + δK p s) t -
            stateTransition (fun s ↦ K₀ s + δK q s) t‖ ≤ C_lip * ‖p - q‖) ∧
      (∀ p ∈ Metric.closedBall (0 : P) 1, ∀ q ∈ Metric.closedBall (0 : P) 1,
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖stateTransition (fun s ↦ K₀ s + δK p s) t -
            stateTransition (fun s ↦ K₀ s + δK q s) t -
            linStateTransition K₀ (δK (p - q)) t‖ ≤ C_rem * ‖p - q‖ * (‖p‖ + ‖q‖)) := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨C_δ, hC_δ_nn, _, hδ_l1⟩ := exists_l2_and_l1_bound_of_linear_finiteDimensional hδK
  set M₀ : ℝ := ∫ s in (0 : ℝ)..1, ‖K₀ s‖
  set R_Φ : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp (M₀ + C_δ)
  have hR_Φ_nn : 0 ≤ R_Φ := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hK_sq : ∀ p : P, IsSquareIntegrableOn (fun s ↦ K₀ s + δK p s) := fun p ↦ hK₀.add (hδK p)
  have hK_l1_ball : ∀ p ∈ Metric.closedBall (0 : P) 1,
      ∫ s in (0 : ℝ)..1, ‖K₀ s + δK p s‖ ≤ M₀ + C_δ := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hi0 := intervalIntegrable_sub_Icc hK₀.integrableOn_norm h1_mem
    have hi1 := intervalIntegrable_sub_Icc (hδK p).integrableOn_norm h1_mem
    have hi_sum := intervalIntegrable_sub_Icc (hK_sq p).integrableOn_norm h1_mem
    exact ((intervalIntegral.integral_mono_on zero_le_one hi_sum (hi0.add hi1)
      fun s _ ↦ norm_add_le _ _).trans_eq (intervalIntegral.integral_add hi0 hi1)).trans
      ((add_le_add le_rfl ((hδ_l1 p).trans (mul_le_mul_of_nonneg_left hp hC_δ_nn))).trans_eq
        (by ring))
  have hΦ_ball_bdd : ∀ p ∈ Metric.closedBall (0 : P) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖stateTransition (fun s ↦ K₀ s + δK p s) t‖ ≤ R_Φ := fun p hp t ht ↦
    (norm_stateTransition_le_of_integrableOn (hK_sq p).integrableOn ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hK_l1_ball p hp)) (norm_nonneg _))
  set C_lip : ℝ := R_Φ * C_δ * Real.exp (M₀ + C_δ)
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  have hlip : ∀ p ∈ Metric.closedBall (0 : P) 1, ∀ q ∈ Metric.closedBall (0 : P) 1,
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖stateTransition (fun s ↦ K₀ s + δK p s) t -
          stateTransition (fun s ↦ K₀ s + δK q s) t‖ ≤ C_lip * ‖p - q‖ := by
    intro p hp q hq t ht
    set Φ_p := stateTransition (fun s ↦ K₀ s + δK p s)
    set Φ_q := stateTransition (fun s ↦ K₀ s + δK q s)
    have hdiff_cont : ContinuousOn (fun s ↦ ‖Φ_p s - Φ_q s‖) (Icc (0 : ℝ) 1) :=
      ((continuousOn_stateTransition (K := fun s ↦ K₀ s + δK p s)).sub
        (continuousOn_stateTransition (K := fun s ↦ K₀ s + δK q s))).norm
    have hprod_int := (hK_sq p).integrableOn_norm.mul_continuousOn hdiff_cont isCompact_Icc
    have hle : ∀ r ∈ Icc (0 : ℝ) 1, ‖Φ_p r - Φ_q r‖ ≤
        R_Φ * C_δ * ‖p - q‖ + ∫ s in (0 : ℝ)..r, ‖K₀ s + δK p s‖ * ‖Φ_p s - Φ_q s‖ := by
      intro r hr
      have hi_p := intervalIntegrable_sub_Icc ((hK_sq p).mul_continuousOn
        (continuousOn_stateTransition (K := fun s ↦ K₀ s + δK p s))).integrableOn hr
      have hi_q := intervalIntegrable_sub_Icc ((hK_sq q).mul_continuousOn
        (continuousOn_stateTransition (K := fun s ↦ K₀ s + δK q s))).integrableOn hr
      have hdiff_eq : Φ_p r - Φ_q r =
          ∫ s in (0 : ℝ)..r, ((K₀ s + δK p s) * (Φ_p s - Φ_q s) + δK (p - q) s * Φ_q s) := by
        change stateTransition (fun s ↦ K₀ s + δK p s) r -
          stateTransition (fun s ↦ K₀ s + δK q s) r = _
        rw [stateTransition_eq_one_add_intervalIntegral (hK_sq p).integrableOn r hr,
          stateTransition_eq_one_add_intervalIntegral (hK_sq q).integrableOn r hr,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi_p hi_q]
        congr 1; ext s i j
        have hδ_sub : δK (p - q) s = δK p s - δK q s := by rw [map_sub]; rfl
        simp [Φ_p, Φ_q, hδ_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul]; ring
      have hi_n1 := intervalIntegrable_sub_Icc hprod_int hr
      have hi_n2 := (intervalIntegrable_sub_Icc (hδK (p - q)).integrableOn_norm hr).mul_const R_Φ
      rw [hdiff_eq]
      have h1 : ‖∫ s in (0 : ℝ)..r,
          ((K₀ s + δK p s) * (Φ_p s - Φ_q s) + δK (p - q) s * Φ_q s)‖ ≤
          (∫ s in (0 : ℝ)..r, ‖δK (p - q) s‖) * R_Φ +
            (∫ s in (0 : ℝ)..r, ‖K₀ s + δK p s‖ * ‖Φ_p s - Φ_q s‖) := by
        rw [← intervalIntegral.integral_mul_const,
          add_comm (∫ s in (0 : ℝ)..r, ‖δK (p - q) s‖ * R_Φ),
          ← intervalIntegral.integral_add hi_n1 hi_n2]
        exact norm_intervalIntegral_le_of_le hr.1 (hi_n1.add hi_n2) fun s hs ↦
          (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
            ((Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (hΦ_ball_bdd q hq s ⟨hs.1, hs.2.trans hr.2⟩)
                (norm_nonneg _))))
      have hr1 := (intervalIntegral_nonneg_le_one (hδK (p - q)).integrableOn_norm
        (fun _ ↦ norm_nonneg _) hr).trans (hδ_l1 (p - q))
      have h2 := (mul_le_mul_of_nonneg_right hr1 hR_Φ_nn).trans_eq
        (show (C_δ * ‖p - q‖) * R_Φ = R_Φ * C_δ * ‖p - q‖ by ring)
      linarith
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      hdiff_cont (hK_sq p).integrableOn_norm (Eventually.of_forall fun _ ↦ norm_nonneg _) hle t ht
    have hexp_le := (intervalIntegral_nonneg_le_one (hK_sq p).integrableOn_norm
      (fun _ ↦ norm_nonneg _) ht).trans (hK_l1_ball p hp)
    exact (hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
      (by positivity))).trans_eq (by dsimp [C_lip]; ring)
  have hinv_cont : ContinuousOn (fun s ↦ (stateTransition K₀ s)⁻¹) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_inv_stateTransition K₀).continuousOn
  obtain ⟨M_Φ₀, hM_Φ₀_nn, hM_Φ₀⟩ :=
    exists_norm_bound_of_continuousOn_unitInterval (continuousOn_stateTransition (K := K₀))
  obtain ⟨M_inv, hM_inv_nn, hM_inv⟩ := exists_norm_bound_of_continuousOn_unitInterval hinv_cont
  set C_rem : ℝ := M_Φ₀ * M_inv * C_lip * C_δ
  refine ⟨C_lip, C_rem, hC_lip_nn, by positivity, hlip, fun p hp q hq t ht ↦ ?_⟩
  set Φ₀ := stateTransition K₀
  set Φ_p := stateTransition (fun s ↦ K₀ s + δK p s)
  set Φ_q := stateTransition (fun s ↦ K₀ s + δK q s)
  have hΦ_zero : stateTransition (fun s ↦ K₀ s + δK (0 : P) s) = Φ₀ := by
    congr 1; ext s; rw [map_zero, Pi.zero_apply, add_zero]
  have hduh_p := stateTransition_eq_add_mul_intervalIntegral hK₀.integrableOn
    (hK_sq p).integrableOn ht
  have hduh_q := stateTransition_eq_add_mul_intervalIntegral hK₀.integrableOn
    (hK_sq q).integrableOn ht
  simp only [add_sub_cancel_left] at hduh_p hduh_q
  have hi_dp := intervalIntegrable_sub_Icc (((hδK p).continuousOn_mul hinv_cont).mul_continuousOn
    (continuousOn_stateTransition (K := fun s ↦ K₀ s + δK p s))).integrableOn ht
  have hi_dq := intervalIntegrable_sub_Icc (((hδK q).continuousOn_mul hinv_cont).mul_continuousOn
    (continuousOn_stateTransition (K := fun s ↦ K₀ s + δK q s))).integrableOn ht
  have hi_lin := intervalIntegrable_sub_Icc
    (integrableOn_conj_stateTransition (K₀ := K₀) (hδK (p - q)).integrableOn) ht
  have hrem_id : Φ_p t - Φ_q t - linStateTransition K₀ (δK (p - q)) t =
      Φ₀ t * ∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ *
        (δK (p - q) s * (Φ_p s - Φ₀ s) + δK q s * (Φ_p s - Φ_q s)) := by
    change stateTransition (fun s ↦ K₀ s + δK p s) t -
      stateTransition (fun s ↦ K₀ s + δK q s) t - linStateTransition K₀ (δK (p - q)) t = _
    rw [hduh_p, hduh_q, linStateTransition_def]
    have hsub1 : Φ₀ t + (Φ₀ t * ∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ * δK p s * Φ_p s) -
        (Φ₀ t + (Φ₀ t * ∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ * δK q s * Φ_q s)) -
        Φ₀ t * (∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ * δK (p - q) s * Φ₀ s) =
        Φ₀ t * ((∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ * δK p s * Φ_p s) -
          (∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ * δK q s * Φ_q s) -
          (∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ * δK (p - q) s * Φ₀ s)) := by
      rw [add_sub_add_left_eq_sub, ← Matrix.mul_sub, ← Matrix.mul_sub]
    rw [hsub1, ← intervalIntegral.integral_sub hi_dp hi_dq,
      ← intervalIntegral.integral_sub (hi_dp.sub hi_dq) hi_lin]
    congr 2; ext s
    have hδ_sub : δK (p - q) s = δK p s - δK q s := by rw [map_sub]; rfl
    dsimp only [Φ₀, Φ_p, Φ_q]; rw [hδ_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  rw [hrem_id]
  have hlip_p0 : ∀ s ∈ Icc (0 : ℝ) 1, ‖Φ_p s - Φ₀ s‖ ≤ C_lip * ‖p‖ := fun s hs ↦ by
    simpa only [hΦ_zero, sub_zero] using hlip p hp 0 (by simp) s hs
  have hi_m1 := (intervalIntegrable_sub_Icc (hδK (p - q)).integrableOn_norm ht).mul_const
    (C_lip * ‖p‖)
  have hi_m2 := (intervalIntegrable_sub_Icc (hδK q).integrableOn_norm ht).mul_const
    (C_lip * ‖p - q‖)
  have hnorm_int : ‖∫ s in (0 : ℝ)..t, (Φ₀ s)⁻¹ *
      (δK (p - q) s * (Φ_p s - Φ₀ s) + δK q s * (Φ_p s - Φ_q s))‖ ≤
      M_inv * ((C_δ * ‖p - q‖) * (C_lip * ‖p‖) + (C_δ * ‖q‖) * (C_lip * ‖p - q‖)) := by
    have h1 := norm_intervalIntegral_le_of_le ht.1 ((hi_m1.add hi_m2).const_mul M_inv) fun s hs ↦ by
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hb1 := (Matrix.frobenius_norm_mul (δK (p - q) s) (Φ_p s - Φ₀ s)).trans
        (mul_le_mul_of_nonneg_left (hlip_p0 s hs_icc) (norm_nonneg (δK (p - q) s)))
      have hb2 := (Matrix.frobenius_norm_mul (δK q s) (Φ_p s - Φ_q s)).trans
        (mul_le_mul_of_nonneg_left (hlip p hp q hq s hs_icc) (norm_nonneg (δK q s)))
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul (hM_inv s hs_icc) ((norm_add_le _ _).trans (add_le_add hb1 hb2))
          (norm_nonneg _) hM_inv_nn)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_m1 hi_m2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h1
    have hl1_pq := (intervalIntegral_nonneg_le_one (hδK (p - q)).integrableOn_norm
      (fun _ ↦ norm_nonneg _) ht).trans (hδ_l1 (p - q))
    have hl1_q := (intervalIntegral_nonneg_le_one (hδK q).integrableOn_norm
      (fun _ ↦ norm_nonneg _) ht).trans (hδ_l1 q)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hl1_pq (by positivity))
        (mul_le_mul_of_nonneg_right hl1_q (by positivity))) hM_inv_nn)
  exact ((Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul (hM_Φ₀ t ht) hnorm_int (norm_nonneg _) hM_Φ₀_nn)).trans_eq (by dsimp [C_rem]; ring)

/-- **Strict Fréchet differentiability of the terminal state-transition map**
`p ↦ stateTransition (fun t ↦ K₀ t + δK p t) 1` at `0 : P` on any finite-dimensional real normed
space `P`. -/
theorem hasStrictFDerivAt_stateTransition_one_of_affine {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)} (hδK : ∀ p, IsSquareIntegrableOn (δK p)) :
    HasStrictFDerivAt (fun p : P ↦ stateTransition (fun t ↦ K₀ t + δK p t) 1)
      (linStateTransitionEndCLM K₀ δK) 0 := by
  obtain ⟨_, C_rem, _, hC_rem_nn, _, hrem⟩ :=
    exists_lipschitz_and_quad_remainder_stateTransition_of_affine hK₀ hδK
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set r : ℝ := min 1 (c / (2 * (C_rem + 1)))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds ((0 : P), (0 : P)) hr_pos] with pq hpq
  rw [Metric.mem_ball, Prod.dist_eq] at hpq
  have hp_lt : ‖pq.1‖ < r := by simpa using lt_of_le_of_lt (le_max_left _ _) hpq
  have hq_lt : ‖pq.2‖ < r := by simpa using lt_of_le_of_lt (le_max_right _ _) hpq
  have hp_ball : pq.1 ∈ Metric.closedBall (0 : P) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hp_lt.le.trans (min_le_left _ _)
  have hq_ball : pq.2 ∈ Metric.closedBall (0 : P) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hq_lt.le.trans (min_le_left _ _)
  have hsum_le : C_rem * (‖pq.1‖ + ‖pq.2‖) ≤ c := by
    have h2r : ‖pq.1‖ + ‖pq.2‖ ≤ 2 * (c / (2 * (C_rem + 1))) := by
      linarith [min_le_right 1 (c / (2 * (C_rem + 1)))]
    have hc_le : C_rem ≤ C_rem + 1 := le_add_of_nonneg_right zero_le_one
    have hdiv_c : (C_rem + 1) * (2 * (c / (2 * (C_rem + 1)))) = c := by
      field_simp [show C_rem + 1 ≠ 0 by positivity]
    exact ((mul_le_mul hc_le h2r (by positivity) (by positivity))).trans_eq hdiv_c
  rw [linStateTransitionEndCLM_apply K₀ hδK (pq.1 - pq.2)]
  exact ((hrem pq.1 hp_ball pq.2 hq_ball 1 (right_mem_Icc.mpr zero_le_one)).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))

/-- Variant of `hasStrictFDerivAt_stateTransition_one_of_affine` accepting any continuous linear
operator `L_end : P →L[ℝ] Matrix (Fin n) (Fin n) ℝ` agreeing pointwise with
`p ↦ linStateTransition K₀ (δK p) 1`. -/
theorem hasStrictFDerivAt_stateTransition_one_of_affine_of_eq {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)} (hδK : ∀ p, IsSquareIntegrableOn (δK p))
    {L_end : P →L[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ p, L_end p = linStateTransition K₀ (δK p) 1) :
    HasStrictFDerivAt (fun p : P ↦ stateTransition (fun t ↦ K₀ t + δK p t) 1) L_end 0 := by
  have heq : L_end = linStateTransitionEndCLM K₀ δK := by
    ext1 p; rw [hL p, linStateTransitionEndCLM_apply K₀ hδK p]
  rw [heq]; exact hasStrictFDerivAt_stateTransition_one_of_affine hK₀ hδK

end LinearizedStateTransition

/-! ### First Variations of Quadratic Action Integrals -/

section FirstVariations

private lemma hasDerivAt_zero_of_abs_le_norm_sq {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {γ : ℝ → P} {p' : P} (hγ0 : γ 0 = 0) (hγ' : HasDerivAt γ p' 0)
    {q : ℝ → ℝ} (hq0 : q 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᶠ τ in 𝓝 0, |q τ| ≤ C * ‖γ τ‖ ^ 2) : HasDerivAt q 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hdiff := hasDerivAt_iff_isLittleO_nhds_zero.mp hγ'
  simp only [zero_add, hγ0, sub_zero] at hdiff
  have hγ_bound : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖γ τ‖ ≤ (‖p'‖ + 1) * |τ| := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hdiff one_pos] with τ hτ
    rw [one_mul, Real.norm_eq_abs] at hτ
    calc ‖γ τ‖
      _ = ‖(γ τ - τ • p') + τ • p'‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ τ - τ • p'‖ + ‖τ • p'‖ := norm_add_le _ _
      _ ≤ |τ| + |τ| * ‖p'‖ := add_le_add hτ (by rw [norm_smul, Real.norm_eq_abs])
      _ = (‖p'‖ + 1) * |τ| := by ring
  rw [Asymptotics.isLittleO_iff]; intro c hc
  set M : ℝ := ‖p'‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set δ : ℝ := c / ((C + 1) * M ^ 2 + 1)
  have hden_pos : 0 < (C + 1) * M ^ 2 + 1 := by positivity
  filter_upwards [hle, hγ_bound, Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hden_pos)]
    with τ hqτ hγτ hτ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ_ball
  simp only [zero_add, hq0, sub_zero, smul_zero, Real.norm_eq_abs]
  have hγ_sq := (pow_le_pow_left₀ (norm_nonneg _) hγτ 2).trans_eq (mul_pow M |τ| 2)
  have hτ_le : |τ| ≤ δ := hτ_ball.le
  have hdiv_c : ((C + 1) * M ^ 2 + 1) * δ * |τ| = c * |τ| := by
    dsimp [δ]; field_simp [hden_pos.ne']
  calc |q τ|
    _ ≤ (C * M ^ 2 * |τ|) * |τ| :=
        (hqτ.trans (mul_le_mul_of_nonneg_left hγ_sq hC)).trans_eq (by ring)
    _ ≤ (((C + 1) * M ^ 2 + 1) * δ) * |τ| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by nlinarith) hτ_le (abs_nonneg τ) (by positivity)) (abs_nonneg τ)
    _ = c * |τ| := hdiv_c

/-- **First variation of a fixed-weight symmetric quadratic trace integral** along any
differentiable curve `γ : ℝ → P` with `γ 0 = 0` and `HasDerivAt γ p' 0`. -/
theorem hasDerivAt_integral_trace_quad_fixed {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)} (hδK : ∀ p, IsSquareIntegrableOn (δK p))
    {γ : ℝ → P} {p' : P} (hγ0 : γ 0 = 0) (hγ' : HasDerivAt γ p' 0)
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} (hS_cont : ContinuousOn S (Icc (0 : ℝ) 1))
    (hS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (S t).IsSymm) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        ((K₀ t + δK (γ τ) t) * S t * (K₀ t + δK (γ τ) t)ᵀ).trace)
      (∫ t in (0 : ℝ)..1, ((K₀ t * S t)ᵀ * δK p' t).trace) 0 := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨C_δ, _, hl2_δ, _⟩ := exists_l2_and_l1_bound_of_linear_finiteDimensional hδK
  obtain ⟨M_S, hM_S_nn, hM_S⟩ := exists_norm_bound_of_continuousOn_unitInterval hS_cont
  let Ψ₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ K₀ t * S t
  have hΨ₀ : IsSquareIntegrableOn Ψ₀ := hK₀.mul_continuousOn hS_cont
  let ℓ_lin : P →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∫ t in (0 : ℝ)..1, ((Ψ₀ t)ᵀ * δK p t).trace
      map_add' := fun p₁ p₂ ↦ by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_sub_Icc (hΨ₀.integrableOn_trace_transpose_mul (hδK p₁)) h1_mem)
          (intervalIntegrable_sub_Icc (hΨ₀.integrableOn_trace_transpose_mul (hδK p₂)) h1_mem)]
        congr 1; ext t; rw [map_add, Pi.add_apply, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c p ↦ by
        simp only [map_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
          intervalIntegral.integral_smul, RingHom.id_apply] }
  let ℓ : P →L[ℝ] ℝ := ℓ_lin.toContinuousLinearMap
  have hℓ_deriv : HasDerivAt (fun τ ↦ ℓ (γ τ))
      (∫ t in (0 : ℝ)..1, ((K₀ t * S t)ᵀ * δK p' t).trace) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivAt 0 hγ'
  let q : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (δK (γ τ) t * S t * (δK (γ τ) t)ᵀ).trace
  have hq_deriv : HasDerivAt q 0 0 := by
    refine hasDerivAt_zero_of_abs_le_norm_sq hγ0 hγ' (by simp [q, hγ0, map_zero])
      (C := (1 / 2 : ℝ) * M_S * C_δ ^ 2) (by positivity) (Eventually.of_forall fun τ ↦ ?_)
    have hi_norm := (intervalIntegrable_sub_Icc (hδK (γ τ)).integrableOn_norm_sq h1_mem).mul_const
      M_S
    have h1 : |∫ t in (0 : ℝ)..1, (δK (γ τ) t * S t * (δK (γ τ) t)ᵀ).trace| ≤
        (∫ t in (0 : ℝ)..1, ‖δK (γ τ) t‖ ^ 2) * M_S := by
      rw [← Real.norm_eq_abs, ← intervalIntegral.integral_mul_const]
      refine norm_intervalIntegral_le_of_le zero_le_one hi_norm fun t ht ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_trace_quad_le (δK (γ τ) t) (S t)).trans
        (mul_le_mul_of_nonneg_left (hM_S t ht) (sq_nonneg _))
    dsimp [q]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right (hl2_δ (γ τ)) hM_S_nn)) (by positivity)).trans_eq
      (by ring)
  set c₀ : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K₀ t * S t * (K₀ t)ᵀ).trace
  have hcomb : HasDerivAt (fun τ ↦ c₀ + ℓ (γ τ) + q τ)
      (∫ t in (0 : ℝ)..1, ((K₀ t * S t)ᵀ * δK p' t).trace) 0 :=
    (((hasDerivAt_const (0 : ℝ) c₀).add hℓ_deriv).add hq_deriv).congr_deriv (by ring)
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp [c₀, ℓ, ℓ_lin, q, Ψ₀]
  have hi_0 := intervalIntegrable_sub_Icc (hK₀.integrableOn_trace_quad hS_cont) h1_mem
  have hi_1 := intervalIntegrable_sub_Icc (hΨ₀.integrableOn_trace_transpose_mul (hδK (γ τ))) h1_mem
  have hi_2 := intervalIntegrable_sub_Icc ((hδK (γ τ)).integrableOn_trace_quad hS_cont) h1_mem
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1,
      ((K₀ t + δK (γ τ) t) * S t * (K₀ t + δK (γ τ) t)ᵀ).trace =
        (K₀ t * S t * (K₀ t)ᵀ).trace + 2 * ((K₀ t * S t)ᵀ * δK (γ τ) t).trace +
          (δK (γ τ) t * S t * (δK (γ τ) t)ᵀ).trace := by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht; have hsym := (hS_symm t ht).eq
    have hc1 : (K₀ t * S t * (δK (γ τ) t)ᵀ).trace = ((K₀ t * S t)ᵀ * δK (γ τ) t).trace := by
      rw [← Matrix.trace_transpose (K₀ t * S t * (δK (γ τ) t)ᵀ)]
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        Matrix.trace_mul_comm (δK (γ τ) t) (K₀ t * S t)ᵀ
    have hc2 : (δK (γ τ) t * S t * (K₀ t)ᵀ).trace = ((K₀ t * S t)ᵀ * δK (γ τ) t).trace := by
      calc (δK (γ τ) t * S t * (K₀ t)ᵀ).trace
        _ = ((S t * (K₀ t)ᵀ) * δK (γ τ) t).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((K₀ t * S t)ᵀ * δK (γ τ) t).trace := by rw [Matrix.transpose_mul, hsym]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.trace_add]; linarith
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add (hi_0.add (hi_1.const_mul 2)) hi_2,
    intervalIntegral.integral_add hi_0 (hi_1.const_mul 2), intervalIntegral.integral_const_mul]
  ring

private lemma continuousOn_conj_stateTransition {n : ℕ}
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn (fun t ↦ stateTransition K t * S₀ * (stateTransition K t)ᵀ) (Icc (0 : ℝ) 1) :=
  continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_stateTransition (K := K)) (continuousOn_const (c := S₀)))
    ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn
      (continuousOn_stateTransition (K := K)))

/-- Helper bounding the state-dependent perturbation remainder near `τ = 0` via quadratic error. -/
private lemma hasDerivAt_stateTransition_quad_var_rem {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)} (hδK : ∀ p, IsSquareIntegrableOn (δK p))
    {γ : ℝ → P} {p' : P} (hγ0 : γ 0 = 0) (hγ' : HasDerivAt γ p' 0)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsSymm) :
    let Φ₀ := stateTransition K₀
    let W₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (K₀ t)ᵀ * (K₀ t * Φ₀ t * S₀)
    HasDerivAt (fun τ ↦ ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      ((K₀ t + δK (γ τ) t) *
        (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t * S₀ *
          (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t)ᵀ -
          Φ₀ t * S₀ * (Φ₀ t)ᵀ) * (K₀ t + δK (γ τ) t)ᵀ).trace) -
      ∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK (γ τ)) t).trace) 0 0 := by
  intro Φ₀ W₀
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let K_τ (τ : ℝ) (t : ℝ) := K₀ t + δK (γ τ) t
  let Φ_τ (τ : ℝ) := stateTransition (K_τ τ)
  let δB (τ : ℝ) (t : ℝ) := Φ_τ τ t * S₀ * (Φ_τ τ t)ᵀ - Φ₀ t * S₀ * (Φ₀ t)ᵀ
  have hW₀_int : IntegrableOn W₀ (Icc (0 : ℝ) 1) := by
    have hΦS₀ := continuousOn_matrix_mul (continuousOn_stateTransition (K := K₀))
      (continuousOn_const (c := S₀))
    have heq : W₀ = fun t ↦ (K₀ t)ᵀ * (K₀ t * (Φ₀ t * S₀)) := by ext t; simp [W₀, Matrix.mul_assoc]
    rw [heq]; exact integrableOn_matrix_mul_of_sq hK₀.transpose (hK₀.mul_continuousOn hΦS₀)
  have hW₀t_int := ((matrixTransposeCLM (p := Fin n) (q := Fin n)).integrable_comp hW₀_int).congr
    (Eventually.of_forall fun _ ↦ rfl)
  have hW₀_lin_int : ∀ p : P,
      IntegrableOn (fun t ↦ ((W₀ t)ᵀ * linStateTransition K₀ (δK p) t).trace)
        (Icc (0 : ℝ) 1) := fun p ↦
    ((matrixTraceCLM n).integrable_comp (integrableOn_matrix_mul_right_of_continuousOn hW₀t_int
      (continuousOn_linStateTransition (hδK p).integrableOn))).congr
      (Eventually.of_forall fun _ ↦ matrixTraceCLM_apply _)
  obtain ⟨C_δ, _, hl2_δ, _⟩ := exists_l2_and_l1_bound_of_linear_finiteDimensional hδK
  obtain ⟨C_lip, C_rem, hC_lip_nn, hC_rem_nn, hlip, hrem⟩ :=
    exists_lipschitz_and_quad_remainder_stateTransition_of_affine hK₀ hδK
  obtain ⟨M_Φ₀, hM_Φ₀_nn, hM_Φ₀⟩ :=
    exists_norm_bound_of_continuousOn_unitInterval (continuousOn_stateTransition (K := K₀))
  have hγ_ball_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ Metric.closedBall (0 : P) 1 :=
    hγ'.continuousAt.tendsto.eventually (hγ0.symm ▸ Metric.closedBall_mem_nhds (0 : P) zero_lt_one)
  have hΦ_zero : stateTransition (fun s ↦ K₀ s + δK (0 : P) s) = Φ₀ := by
    congr 1; ext s; rw [map_zero, Pi.zero_apply, add_zero]
  have hlin_trace : ∀ (t : ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
      (1 / 2 : ℝ) * (K₀ t * (X * S₀ * (Φ₀ t)ᵀ + Φ₀ t * S₀ * Xᵀ) * (K₀ t)ᵀ).trace =
        ((W₀ t)ᵀ * X).trace := fun t X ↦ by
    have ht1 : (K₀ t * (X * S₀ * (Φ₀ t)ᵀ) * (K₀ t)ᵀ).trace = ((W₀ t)ᵀ * X).trace := by
      calc (K₀ t * (X * S₀ * (Φ₀ t)ᵀ) * (K₀ t)ᵀ).trace
        _ = ((X * S₀ * (Φ₀ t)ᵀ * (K₀ t)ᵀ) * K₀ t).trace := by
            simpa only [Matrix.mul_assoc] using
              Matrix.trace_mul_comm (K₀ t) (X * S₀ * (Φ₀ t)ᵀ * (K₀ t)ᵀ)
        _ = ((S₀ * (Φ₀ t)ᵀ * (K₀ t)ᵀ * K₀ t) * X).trace := by
            simpa only [Matrix.mul_assoc] using
              Matrix.trace_mul_comm X (S₀ * (Φ₀ t)ᵀ * (K₀ t)ᵀ * K₀ t)
        _ = ((W₀ t)ᵀ * X).trace := by
            simp only [W₀, Matrix.transpose_mul, Matrix.transpose_transpose, hS₀.eq,
              Matrix.mul_assoc]
    have ht2 : (K₀ t * (Φ₀ t * S₀ * Xᵀ) * (K₀ t)ᵀ).trace =
        (K₀ t * (X * S₀ * (Φ₀ t)ᵀ) * (K₀ t)ᵀ).trace := by
      rw [← Matrix.trace_transpose (K₀ t * (Φ₀ t * S₀ * Xᵀ) * (K₀ t)ᵀ)]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS₀.eq, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, ht2, ht1]; ring
  set C_B : ℝ := (2 * M_Φ₀ + C_lip) * ‖S₀‖ * C_lip
  have hC_B_nn : 0 ≤ C_B := by positivity
  set E_K₀ : ℝ := ∫ t in (0 : ℝ)..1, ‖K₀ t‖ ^ 2
  have hE_K₀_nn : 0 ≤ E_K₀ := by
    dsimp [E_K₀]; rw [← integral_Icc_eq_intervalIntegral zero_le_one]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  set E_W₀ : ℝ := ∫ t in (0 : ℝ)..1, ‖W₀ t‖
  have hE_W₀_nn : 0 ≤ E_W₀ := by
    dsimp [E_W₀]; rw [← integral_Icc_eq_intervalIntegral zero_le_one]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  set C_tot : ℝ := (C_B + (1 / 2 : ℝ) * C_lip ^ 2 * ‖S₀‖) * E_K₀ + C_rem * E_W₀ + C_B * C_δ ^ 2
  have h0_eq : ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K_τ 0 t * δB 0 t * (K_τ 0 t)ᵀ).trace) -
      ∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK (γ 0)) t).trace = 0 := by
    have hK0 : K_τ 0 = K₀ := by ext s; simp [K_τ, hγ0, map_zero]
    have hδB0 : ∀ t, δB 0 t = 0 := fun t ↦ by simp [δB, Φ_τ, hK0, Φ₀]
    simp [hδB0, hγ0, map_zero]
  refine hasDerivAt_zero_of_abs_le_norm_sq hγ0 hγ' h0_eq (C := C_tot) (by positivity) ?_
  filter_upwards [hγ_ball_ev] with τ hγ_b
  have hγ_le1 : ‖γ τ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hγ_b
  have hδB_cont : ContinuousOn (δB τ) (Icc (0 : ℝ) 1) :=
    (continuousOn_conj_stateTransition (K_τ τ) S₀).sub (continuousOn_conj_stateTransition K₀ S₀)
  have hi_g_raw := intervalIntegrable_sub_Icc
    ((hK₀.add (hδK (γ τ))).integrableOn_trace_quad hδB_cont) h1_mem
  have hi_g := hi_g_raw.const_mul (1 / 2 : ℝ)
  have hi_ℓ := intervalIntegrable_sub_Icc (hW₀_lin_int (γ τ)) h1_mem
  have hsub_int : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace) -
      ∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK (γ τ)) t).trace =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace -
        ((W₀ t)ᵀ * linStateTransition K₀ (δK (γ τ)) t).trace) := by
    have hmul_int : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace =
        ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace :=
      (intervalIntegral.integral_const_mul (1 / 2 : ℝ) _).symm
    rw [hmul_int, ← intervalIntegral.integral_sub hi_g hi_ℓ]
  let maj (t : ℝ) : ℝ :=
    ((C_B + (1 / 2 : ℝ) * C_lip ^ 2 * ‖S₀‖) * ‖K₀ t‖ ^ 2 + C_rem * ‖W₀ t‖) * ‖γ τ‖ ^ 2 +
      C_B * ‖δK (γ τ) t‖ ^ 2
  have hi_K₀_sq := intervalIntegrable_sub_Icc hK₀.integrableOn_norm_sq h1_mem
  have hi_W₀_n := intervalIntegrable_sub_Icc hW₀_int.norm h1_mem
  have hi_δ_sq := intervalIntegrable_sub_Icc (hδK (γ τ)).integrableOn_norm_sq h1_mem
  have hi_maj : IntervalIntegrable maj volume 0 1 :=
    (((hi_K₀_sq.const_mul _).add (hi_W₀_n.const_mul C_rem)).mul_const (‖γ τ‖ ^ 2)).add
      (hi_δ_sq.const_mul C_B)
  have hpt_maj : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 / 2 : ℝ) * (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace -
        ((W₀ t)ᵀ * linStateTransition K₀ (δK (γ τ)) t).trace‖ ≤ maj t := by
    intro t ht
    let δΦ_t := Φ_τ τ t - Φ₀ t; let Δ_t := δK (γ τ) t
    let Ψ_t := linStateTransition K₀ (δK (γ τ)) t
    have hδΦ_norm : ‖δΦ_t‖ ≤ C_lip * ‖γ τ‖ := by
      simpa only [δΦ_t, Φ_τ, K_τ, hΦ_zero, sub_zero] using hlip (γ τ) hγ_b 0 (by simp) t ht
    have hrem_norm : ‖δΦ_t - Ψ_t‖ ≤ C_rem * ‖γ τ‖ ^ 2 := by
      simpa only [δΦ_t, Ψ_t, Φ_τ, K_τ, hΦ_zero, sub_zero, norm_zero, add_zero,
        show C_rem * ‖γ τ‖ * ‖γ τ‖ = C_rem * ‖γ τ‖ ^ 2 by ring] using
        hrem (γ τ) hγ_b 0 (by simp) t ht
    have hδB_split : δB τ t =
        (δΦ_t * S₀ * (Φ₀ t)ᵀ + Φ₀ t * S₀ * δΦ_tᵀ) + δΦ_t * S₀ * δΦ_tᵀ := by
      have hΦ_eq : Φ_τ τ t = Φ₀ t + δΦ_t := by simp [δΦ_t]
      ext i j; simp [δB, hΦ_eq, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add,
        Matrix.mul_assoc]; ring
    have hquad_δΦ : ‖δΦ_t * S₀ * δΦ_tᵀ‖ ≤ C_lip ^ 2 * ‖S₀‖ * ‖γ τ‖ ^ 2 := by
      have h1 := (Matrix.frobenius_norm_transpose δΦ_t) ▸ frobenius_norm_mul₃ δΦ_t S₀ δΦ_tᵀ
      exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hδΦ_norm (norm_nonneg S₀))
        hδΦ_norm (norm_nonneg δΦ_t) (by positivity))).trans_eq (by ring)
    have hδB_norm : ‖δB τ t‖ ≤ C_B * ‖γ τ‖ := by
      have hb1 := ((Matrix.frobenius_norm_transpose (Φ₀ t)) ▸
        frobenius_norm_mul₃ δΦ_t S₀ (Φ₀ t)ᵀ).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right hδΦ_norm (norm_nonneg S₀)) (hM_Φ₀ t ht)
          (norm_nonneg (Φ₀ t)) (by positivity))
      have hb2 := ((Matrix.frobenius_norm_transpose δΦ_t) ▸
        frobenius_norm_mul₃ (Φ₀ t) S₀ δΦ_tᵀ).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (hM_Φ₀ t ht) (norm_nonneg S₀)) hδΦ_norm
          (norm_nonneg δΦ_t) (by positivity))
      have hq_le1 : C_lip ^ 2 * ‖S₀‖ * ‖γ τ‖ ^ 2 ≤ C_lip ^ 2 * ‖S₀‖ * ‖γ τ‖ :=
        mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (γ τ)]) (by positivity)
      rw [hδB_split]
      exact ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hb1 hb2)) (hquad_δΦ.trans hq_le1))).trans_eq
        (by dsimp [C_B]; ring)
    have hdecomp_pt :
        (1 / 2 : ℝ) * (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace - ((W₀ t)ᵀ * Ψ_t).trace =
          (1 / 2 : ℝ) * ((Δ_t * δB τ t * (K₀ t)ᵀ).trace +
            (K₀ t * δB τ t * Δ_tᵀ).trace + (Δ_t * δB τ t * Δ_tᵀ).trace) +
          (1 / 2 : ℝ) * (K₀ t * (δΦ_t * S₀ * δΦ_tᵀ) * (K₀ t)ᵀ).trace +
          ((W₀ t)ᵀ * (δΦ_t - Ψ_t)).trace := by
      have h1 : (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace =
          (K₀ t * δB τ t * (K₀ t)ᵀ).trace + ((Δ_t * δB τ t * (K₀ t)ᵀ).trace +
            (K₀ t * δB τ t * Δ_tᵀ).trace + (Δ_t * δB τ t * Δ_tᵀ).trace) := by
        change ((K₀ t + Δ_t) * δB τ t * (K₀ t + Δ_t)ᵀ).trace = _
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.trace_add]; ring
      have h2 : (1 / 2 : ℝ) * (K₀ t * δB τ t * (K₀ t)ᵀ).trace =
          ((W₀ t)ᵀ * δΦ_t).trace + (1 / 2 : ℝ) * (K₀ t * (δΦ_t * S₀ * δΦ_tᵀ) * (K₀ t)ᵀ).trace := by
        rw [hδB_split, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, mul_add, hlin_trace t δΦ_t]
      have h3 :
          ((W₀ t)ᵀ * δΦ_t).trace - ((W₀ t)ᵀ * Ψ_t).trace = ((W₀ t)ᵀ * (δΦ_t - Ψ_t)).trace := by
        rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      rw [h1, mul_add, h2]; linarith
    have hb_p1 : |(1 / 2 : ℝ) * ((Δ_t * δB τ t * (K₀ t)ᵀ).trace +
        (K₀ t * δB τ t * Δ_tᵀ).trace + (Δ_t * δB τ t * Δ_tᵀ).trace)| ≤
        C_B * ‖K₀ t‖ ^ 2 * ‖γ τ‖ ^ 2 + C_B * ‖Δ_t‖ ^ 2 := by
      have hc1 : |(Δ_t * δB τ t * (K₀ t)ᵀ).trace| ≤ ‖K₀ t‖ * ‖Δ_t‖ * ‖δB τ t‖ := by
        simpa only [Matrix.frobenius_norm_transpose,
          show ‖Δ_t‖ * ‖δB τ t‖ * ‖K₀ t‖ = ‖K₀ t‖ * ‖Δ_t‖ * ‖δB τ t‖ by ring] using
          abs_trace_triple_le Δ_t (δB τ t) (K₀ t)ᵀ
      have hc2 : |(K₀ t * δB τ t * Δ_tᵀ).trace| ≤ ‖K₀ t‖ * ‖Δ_t‖ * ‖δB τ t‖ := by
        simpa only [Matrix.frobenius_norm_transpose,
          show ‖K₀ t‖ * ‖δB τ t‖ * ‖Δ_t‖ = ‖K₀ t‖ * ‖Δ_t‖ * ‖δB τ t‖ by ring] using
          abs_trace_triple_le (K₀ t) (δB τ t) Δ_tᵀ
      have hc3 := abs_trace_quad_le Δ_t (δB τ t)
      have htri1 := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hc1 hc2)) hc3)
      have hsum_le := (by linarith : _ ≤ (2 * (‖K₀ t‖ * ‖Δ_t‖) + ‖Δ_t‖ ^ 2) * ‖δB τ t‖).trans
        (mul_le_mul_of_nonneg_left hδB_norm (by positivity))
      have hamgm : (1 / 2 : ℝ) * ((2 * (‖K₀ t‖ * ‖Δ_t‖) + ‖Δ_t‖ ^ 2) * (C_B * ‖γ τ‖)) ≤
          C_B * ‖K₀ t‖ ^ 2 * ‖γ τ‖ ^ 2 + C_B * ‖Δ_t‖ ^ 2 := by
        have hid : C_B * ‖K₀ t‖ ^ 2 * ‖γ τ‖ ^ 2 + C_B * ‖Δ_t‖ ^ 2 -
            (1 / 2 : ℝ) * ((2 * (‖K₀ t‖ * ‖Δ_t‖) + ‖Δ_t‖ ^ 2) * (C_B * ‖γ τ‖)) =
            (C_B / 2) * (‖K₀ t‖ * ‖γ τ‖ - ‖Δ_t‖) ^ 2 + (C_B / 2) * ‖K₀ t‖ ^ 2 * ‖γ τ‖ ^ 2 +
              (C_B / 2) * ‖Δ_t‖ ^ 2 * (1 - ‖γ τ‖) := by ring
        have hnn : 0 ≤ (C_B / 2) * (‖K₀ t‖ * ‖γ τ‖ - ‖Δ_t‖) ^ 2 +
            (C_B / 2) * ‖K₀ t‖ ^ 2 * ‖γ τ‖ ^ 2 + (C_B / 2) * ‖Δ_t‖ ^ 2 * (1 - ‖γ τ‖) :=
          add_nonneg (add_nonneg (by positivity) (by positivity))
            (mul_nonneg (by positivity) (sub_nonneg.mpr hγ_le1))
        linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hamgm
    have hb_p2 : |(1 / 2 : ℝ) * (K₀ t * (δΦ_t * S₀ * δΦ_tᵀ) * (K₀ t)ᵀ).trace| ≤
        (1 / 2 : ℝ) * C_lip ^ 2 * ‖S₀‖ * ‖K₀ t‖ ^ 2 * ‖γ τ‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left ((abs_trace_quad_le (K₀ t) (δΦ_t * S₀ * δΦ_tᵀ)).trans
        (mul_le_mul_of_nonneg_left hquad_δΦ (sq_nonneg _))) (by positivity)).trans_eq (by ring)
    have hb_p3 : |((W₀ t)ᵀ * (δΦ_t - Ψ_t)).trace| ≤ C_rem * ‖W₀ t‖ * ‖γ τ‖ ^ 2 :=
      (abs_trace_transpose_mul_le (W₀ t) (δΦ_t - Ψ_t)).trans
        ((mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg _)).trans_eq (by ring))
    rw [Real.norm_eq_abs, hdecomp_pt]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hb_p1 hb_p2)) hb_p3)).trans_eq (by dsimp [maj, Δ_t]; ring)
  have hint_le := norm_intervalIntegral_le_of_le zero_le_one hi_maj hpt_maj
  have hint_eval : ∫ t in (0 : ℝ)..1, maj t =
      ((C_B + (1 / 2 : ℝ) * C_lip ^ 2 * ‖S₀‖) * E_K₀ + C_rem * E_W₀) * ‖γ τ‖ ^ 2 +
        C_B * ∫ t in (0 : ℝ)..1, ‖δK (γ τ) t‖ ^ 2 := by
    dsimp [maj]
    rw [intervalIntegral.integral_add
        (((hi_K₀_sq.const_mul _).add (hi_W₀_n.const_mul C_rem)).mul_const (‖γ τ‖ ^ 2))
        (hi_δ_sq.const_mul C_B), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (hi_K₀_sq.const_mul _) (hi_W₀_n.const_mul C_rem),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hint_eval] at hint_le
  have hbound : ‖(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace) -
      ∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK (γ τ)) t).trace‖ ≤
      C_tot * ‖γ τ‖ ^ 2 := by
    rw [hsub_int]
    exact (hint_le.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hl2_δ (γ τ)) hC_B_nn))).trans_eq (by dsimp [C_tot]; ring)
  rw [← Real.norm_eq_abs]
  simpa only [K_τ, Φ_τ, δB] using hbound

/-- **First variation of the state-dependent kinetic-energy plus attention action integral**
$\frac{1}{2}\int_0^1 \mathrm{tr}(K_{\tau, t}(\Phi_{\tau, t} S_0 \Phi_{\tau, t}^\top + \varepsilon I)
K_{\tau, t}^\top)\,dt$ along any differentiable curve `γ : ℝ → P` with `γ 0 = 0` and
`HasDerivAt γ p' 0`. -/
theorem hasDerivAt_integral_trace_stateTransition_quad {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    {δK : P →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ)} (hδK : ∀ p, IsSquareIntegrableOn (δK p))
    {γ : ℝ → P} {p' : P} (hγ0 : γ 0 = 0) (hγ' : HasDerivAt γ p' 0)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsSymm) (ε : ℝ) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        ((K₀ t + δK (γ τ) t) *
          (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t * S₀ *
            (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t)ᵀ + ε • 1) *
          (K₀ t + δK (γ τ) t)ᵀ).trace)
      (∫ t in (0 : ℝ)..1,
        (((K₀ t * (stateTransition K₀ t * S₀ * (stateTransition K₀ t)ᵀ + ε • 1))ᵀ * δK p' t) +
        (((K₀ t)ᵀ * (K₀ t * stateTransition K₀ t * S₀))ᵀ *
          linStateTransition K₀ (δK p') t)).trace) 0 := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  set Φ₀ := stateTransition K₀
  let B₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Φ₀ t * S₀ * (Φ₀ t)ᵀ + ε • 1
  have hB₀_cont : ContinuousOn B₀ (Icc (0 : ℝ) 1) :=
    (continuousOn_conj_stateTransition K₀ S₀).add continuousOn_const
  have hB₀_symm : ∀ t ∈ Icc (0 : ℝ) 1, (B₀ t).IsSymm := fun t _ ↦ by
    rw [Matrix.IsSymm]; simp [B₀, Matrix.transpose_add, Matrix.transpose_mul, hS₀.eq,
      Matrix.mul_assoc]
  have hderiv_fixed := hasDerivAt_integral_trace_quad_fixed hK₀ hδK hγ0 hγ' hB₀_cont hB₀_symm
  let K_τ (τ : ℝ) (t : ℝ) := K₀ t + δK (γ τ) t
  let Φ_τ (τ : ℝ) := stateTransition (K_τ τ)
  let δB (τ : ℝ) (t : ℝ) := Φ_τ τ t * S₀ * (Φ_τ τ t)ᵀ - Φ₀ t * S₀ * (Φ₀ t)ᵀ
  let g_var (τ : ℝ) := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K_τ τ t * δB τ t * (K_τ τ t)ᵀ).trace
  let W₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (K₀ t)ᵀ * (K₀ t * Φ₀ t * S₀)
  have hW₀_int : IntegrableOn W₀ (Icc (0 : ℝ) 1) := by
    have hΦS₀ := continuousOn_matrix_mul (continuousOn_stateTransition (K := K₀))
      (continuousOn_const (c := S₀))
    have heq : W₀ = fun t ↦ (K₀ t)ᵀ * (K₀ t * (Φ₀ t * S₀)) := by ext t; simp [W₀, Matrix.mul_assoc]
    rw [heq]; exact integrableOn_matrix_mul_of_sq hK₀.transpose (hK₀.mul_continuousOn hΦS₀)
  have hW₀t_int := ((matrixTransposeCLM (p := Fin n) (q := Fin n)).integrable_comp hW₀_int).congr
    (Eventually.of_forall fun _ ↦ rfl)
  have hW₀_lin_int : ∀ p : P,
      IntegrableOn (fun t ↦ ((W₀ t)ᵀ * linStateTransition K₀ (δK p) t).trace)
        (Icc (0 : ℝ) 1) := fun p ↦
    ((matrixTraceCLM n).integrable_comp (integrableOn_matrix_mul_right_of_continuousOn hW₀t_int
      (continuousOn_linStateTransition (hδK p).integrableOn))).congr
      (Eventually.of_forall fun _ ↦ matrixTraceCLM_apply _)
  let ℓ₂_lin : P →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK p) t).trace
      map_add' := fun p₁ p₂ ↦ by
        rw [← intervalIntegral.integral_add (intervalIntegrable_sub_Icc (hW₀_lin_int p₁) h1_mem)
          (intervalIntegrable_sub_Icc (hW₀_lin_int p₂) h1_mem)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le zero_le_one] at ht
        have hsum : δK (p₁ + p₂) = fun s ↦ δK p₁ s + δK p₂ s := by rw [map_add]; rfl
        rw [hsum, linStateTransition_add K₀ (hδK p₁).integrableOn (hδK p₂).integrableOn ht,
          Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c p ↦ by
        have hsm : δK (c • p) = fun s ↦ c • δK p s := by rw [map_smul]; rfl
        simp only [hsm, linStateTransition_smul, Matrix.mul_smul, Matrix.trace_smul,
          intervalIntegral.integral_smul, RingHom.id_apply] }
  let ℓ₂ : P →L[ℝ] ℝ := ℓ₂_lin.toContinuousLinearMap
  have hℓ₂_deriv : HasDerivAt (fun τ ↦ ℓ₂ (γ τ))
      (∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK p') t).trace) 0 :=
    ℓ₂.hasFDerivAt.comp_hasDerivAt 0 hγ'
  have hr_quad_deriv : HasDerivAt (fun τ ↦ g_var τ - ℓ₂ (γ τ)) 0 0 :=
    hasDerivAt_stateTransition_quad_var_rem hK₀ hδK hγ0 hγ' hS₀
  have hg_var_deriv : HasDerivAt g_var
      (∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK p') t).trace) 0 :=
    ((hr_quad_deriv.add hℓ₂_deriv).congr_deriv (zero_add _)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (sub_add_cancel (g_var τ) (ℓ₂ (γ τ))).symm)
  have hi_d1 := intervalIntegrable_sub_Icc
    ((hK₀.mul_continuousOn hB₀_cont).integrableOn_trace_transpose_mul (hδK p')) h1_mem
  have hi_d2 := intervalIntegrable_sub_Icc (hW₀_lin_int p') h1_mem
  have hsum_deriv :
      (∫ t in (0 : ℝ)..1, ((K₀ t * B₀ t)ᵀ * δK p' t).trace) +
        (∫ t in (0 : ℝ)..1, ((W₀ t)ᵀ * linStateTransition K₀ (δK p') t).trace) =
      ∫ t in (0 : ℝ)..1,
        (((K₀ t * B₀ t)ᵀ * δK p' t) + ((W₀ t)ᵀ * linStateTransition K₀ (δK p') t)).trace := by
    rw [← intervalIntegral.integral_add hi_d1 hi_d2]
    congr 1; ext t; exact (Matrix.trace_add _ _).symm
  have hfull := (hderiv_fixed.add hg_var_deriv).congr_deriv hsum_deriv
  refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only [Pi.add_apply, g_var, K_τ]
  have hδB_cont :=
    (continuousOn_conj_stateTransition (K_τ τ) S₀).sub (continuousOn_conj_stateTransition K₀ S₀)
  have hi_b0 := intervalIntegrable_sub_Icc
    ((hK₀.add (hδK (γ τ))).integrableOn_trace_quad hB₀_cont) h1_mem
  have hi_db := intervalIntegrable_sub_Icc
    ((hK₀.add (hδK (γ τ))).integrableOn_trace_quad hδB_cont) h1_mem
  have hpt_add : ∀ t : ℝ,
      ((K₀ t + δK (γ τ) t) * (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t * S₀ *
        (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t)ᵀ + ε • 1) * (K₀ t + δK (γ τ) t)ᵀ).trace =
        ((K₀ t + δK (γ τ) t) * B₀ t * (K₀ t + δK (γ τ) t)ᵀ).trace +
          ((K₀ t + δK (γ τ) t) * δB τ t * (K₀ t + δK (γ τ) t)ᵀ).trace := fun t ↦ by
    have hB_sum :
        stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t * S₀ *
            (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t)ᵀ + ε • 1 =
          B₀ t + δB τ t := by dsimp [B₀, δB, Φ_τ, K_τ]; abel
    rw [hB_sum, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  have hint_eq :
      ∫ t in (0 : ℝ)..1,
        ((K₀ t + δK (γ τ) t) * (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t * S₀ *
          (stateTransition (fun s ↦ K₀ s + δK (γ τ) s) t)ᵀ + ε • 1) *
          (K₀ t + δK (γ τ) t)ᵀ).trace =
      (∫ t in (0 : ℝ)..1, ((K₀ t + δK (γ τ) t) * B₀ t * (K₀ t + δK (γ τ) t)ᵀ).trace) +
        (∫ t in (0 : ℝ)..1, ((K₀ t + δK (γ τ) t) * δB τ t * (K₀ t + δK (γ τ) t)ᵀ).trace) := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt_add t]
    exact intervalIntegral.integral_add hi_b0 hi_db
  rw [hint_eq, mul_add]

end FirstVariations

/-! ### Costate Integration by Parts, Du Bois-Reymond Lemmas, and Linear Multipliers -/

section CostateAndMultipliers

/-- **Costate integration by parts** pairing `P = backwardAffineMatrixODE (fun t ↦ -(K₀ t)ᵀ) F P₁`
with `linStateTransition K₀ Δ` on `[0, 1]`. -/
theorem trace_terminal_mul_linStateTransition_eq_integral {n : ℕ}
    {K₀ Δ F : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK₀ : IsSquareIntegrableOn K₀)
    (hΔ : IsSquareIntegrableOn Δ) (hF : IntegrableOn F (Icc (0 : ℝ) 1))
    (P₁ : Matrix (Fin n) (Fin n) ℝ) :
    (P₁ᵀ * linStateTransition K₀ Δ 1).trace =
      ∫ t in (0 : ℝ)..1,
        (((F t)ᵀ * linStateTransition K₀ Δ t) +
          ((backwardAffineMatrixODE (fun s ↦ -(K₀ s)ᵀ) F P₁ t)ᵀ *
            (Δ t * stateTransition K₀ t))).trace := by
  set A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ -(K₀ s)ᵀ
  set P := backwardAffineMatrixODE A F P₁; set Ψ := linStateTransition K₀ Δ
  have hA_int : IntegrableOn A (Icc (0 : ℝ) 1) := hK₀.transpose.neg.integrableOn
  have hPt_ac := (matrixTransposeCLM (p := Fin n)
    (q := Fin n)).lipschitzWith.comp_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_backwardAffineMatrixODE (A := A) (B := F) (P₁ := P₁))
  have hΨ_ac := absolutelyContinuousOnInterval_linStateTransition (K₀ := K₀) hΔ.integrableOn
  have hPt_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ (P s)ᵀ) (-(P t)ᵀ * K₀ t + (F t)ᵀ) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_backwardAffineMatrixODE hA_int hF P₁)] with t hdt hmem
    rw [uIoc_of_le zero_le_one] at hmem
    refine (hasDerivAt_matrix_transpose (hdt (Ioc_subset_Icc_self hmem))).congr_deriv ?_
    simp [P, A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose]
  have hΨ_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt Ψ (K₀ t * Ψ t + Δ t * stateTransition K₀ t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_linStateTransition hK₀.integrableOn hΔ.integrableOn)] with t hdt hmem
    rw [uIoc_of_le zero_le_one] at hmem; exact hdt (Ioc_subset_Icc_self hmem)
  have hibp := hPt_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hΨ_ac hPt_ae hΨ_ae
  change ∫ t in (0 : ℝ)..1, (P t)ᵀ * (K₀ t * Ψ t + Δ t * stateTransition K₀ t) =
    (P 1)ᵀ * Ψ 1 - (P 0)ᵀ * Ψ 0 - ∫ t in (0 : ℝ)..1, (-(P t)ᵀ * K₀ t + (F t)ᵀ) * Ψ t at hibp
  have hP1 : P 1 = P₁ := backwardAffineMatrixODE_one A F P₁
  have hΨ0 : Ψ 0 = 0 := linStateTransition_zero K₀ Δ
  rw [hP1, hΨ0, Matrix.mul_zero, sub_zero] at hibp
  have hi1 : IntervalIntegrable
      (fun t ↦ (P t)ᵀ * (K₀ t * Ψ t + Δ t * stateTransition K₀ t)) volume 0 1 :=
    (hΨ_ac.intervalIntegrable_of_ae_hasDerivAt hΨ_ae).continuousOn_mul hPt_ac.continuousOn
  have hi2 : IntervalIntegrable (fun t ↦ (-(P t)ᵀ * K₀ t + (F t)ᵀ) * Ψ t) volume 0 1 :=
    (hPt_ac.intervalIntegrable_of_ae_hasDerivAt hPt_ae).mul_continuousOn hΨ_ac.continuousOn
  have hpt_cancel : ∀ t,
      (P t)ᵀ * (K₀ t * Ψ t + Δ t * stateTransition K₀ t) +
        (-(P t)ᵀ * K₀ t + (F t)ᵀ) * Ψ t =
      (F t)ᵀ * Ψ t + (P t)ᵀ * (Δ t * stateTransition K₀ t) := fun t ↦ by
    ext i j; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; ring
  have hmat_eq : P₁ᵀ * Ψ 1 =
      ∫ t in (0 : ℝ)..1, ((F t)ᵀ * Ψ t + (P t)ᵀ * (Δ t * stateTransition K₀ t)) := by
    rw [eq_add_of_sub_eq hibp.symm, ← intervalIntegral.integral_add hi1 hi2]
    congr 1; ext t i j; exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) (hpt_cancel t)
  have hi_comb := (hi1.add hi2).congr fun t _ ↦ hpt_cancel t
  have htr := congrArg (matrixTraceCLM n) hmat_eq
  rw [matrixTraceCLM_apply, ← (matrixTraceCLM n).intervalIntegral_comp_comm hi_comb] at htr
  exact htr.trans (intervalIntegral.integral_congr fun t _ ↦ matrixTraceCLM_apply _)

/-- **Du Bois-Reymond $L^2$ lemma for rectangular matrix variations.** -/
theorem ae_eq_zero_of_integral_trace_transpose_mul_eq_zero {p q : ℕ}
    {G : ℝ → Matrix (Fin p) (Fin q) ℝ} (hG : IsSquareIntegrableOn G)
    (hzero : ∀ W : ℝ → Matrix (Fin p) (Fin q) ℝ, IsSquareIntegrableOn W →
      (∫ t in (0 : ℝ)..1, ((G t)ᵀ * W t).trace) = 0) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), G t = 0 := by
  have hint_zero : ∫ t in Icc (0 : ℝ) 1, ‖G t‖ ^ 2 = 0 := by
    rw [integral_Icc_eq_intervalIntegral zero_le_one]
    simpa only [frobenius_norm_sq_eq_trace_transpose_mul] using hzero G hG
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ sq_nonneg ‖G t‖) hG.integrableOn_norm_sq).mp hint_zero] with t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

/-- **Du Bois-Reymond $L^2$ lemma for skew-symmetric matrix variations.** -/
theorem ae_eq_transpose_of_integral_trace_skew_mul_eq_zero {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : IsSquareIntegrableOn M)
    (hzero : ∀ W : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn W →
      (∀ t, (W t)ᵀ = -W t) → (∫ t in (0 : ℝ)..1, (W t * M t).trace) = 0) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), M t = (M t)ᵀ := by
  let W : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (M t)ᵀ - M t
  have hW : IsSquareIntegrableOn W := hM.transpose.sub hM
  have hW_skew : ∀ t, (W t)ᵀ = -W t := fun t ↦ by
    simp [W, Matrix.transpose_sub, Matrix.transpose_transpose]
  have hpt : ∀ t, ‖W t‖ ^ 2 = 2 * (W t * M t).trace := fun t ↦ by
    have htr_trans : (W t * (M t)ᵀ).trace = -(W t * M t).trace := by
      rw [← Matrix.trace_transpose (W t * (M t)ᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose, hW_skew t, Matrix.mul_neg, Matrix.trace_neg,
        Matrix.trace_mul_comm]
    calc ‖W t‖ ^ 2
      _ = (-W t * ((M t)ᵀ - M t)).trace := by
          rw [frobenius_norm_sq_eq_trace_transpose_mul, hW_skew t]
      _ = (W t * M t).trace - (W t * (M t)ᵀ).trace := by
          rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub]; ring
      _ = 2 * (W t * M t).trace := by linarith
  have hint_zero : ∫ t in Icc (0 : ℝ) 1, ‖W t‖ ^ 2 = 0 := by
    rw [integral_Icc_eq_intervalIntegral zero_le_one]
    simp_rw [hpt, intervalIntegral.integral_const_mul, hzero W hW hW_skew, mul_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ sq_nonneg ‖W t‖) hW.integrableOn_norm_sq).mp hint_zero] with t ht
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))).symm

/-- **Linear Lagrange multiplier lemma.** -/
theorem exists_linear_multiplier_of_ker_le {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ) (hker : LinearMap.ker L ≤ LinearMap.ker φ) :
    ∃ μ : F →ₗ[ℝ] ℝ, φ = μ.comp L := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let p_proj : F →ₗ[ℝ] LinearMap.range L := Submodule.projectionOnto (LinearMap.range L) Q hQ
  let e_range : LinearMap.range L ≃ₗ[ℝ] (E ⧸ LinearMap.ker L) :=
    (LinearMap.quotKerEquivRange L).symm
  let q_lift : (E ⧸ LinearMap.ker L) →ₗ[ℝ] ℝ := Submodule.liftQ (LinearMap.ker L) φ hker
  refine ⟨q_lift.comp (e_range.toLinearMap.comp p_proj), ?_⟩
  ext x
  have hp : p_proj (L x) = ⟨L x, LinearMap.mem_range_self L x⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨L x, LinearMap.mem_range_self L x⟩
  have he : e_range ⟨L x, LinearMap.mem_range_self L x⟩ = Submodule.Quotient.mk x :=
    (LinearMap.quotKerEquivRange L).injective (by simp [e_range])
  simp [hp, he, q_lift]

end CostateAndMultipliers

end Papers.arxiv_2505_01975
