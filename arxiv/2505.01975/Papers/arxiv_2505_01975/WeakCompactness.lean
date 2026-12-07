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

public import Papers.arxiv_2505_01975.StateTransition

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Shared $L^2([0, 1])$ Weak Compactness and Lower Semicontinuity for Collective Steering

This module establishes the shared $L^2([0, 1])$ weak-compactness infrastructure for Eldesoukey,
Abdelgalil, and Georgiou, *Collective steering: Tracer-informed dynamics* (`arXiv:2505.01975v2`):
Cauchy–Schwarz and Grönwall bounds on `[0, 1]`, weak sequential compactness in
$L^2([0, 1]; \mathbb{R}^{p \times q})$, invariance of weak $L^2$ convergence under affine
two-sided matrix multiplication, Arzelà–Ascoli uniform compactness of state-transition matrices
under weak $L^2$ convergence of gains, weak lower semicontinuity of positive-semidefinite quadratic
trace integrals, and weak $L^2$ preservation of almost-everywhere skew-symmetry. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».intervalIntegral_norm_le_sqrt_mul_sqrt`,
  `Papers.«arxiv-2505.01975».intervalIntegral_norm_le_sqrt`,
  `Papers.«arxiv-2505.01975».abs_trace_transpose_mul_le`,
  `Papers.«arxiv-2505.01975».abs_trace_quad_le`,
  `Papers.«arxiv-2505.01975».norm_stateTransition_le_of_integrableOn`:
  elementary integral, trace, and Grönwall estimates on `[0, 1]`.
* `Papers.«arxiv-2505.01975».exists_subseq_weak_l2_matrix`:
  weak sequential compactness in $L^2([0, 1]; \mathbb{R}^{p \times q})$.
* `Papers.«arxiv-2505.01975».tendsto_weak_l2_affine_mul`:
  invariance of weak $L^2$ convergence under affine two-sided multiplication.
* `Papers.«arxiv-2505.01975».exists_subseq_tendstoUniformlyOn_stateTransition_of_weak_l2`:
  Arzelà–Ascoli uniform compactness of `stateTransition` under weak $L^2$ convergence of gains.
* `Papers.«arxiv-2505.01975».integral_trace_quad_lim_le_of_weak_l2`:
  weak lower semicontinuity of $\int_0^1 \mathrm{tr}(K_t B_t K_t^\top)\,dt$.
* `Papers.«arxiv-2505.01975».ae_skew_of_weak_l2`:
  preservation of almost-everywhere skew-symmetry under weak $L^2$ convergence.

## Source correspondence

* Section III.A (`\label{sec:problem1}`, lines 328–391 of `main.tex`):
  direct-method existence infrastructure (`\label{thm:existence-of-solutions-problem-1}`).
* Section III.B (`\label{sec:problem 2}`, lines 511–569 of `main.tex`):
  direct-method existence infrastructure (`\label{thm:existence-of-solutions-problem-2}`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

section AuxiliaryEstimates

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) : ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma intervalIntegrable_sub_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hf.mono_set (Icc_subset_Icc_right ht.2))

lemma intervalIntegral_nonneg_le_one {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (hnn : ∀ t, 0 ≤ f t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, f s ≤ ∫ s in (0 : ℝ)..1, f s := by
  rw [← integral_Icc_eq_intervalIntegral ht.1, ← integral_Icc_eq_intervalIntegral zero_le_one]
  exact setIntegral_mono_set hf (Eventually.of_forall hnn)
    (Icc_subset_Icc_right ht.2).eventuallySubset

lemma norm_intervalIntegral_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ t ∈ Icc a b, ‖f t‖ ≤ g t) : ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, g t :=
  intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun t ht ↦ hle t (Ioc_subset_Icc_self ht)) hg

/-- Continuous linear functional evaluating the trace of an `n × n` real matrix. -/
noncomputable def matrixTraceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin n, matrixEntryCLM i i

@[simp]
lemma matrixTraceCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixTraceCLM n A = A.trace := by simp [matrixTraceCLM, Matrix.trace]

lemma frobenius_norm_mul₃ {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) (C : Matrix r s ℝ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.frobenius_norm_mul (A * B) C).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul A B) (norm_nonneg C))

private lemma matrix_toLp_inner {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    ⟪WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2),
      WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ B ij.1 ij.2)⟫_ℝ = (Aᵀ * B).trace := by
  change (fun ij : Fin p × Fin q ↦ B ij.1 ij.2) ⬝ᵥ star (fun ij : Fin p × Fin q ↦ A ij.1 ij.2) =
    (Aᵀ * B).trace
  simp only [dotProduct, star_trivial, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma matrix_toLp_norm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖(WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2) :
      EuclideanSpace ℝ (Fin p × Fin q))‖ = ‖A‖ := by
  have hsq : ‖(WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2) :
      EuclideanSpace ℝ (Fin p × Fin q))‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, matrix_toLp_inner, ← frobenius_norm_sq_eq_trace_transpose_mul]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2) :
    EuclideanSpace ℝ (Fin p × Fin q)), norm_nonneg A]

private noncomputable def matrixToEuclideanCLM (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p × Fin q) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2)
      map_add' := fun _ _ ↦ by ext ij; rfl
      map_smul' := fun _ _ ↦ by ext ij; rfl }
    1 (fun A ↦ by
      change ‖(WithLp.toLp 2 _ : EuclideanSpace ℝ (Fin p × Fin q))‖ ≤ 1 * ‖A‖
      rw [one_mul, matrix_toLp_norm])

private noncomputable def euclideanToMatrixCLM (p q : ℕ) :
    EuclideanSpace ℝ (Fin p × Fin q) →L[ℝ] Matrix (Fin p) (Fin q) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v i j ↦ v.ofLp (i, j)
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
    1 (fun v ↦ by
      let A : Matrix (Fin p) (Fin q) ℝ := fun i j ↦ v.ofLp (i, j)
      change ‖A‖ ≤ 1 * ‖v‖
      have hv : WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2) = v := by ext ij; rfl
      rw [one_mul, ← matrix_toLp_norm A, hv])

private lemma norm_matrixToEuclideanCLM {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖matrixToEuclideanCLM p q A‖ = ‖A‖ := matrix_toLp_norm A

private lemma inner_matrixToEuclideanCLM {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    ⟪matrixToEuclideanCLM p q A, matrixToEuclideanCLM p q B⟫_ℝ = (Aᵀ * B).trace :=
  matrix_toLp_inner A B

private lemma matrixToEuclideanCLM_euclideanToMatrixCLM {p q : ℕ}
    (v : EuclideanSpace ℝ (Fin p × Fin q)) :
    matrixToEuclideanCLM p q (euclideanToMatrixCLM p q v) = v := by ext ij; rfl

/-- Cauchy–Schwarz bound on subintervals `[a, b] ⊆ [0, 1]` for square-integrable matrix curves. -/
theorem intervalIntegral_norm_le_sqrt_mul_sqrt {p q : ℕ} {A : ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hA : IsSquareIntegrableOn A) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    ∫ s in a..b, ‖A s‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in (0 : ℝ)..1, ‖A s‖ ^ 2) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  set μ_ab : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ_ab := ⟨by simp [μ_ab]⟩
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ_ab := memLp_const (1 : ℝ)
  have h2 : MemLp (fun s : ℝ ↦ ‖A s‖) 2 μ_ab :=
    hA.norm.mono_measure (Measure.restrict_mono hsub le_rfl)
  let u : Lp ℝ 2 μ_ab := h1.toLp (fun _ ↦ 1)
  let v : Lp ℝ 2 μ_ab := h2.toLp (fun s ↦ ‖A s‖)
  have hinner : ⟪u, v⟫_ℝ = ∫ s in a..b, ‖A s‖ := by
    rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral hab]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with s hu hv; rw [hu, hv]; simp
  have hu_norm : ‖u‖ = Real.sqrt (b - a) := by
    rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1
    calc ∫ s, ⟪u s, u s⟫_ℝ ∂μ_ab
      _ = ∫ _ in Icc a b, (1 : ℝ) := by
          refine integral_congr_ae ?_; filter_upwards [h1.coeFn_toLp] with s hu; rw [hu]; simp
      _ = b - a := by rw [integral_Icc_eq_intervalIntegral hab]; simp
  have hv_norm_le : ‖v‖ ≤ Real.sqrt (∫ s in (0 : ℝ)..1, ‖A s‖ ^ 2) := by
    rw [norm_eq_sqrt_real_inner, L2.inner_def]; refine Real.sqrt_le_sqrt ?_
    have hv_eq : ∫ s, ⟪v s, v s⟫_ℝ ∂μ_ab = ∫ s in Icc a b, ‖A s‖ ^ 2 := by
      refine integral_congr_ae ?_; filter_upwards [h2.coeFn_toLp] with s hv
      rw [hv, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hv_eq, ← integral_Icc_eq_intervalIntegral zero_le_one]
    exact setIntegral_mono_set hA.integrableOn_norm_sq
      (Eventually.of_forall fun s ↦ sq_nonneg ‖A s‖) hsub.eventuallySubset
  exact hinner ▸ (real_inner_le_norm u v).trans
    (hu_norm ▸ mul_le_mul_of_nonneg_left hv_norm_le (norm_nonneg u))

/-- Cauchy–Schwarz $L^1$-by-$L^2$ bound on `[0, 1]` for square-integrable matrix curves. -/
theorem intervalIntegral_norm_le_sqrt {p q : ℕ} {A : ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hA : IsSquareIntegrableOn A) :
    ∫ s in (0 : ℝ)..1, ‖A s‖ ≤ Real.sqrt (∫ s in (0 : ℝ)..1, ‖A s‖ ^ 2) := by
  simpa using intervalIntegral_norm_le_sqrt_mul_sqrt hA
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- Pointwise Frobenius Cauchy–Schwarz bound `|(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖`. -/
theorem abs_trace_transpose_mul_le {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℝ) : |(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  rw [← frobenius_inner_real]; exact abs_real_inner_le_norm A B

/-- Pointwise Frobenius trace bound `|(A * D * Aᵀ).trace| ≤ ‖A‖ ^ 2 * ‖D‖`. -/
theorem abs_trace_quad_le {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) (D : Matrix q q ℝ) : |(A * D * Aᵀ).trace| ≤ ‖A‖ ^ 2 * ‖D‖ := by
  rw [Matrix.trace_mul_comm (A * D) Aᵀ, ← frobenius_inner_real]
  exact (abs_real_inner_le_norm A (A * D)).trans
    ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul A D) (norm_nonneg A)).trans_eq (by ring))

lemma abs_trace_triple_le {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    |(A * B * C).trace| ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  rw [Matrix.trace_mul_comm (A * B) C]
  have h1 := (abs_trace_transpose_mul_le Cᵀ (A * B)).trans
    (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul A B) (norm_nonneg Cᵀ))
  simpa only [Matrix.transpose_transpose, Matrix.frobenius_norm_transpose,
    show ‖C‖ * (‖A‖ * ‖B‖) = ‖A‖ * ‖B‖ * ‖C‖ by ring] using h1

lemma integrableOn_matrix_mul_of_sq {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {A : ℝ → Matrix p q ℝ} {B : ℝ → Matrix q r ℝ}
    (hA : IsSquareIntegrableOn A) (hB : IsSquareIntegrableOn B) :
    IntegrableOn (fun t ↦ A t * B t) (Icc (0 : ℝ) 1) := by
  have hcont := (isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).continuous
  refine (hA.integrableOn_norm_sq.add hB.integrableOn_norm_sq).mono'
    (hcont.comp_aestronglyMeasurable₂ hA.aestronglyMeasurable hB.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ (Matrix.frobenius_norm_mul (A t) (B t)).trans ?_)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖A t‖ - ‖B t‖), norm_nonneg (A t), norm_nonneg (B t)]

lemma integrableOn_matrix_mul_right_of_continuousOn {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] {A : ℝ → Matrix p q ℝ} {C : ℝ → Matrix q r ℝ}
    (hA : IntegrableOn A (Icc (0 : ℝ) 1)) (hC : ContinuousOn C (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ A t * C t) (Icc (0 : ℝ) 1) := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuousOn_unitInterval hC
  have hcont := (isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).continuous
  refine (hA.norm.mul_const M).mono'
    (hcont.comp_aestronglyMeasurable₂ hA.aestronglyMeasurable
      (hC.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))

lemma integrableOn_matrix_mul_left_of_continuousOn {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] {C : ℝ → Matrix p q ℝ} {A : ℝ → Matrix q r ℝ}
    (hC : ContinuousOn C (Icc (0 : ℝ) 1)) (hA : IntegrableOn A (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ C t * A t) (Icc (0 : ℝ) 1) := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuousOn_unitInterval hC
  have hcont := (isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).continuous
  refine (hA.norm.const_mul M).mono'
    (hcont.comp_aestronglyMeasurable₂ (hC.aestronglyMeasurable measurableSet_Icc)
      hA.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

/-- Integrability of the Frobenius inner product trace `t ↦ ((A t)ᵀ * B t).trace` for two
square-integrable matrix curves on `[0, 1]`. -/
theorem IsSquareIntegrableOn.integrableOn_trace_transpose_mul {p q : ℕ}
    {A B : ℝ → Matrix (Fin p) (Fin q) ℝ} (hA : IsSquareIntegrableOn A)
    (hB : IsSquareIntegrableOn B) : IntegrableOn (fun t ↦ ((A t)ᵀ * B t).trace) (Icc (0 : ℝ) 1) :=
  ((matrixTraceCLM q).integrable_comp
    (integrableOn_matrix_mul_of_sq hA.transpose hB)).congr
    (Eventually.of_forall fun _ ↦ matrixTraceCLM_apply _)

/-- Integrability of `t ↦ (K t * B t * (K t)ᵀ).trace` on `[0, 1]` when `K` is square-integrable
and `B` is continuous on `[0, 1]`. -/
theorem IsSquareIntegrableOn.integrableOn_trace_quad {p q : ℕ}
    {K : ℝ → Matrix (Fin p) (Fin q) ℝ} {B : ℝ → Matrix (Fin q) (Fin q) ℝ}
    (hK : IsSquareIntegrableOn K) (hB : ContinuousOn B (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ (K t * B t * (K t)ᵀ).trace) (Icc (0 : ℝ) 1) := by
  have heq : (fun t ↦ (K t * B t * (K t)ᵀ).trace) = fun t ↦ ((K t)ᵀ * (K t * B t)).trace := by
    ext t; exact Matrix.trace_mul_comm (K t * B t) (K t)ᵀ
  rw [heq]; exact hK.integrableOn_trace_transpose_mul (hK.mul_continuousOn hB)

/-- Uniform Grönwall bound on `‖stateTransition K t‖` for `t ∈ [0, 1]` and integrable `K`. -/
theorem norm_stateTransition_le_of_integrableOn {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖stateTransition K t‖ ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp (∫ s in (0 : ℝ)..1, ‖K s‖) := by
  have hk_int : IntegrableOn (fun s ↦ ‖K s‖) (Icc (0 : ℝ) 1) := hK.norm
  have hprod_int :=
    hk_int.mul_continuousOn (continuousOn_stateTransition (K := K)).norm isCompact_Icc
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, ‖stateTransition K r‖ ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ∫ s in (0 : ℝ)..r, ‖K s‖ * ‖stateTransition K s‖ :=
    fun r hr ↦ by
      rw [stateTransition_eq_one_add_intervalIntegral hK r hr]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (norm_intervalIntegral_le_of_le hr.1 (intervalIntegrable_sub_Icc hprod_int hr)
          fun s _ ↦ Matrix.frobenius_norm_mul (K s) (stateTransition K s)))
  exact (ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (continuousOn_stateTransition (K := K)).norm hk_int
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hle t ht).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (intervalIntegral_nonneg_le_one hk_int (fun _ ↦ norm_nonneg _) ht))
      (norm_nonneg _))

end AuxiliaryEstimates

/-! ### $L^2([0, 1])$ Weak Sequential Compactness and Uniform State-Transition Convergence -/

section WeakCompactness

/-- **Weak sequential compactness in $L^2([0, 1]; \mathbb{R}^{p \times q})$.** -/
theorem exists_subseq_weak_l2_matrix {p q : ℕ} {R : ℕ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    {M : ℝ} (hR : ∀ j, IsSquareIntegrableOn (R j))
    (hbdd : ∀ j, ∫ t in (0 : ℝ)..1, ‖R j t‖ ^ 2 ≤ M) :
    ∃ (φ : ℕ → ℕ) (R_lim : ℝ → Matrix (Fin p) (Fin q) ℝ),
      StrictMono φ ∧ IsSquareIntegrableOn R_lim ∧
      ∀ Ψ : ℝ → Matrix (Fin p) (Fin q) ℝ, IsSquareIntegrableOn Ψ →
        Tendsto (fun r ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * R (φ r) t).trace) atTop
          (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * R_lim t).trace)) := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let e := matrixToEuclideanCLM p q
  let e_inv := euclideanToMatrixCLM p q
  have hv_mem : ∀ j, MemLp (fun t ↦ e (R j t)) 2 μ := fun j ↦ e.comp_memLp' (hR j)
  let v (j : ℕ) : Lp (EuclideanSpace ℝ (Fin p × Fin q)) 2 μ := (hv_mem j).toLp (fun t ↦ e (R j t))
  set rad : ℝ := Real.sqrt (max M 0)
  have hv_ball : ∀ j,
      v j ∈ Metric.closedBall (0 : Lp (EuclideanSpace ℝ (Fin p × Fin q)) 2 μ) rad := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_sqrt_real_inner, L2.inner_def]
    refine Real.sqrt_le_sqrt ?_
    have heq : ∫ t, ⟪v j t, v j t⟫_ℝ ∂μ = ∫ t in (0 : ℝ)..1, ‖R j t‖ ^ 2 := by
      rw [← integral_Icc_eq_intervalIntegral zero_le_one]; refine integral_congr_ae ?_
      filter_upwards [(hv_mem j).coeFn_toLp] with t hvt
      rw [hvt, real_inner_self_eq_norm_sq, norm_matrixToEuclideanCLM]
    rw [heq]; exact (hbdd j).trans (le_max_left M 0)
  have h_comp := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := Lp (EuclideanSpace ℝ (Fin p × Fin q)) 2 μ)) 0 rad
  obtain ⟨_, ⟨w, _, hw_eq⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact h_comp
      (x := fun j ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p × Fin q)) 2 μ) (v j))
      (fun j ↦ mem_image_of_mem _ (hv_ball j))
  rw [← hw_eq] at hφ_lim
  let R_lim : ℝ → Matrix (Fin p) (Fin q) ℝ := fun t ↦ e_inv (w t)
  refine ⟨φ, R_lim, hφ_mono, e_inv.comp_memLp' (Lp.memLp w), fun Ψ hΨ ↦ ?_⟩
  have hΨ_mem : MemLp (fun t ↦ e (Ψ t)) 2 μ := e.comp_memLp' hΨ
  let g : Lp (EuclideanSpace ℝ (Fin p × Fin q)) 2 μ := hΨ_mem.toLp (fun t ↦ e (Ψ t))
  let f : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin p × Fin q)) 2 μ) :=
    InnerProductSpace.toDual ℝ _ g
  have hf_lim : Tendsto (fun r ↦ f (v (φ r))) atTop (𝓝 (f w)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip f).tendsto _).comp hφ_lim
  have hfv : ∀ j, f (v j) = ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * R j t).trace := fun j ↦ by
    change ⟪g, v j⟫_ℝ = _
    rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral zero_le_one]; refine integral_congr_ae ?_
    filter_upwards [hΨ_mem.coeFn_toLp, (hv_mem j).coeFn_toLp] with t hgt hvt
    rw [hgt, hvt]; exact inner_matrixToEuclideanCLM (Ψ t) (R j t)
  have hfw : f w = ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * R_lim t).trace := by
    change ⟪g, w⟫_ℝ = _
    rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral zero_le_one]; refine integral_congr_ae ?_
    filter_upwards [hΨ_mem.coeFn_toLp] with t hgt
    rw [hgt, ← matrixToEuclideanCLM_euclideanToMatrixCLM (w t)]
    exact inner_matrixToEuclideanCLM (Ψ t) (R_lim t)
  exact hf_lim.congr' (Eventually.of_forall fun r ↦ hfv (φ r)) |>.trans (by rw [hfw])

/-- Weak $L^2([0, 1])$ convergence is preserved under affine two-sided multiplication
`t ↦ M₀ t + A t * R j t * C t` with `M₀` square-integrable and `A, C` continuous on `[0, 1]`. -/
theorem tendsto_weak_l2_affine_mul {p q r s : ℕ}
    {M₀ : ℝ → Matrix (Fin p) (Fin s) ℝ} (hM₀ : IsSquareIntegrableOn M₀)
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) 1))
    {C : ℝ → Matrix (Fin r) (Fin s) ℝ} (hC : ContinuousOn C (Icc (0 : ℝ) 1))
    {R : ℕ → ℝ → Matrix (Fin q) (Fin r) ℝ} {R_lim : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hR : ∀ j, IsSquareIntegrableOn (R j)) (hR_lim : IsSquareIntegrableOn R_lim)
    (hweak : ∀ Ξ : ℝ → Matrix (Fin q) (Fin r) ℝ, IsSquareIntegrableOn Ξ →
      Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, ((Ξ t)ᵀ * R j t).trace) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ((Ξ t)ᵀ * R_lim t).trace)))
    {Ψ : ℝ → Matrix (Fin p) (Fin s) ℝ} (hΨ : IsSquareIntegrableOn Ψ) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * (M₀ t + A t * R j t * C t)).trace) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * (M₀ t + A t * R_lim t * C t)).trace)) := by
  have hAt := (matrixTransposeCLM (p := Fin p) (q := Fin q)).continuous.comp_continuousOn hA
  have hCt := (matrixTransposeCLM (p := Fin r) (q := Fin s)).continuous.comp_continuousOn hC
  let Ξ : ℝ → Matrix (Fin q) (Fin r) ℝ := fun t ↦ (A t)ᵀ * Ψ t * (C t)ᵀ
  have hΞ : IsSquareIntegrableOn Ξ := (hΨ.continuousOn_mul hAt).mul_continuousOn hCt
  have htr : ∀ X : Matrix (Fin q) (Fin r) ℝ, ∀ t : ℝ,
      ((Ψ t)ᵀ * (M₀ t + A t * X * C t)).trace =
        ((Ψ t)ᵀ * M₀ t).trace + ((Ξ t)ᵀ * X).trace := fun X t ↦ by
    rw [Matrix.mul_add, Matrix.trace_add]; congr 1
    calc ((Ψ t)ᵀ * (A t * X * C t)).trace
      _ = (C t * ((Ψ t)ᵀ * A t * X)).trace := by
          simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm ((Ψ t)ᵀ * A t * X) (C t)
      _ = ((Ξ t)ᵀ * X).trace := by
          simp only [Ξ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hi_M := intervalIntegrable_sub_Icc (hΨ.integrableOn_trace_transpose_mul hM₀)
    (right_mem_Icc.mpr zero_le_one)
  have hsplit : ∀ G : ℝ → Matrix (Fin q) (Fin r) ℝ, IsSquareIntegrableOn G →
      (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * (M₀ t + A t * G t * C t)).trace) =
        (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * M₀ t).trace) +
          (∫ t in (0 : ℝ)..1, ((Ξ t)ᵀ * G t).trace) := fun G hG ↦ by
    simp_rw [htr (G _) _]
    exact intervalIntegral.integral_add hi_M
      (intervalIntegrable_sub_Icc (hΞ.integrableOn_trace_transpose_mul hG)
        (right_mem_Icc.mpr zero_le_one))
  simp_rw [hsplit (R _) (hR _), hsplit R_lim hR_lim]
  exact tendsto_const_nhds.add (hweak Ξ hΞ)

/-- **Uniform compactness of state-transition matrices under weak $L^2$ convergence of gains.** -/
theorem exists_subseq_tendstoUniformlyOn_stateTransition_of_weak_l2 {n : ℕ}
    {K : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {K_lim : ℝ → Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hK : ∀ j, IsSquareIntegrableOn (K j)) (hbdd : ∀ j, ∫ t in (0 : ℝ)..1, ‖K j t‖ ^ 2 ≤ M)
    (hK_lim : IsSquareIntegrableOn K_lim)
    (hweak : ∀ Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn Ψ →
      Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K j t).trace) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_lim t).trace))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun r t ↦ stateTransition (K (φ r)) t) (stateTransition K_lim)
        atTop (Icc (0 : ℝ) 1) := by
  set S_M : ℝ := Real.sqrt (max M 0)
  have hS_M_nn : 0 ≤ S_M := Real.sqrt_nonneg _
  have hL1 : ∀ j, ∫ s in (0 : ℝ)..1, ‖K j s‖ ≤ S_M := fun j ↦
    (intervalIntegral_norm_le_sqrt (hK j)).trans
      (Real.sqrt_le_sqrt ((hbdd j).trans (le_max_left M 0)))
  set R_Φ : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp S_M
  have hR_Φ_nn : 0 ≤ R_Φ := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hΦ_bdd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖stateTransition (K j) t‖ ≤ R_Φ := fun j t ht ↦
    (norm_stateTransition_le_of_integrableOn (hK j).integrableOn ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hL1 j)) (norm_nonneg _))
  set C_H : ℝ := R_Φ * S_M
  have hΦ_holder : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖stateTransition (K j) t - stateTransition (K j) s‖ ≤ C_H * Real.sqrt |t - s| := by
    have h_ord : ∀ j, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        ‖stateTransition (K j) b - stateTransition (K j) a‖ ≤ C_H * Real.sqrt (b - a) := by
      intro j a ha b hb hab
      have hg_int :=
        ((hK j).mul_continuousOn (continuousOn_stateTransition (K := K j))).integrableOn
      have hi1 := intervalIntegrable_sub_Icc hg_int ha
      have hi2 : IntervalIntegrable (fun τ ↦ K j τ * stateTransition (K j) τ) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hg_int.mono_set (Icc_subset_Icc ha.1 hb.2))
      have hdiff : stateTransition (K j) b - stateTransition (K j) a =
          ∫ τ in a..b, K j τ * stateTransition (K j) τ := by
        rw [stateTransition_eq_one_add_intervalIntegral (hK j).integrableOn b hb,
          stateTransition_eq_one_add_intervalIntegral (hK j).integrableOn a ha,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          add_sub_cancel_left]
      rw [hdiff]
      have hnorm_i : IntervalIntegrable (fun τ ↦ ‖K j τ‖ * R_Φ) volume a b :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          ((hK j).integrableOn_norm.mono_set (Icc_subset_Icc ha.1 hb.2))).mul_const R_Φ
      have h1 : ‖∫ τ in a..b, K j τ * stateTransition (K j) τ‖ ≤
          (∫ τ in a..b, ‖K j τ‖) * R_Φ := by
        rw [← intervalIntegral.integral_mul_const]
        exact norm_intervalIntegral_le_of_le hab hnorm_i fun τ hτ ↦
          (Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_left (hΦ_bdd j τ ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩)
              (norm_nonneg _))
      have hcs := (intervalIntegral_norm_le_sqrt_mul_sqrt (hK j) ha hb hab).trans
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((hbdd j).trans (le_max_left M 0))) (Real.sqrt_nonneg _))
      exact (h1.trans (mul_le_mul_of_nonneg_right hcs hR_Φ_nn)).trans_eq (by dsimp [C_H]; ring)
    intro j s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact h_ord j s hs t ht hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact h_ord j t ht s hs hts
  let Y (j : ℕ) : BoundedContinuousFunction (Icc (0 : ℝ) 1) (Matrix (Fin n) (Fin n) ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) 1 ↦ stateTransition (K j) t.1,
        continuousOn_stateTransition.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R_Φ)
      (isCompact_closedBall 0 R_Φ) (range Y) ?_ ?_
    · rintro _ t ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hΦ_bdd j t.1 t.2
    · rw [Equicontinuous]; intro t₀; rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
      have hC_pos : 0 < C_H + 1 := by dsimp [C_H]; positivity
      set δ : ℝ := (ε / (C_H + 1)) ^ 2 / 2
      refine ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ (by positivity),
        fun t₁ ht₁ t₂ ht₂ ⟨_, j, rfl⟩ ↦ ?_⟩
      change dist (stateTransition (K j) t₁.1) (stateTransition (K j) t₂.1) < ε; rw [dist_eq_norm]
      have h1 : |t₁.1 - t₀.1| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₁
      have h2 : |t₂.1 - t₀.1| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₂
      have htri : |t₁.1 - t₂.1| ≤ |t₁.1 - t₀.1| + |t₂.1 - t₀.1| := by
        simpa only [sub_sub_sub_cancel_right] using abs_sub (t₁.1 - t₀.1) (t₂.1 - t₀.1)
      have hdist : |t₁.1 - t₂.1| < (ε / (C_H + 1)) ^ 2 := by
        calc |t₁.1 - t₂.1| < 2 * δ := by linarith
          _ = (ε / (C_H + 1)) ^ 2 := by dsimp [δ]; ring
      have hsqrt := (Real.sqrt_lt' (div_pos hε hC_pos)).mpr hdist
      calc ‖stateTransition (K j) t₁.1 - stateTransition (K j) t₂.1‖
        _ ≤ (C_H + 1) * Real.sqrt |t₁.1 - t₂.1| :=
            (hΦ_holder j t₂.1 t₂.2 t₁.1 t₁.2).trans (by nlinarith [Real.sqrt_nonneg |t₁.1 - t₂.1|])
        _ < (C_H + 1) * (ε / (C_H + 1)) := mul_lt_mul_of_pos_left hsqrt hC_pos
        _ = ε := by field_simp
  obtain ⟨Y_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    hY_compact.isSeqCompact fun j ↦ subset_closure (mem_range_self j)
  let Φ_lim : ℝ → Matrix (Fin n) (Fin n) ℝ := IccExtend zero_le_one Y_lim.toContinuousMap
  have hunif : TendstoUniformlyOn (fun r t ↦ stateTransition (K (φ r)) t) Φ_lim atTop
      (Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩; rw [dist_comm]
    calc dist (stateTransition (K (φ r)) t) (Φ_lim t)
      _ = dist (Y (φ r) ⟨t, ht⟩) (Y_lim ⟨t, ht⟩) := by
          simp [Y, Φ_lim, IccExtend_of_mem zero_le_one _ ht]
      _ < ε := (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hN r hr)
  have hΦ_lim_cont : ContinuousOn Φ_lim (Icc (0 : ℝ) 1) :=
    hunif.continuousOn
      (Eventually.of_forall fun j ↦ continuousOn_stateTransition (K := K (φ j))).frequently
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1, Φ_lim t = 1 + ∫ s in (0 : ℝ)..t, K_lim s * Φ_lim s := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    have hsub_ioc : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans hsub
    have hrem_tend : Tendsto
        (fun r ↦ ∫ s in (0 : ℝ)..t, K (φ r) s * (stateTransition (K (φ r)) s - Φ_lim s))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set η : ℝ := ε / (S_M + 1)
      have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif η hη)
      refine ⟨N, fun r hr ↦ ?_⟩; rw [dist_zero_right]
      have hnorm_i := (intervalIntegrable_sub_Icc (hK (φ r)).integrableOn_norm ht).mul_const η
      have hle1 : ‖∫ s in (0 : ℝ)..t, K (φ r) s * (stateTransition (K (φ r)) s - Φ_lim s)‖ ≤
          (∫ s in (0 : ℝ)..t, ‖K (φ r) s‖) * η := by
        rw [← intervalIntegral.integral_mul_const]
        refine norm_intervalIntegral_le_of_le ht.1 hnorm_i fun s hs ↦ ?_
        have hdist : ‖stateTransition (K (φ r)) s - Φ_lim s‖ ≤ η := by
          have := hN r hr s (hsub hs); rw [dist_comm, dist_eq_norm] at this; exact this.le
        exact (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
      have hle2 := (intervalIntegral_nonneg_le_one (hK (φ r)).integrableOn_norm
        (fun _ ↦ norm_nonneg _) ht).trans (hL1 (φ r))
      have hsm_lt : S_M * η < (S_M + 1) * η := mul_lt_mul_of_pos_right (lt_add_one S_M) hη
      have hdiv_sm : (S_M + 1) * η = ε := by
        dsimp [η]; field_simp [show S_M + 1 ≠ 0 by positivity]
      exact ((hle1.trans (mul_le_mul_of_nonneg_right hle2 hη.le)).trans_lt hsm_lt).trans_eq hdiv_sm
    have hweak_t : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, K (φ r) s * Φ_lim s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, K_lim s * Φ_lim s)) := by
      have hentry : ∀ (i l : Fin n),
          Tendsto (fun r ↦ (∫ s in (0 : ℝ)..t, K (φ r) s * Φ_lim s) i l) atTop
            (𝓝 ((∫ s in (0 : ℝ)..t, K_lim s * Φ_lim s) i l)) := by
        intro i l; classical
        let E_il : Matrix (Fin n) (Fin n) ℝ := Matrix.single i l 1
        let Ψ₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ E_il * (Φ_lim s)ᵀ
        let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := (Ioc (0 : ℝ) t).indicator Ψ₀
        have hΨ₀_l2 : IsSquareIntegrableOn Ψ₀ := isSquareIntegrableOn_of_continuousOn
          (continuousOn_matrix_mul continuousOn_const
            ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn
              hΦ_lim_cont))
        have hΨ_l2 : IsSquareIntegrableOn Ψ := MemLp.of_le_mul (c := 1) hΨ₀_l2
          (hΨ₀_l2.aestronglyMeasurable.indicator measurableSet_Ioc)
          (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioc (0 : ℝ) t <;> simp [Ψ, hs])
        have h_entry_eq : ∀ G : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn G →
            (∫ s in (0 : ℝ)..t, G s * Φ_lim s) i l =
              ∫ s in (0 : ℝ)..1, ((Ψ s)ᵀ * G s).trace := fun G hG ↦ by
          have hGΦ_ii :=
            intervalIntegrable_sub_Icc (hG.mul_continuousOn hΦ_lim_cont).integrableOn ht
          have hcomm : (∫ s in (0 : ℝ)..t, G s * Φ_lim s) i l =
              ∫ s in (0 : ℝ)..t, (G s * Φ_lim s) i l :=
            ((matrixEntryCLM i l).intervalIntegral_comp_comm hGΦ_ii).symm
          rw [hcomm, intervalIntegral.integral_of_le ht.1,
            ← integral_Icc_eq_intervalIntegral zero_le_one]
          have hind_eq : (fun s ↦ ((Ψ s)ᵀ * G s).trace) =
              (Ioc (0 : ℝ) t).indicator (fun s ↦ (G s * Φ_lim s) i l) := by
            ext s; by_cases hs : s ∈ Ioc (0 : ℝ) t
            · simp only [Ψ, Ψ₀, hs, indicator_of_mem]
              have hcyc : (((E_il * (Φ_lim s)ᵀ)ᵀ) * G s).trace =
                  (E_ilᵀ * (G s * Φ_lim s)).trace := by
                calc (((E_il * (Φ_lim s)ᵀ)ᵀ) * G s).trace
                  _ = (Φ_lim s * (E_ilᵀ * G s)).trace := by
                      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
                  _ = (E_ilᵀ * (G s * Φ_lim s)).trace := by
                      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
              rw [hcyc]
              simp only [E_il, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                Matrix.transpose_apply, Matrix.single_apply]
              rw [Finset.sum_eq_single l]
              · rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [hji.symm]
                · simp
              · intro b _ hbl
                exact Finset.sum_eq_zero fun j _ ↦ by
                  simp [show ¬(i = j ∧ l = b) from fun h ↦ hbl h.2.symm]
              · simp
            · simp [Ψ, hs]
          rw [hind_eq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub_ioc]
        simp_rw [h_entry_eq (K (φ _)) (hK (φ _)), h_entry_eq K_lim hK_lim]
        exact (hweak Ψ hΨ_l2).comp hφ_mono.tendsto_atTop
      have hdecomp : ∀ M_mat : Matrix (Fin n) (Fin n) ℝ,
          M_mat = ∑ i : Fin n, ∑ l : Fin n, M_mat i l • Matrix.single i l (1 : ℝ) := by
        classical intro M_mat; ext i l
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single l] <;> simp_all
      conv => arg 1; intro r; rw [hdecomp (∫ s in (0 : ℝ)..t, K (φ r) s * Φ_lim s)]
      rw [hdecomp (∫ s in (0 : ℝ)..t, K_lim s * Φ_lim s)]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun l _ ↦
        (hentry i l).smul_const _
    have hsum_tend : Tendsto
        (fun r ↦ (1 : Matrix (Fin n) (Fin n) ℝ) +
          ∫ s in (0 : ℝ)..t, K (φ r) s * stateTransition (K (φ r)) s)
        atTop (𝓝 (1 + ∫ s in (0 : ℝ)..t, K_lim s * Φ_lim s)) := by
      have hcomb := (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ))).add
        (hrem_tend.add hweak_t)
      rw [zero_add] at hcomb
      refine hcomb.congr fun r ↦ ?_
      have hi1 := intervalIntegrable_sub_Icc
        ((hK (φ r)).mul_continuousOn (continuousOn_stateTransition (K := K (φ r)))).integrableOn ht
      have hi2 := intervalIntegrable_sub_Icc
        ((hK (φ r)).mul_continuousOn hΦ_lim_cont).integrableOn ht
      simp_rw [Matrix.mul_sub]; rw [intervalIntegral.integral_sub hi1 hi2, sub_add_cancel]
    have h_eq_r : ∀ r, stateTransition (K (φ r)) t =
        1 + ∫ s in (0 : ℝ)..t, K (φ r) s * stateTransition (K (φ r)) s :=
      fun r ↦ stateTransition_eq_one_add_intervalIntegral (hK (φ r)).integrableOn t ht
    exact tendsto_nhds_unique (hunif.tendsto_at ht) (by simpa only [← h_eq_r] using hsum_tend)
  exact ⟨φ, hφ_mono, hunif.congr_right
    (eqOn_stateTransition_of_eq_one_add_intervalIntegral hK_lim.integrableOn hΦ_lim_cont hsol)⟩

/-- **Weak lower semicontinuity of positive-semidefinite quadratic trace integrals.** -/
theorem integral_trace_quad_lim_le_of_weak_l2 {n : ℕ}
    {K : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {K_lim : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ} {B_lim : ℝ → Matrix (Fin n) (Fin n) ℝ} {M c : ℝ}
    (hK : ∀ r, IsSquareIntegrableOn (K r)) (hbdd : ∀ r, ∫ t in (0 : ℝ)..1, ‖K r t‖ ^ 2 ≤ M)
    (hK_lim : IsSquareIntegrableOn K_lim) (hB : ∀ r, ContinuousOn (B r) (Icc (0 : ℝ) 1))
    (hB_lim : ContinuousOn B_lim (Icc (0 : ℝ) 1))
    (hB_psd : ∀ t ∈ Icc (0 : ℝ) 1, (B_lim t).PosSemidef)
    (hB_unif : TendstoUniformlyOn B B_lim atTop (Icc (0 : ℝ) 1))
    (hweak : ∀ Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn Ψ →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K r t).trace) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_lim t).trace)))
    (hcost : Tendsto (fun r ↦ ∫ t in (0 : ℝ)..1, (K r t * B r t * (K r t)ᵀ).trace)
      atTop (𝓝 c)) :
    (∫ t in (0 : ℝ)..1, (K_lim t * B_lim t * (K_lim t)ᵀ).trace) ≤ c := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hdiff_zero : Tendsto
      (fun r ↦ ∫ t in (0 : ℝ)..1, (K r t * (B r t - B_lim t) * (K r t)ᵀ).trace) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    set η : ℝ := ε / M'
    have hη_pos : 0 < η := div_pos hε hM'_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hB_unif η hη_pos)
    refine ⟨N, fun r hr ↦ ?_⟩; rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have hi_norm := (intervalIntegrable_sub_Icc (hK r).integrableOn_norm_sq h1_mem).mul_const η
    have hle1 : ‖∫ t in (0 : ℝ)..1, (K r t * (B r t - B_lim t) * (K r t)ᵀ).trace‖ ≤
        (∫ t in (0 : ℝ)..1, ‖K r t‖ ^ 2) * η := by
      rw [← intervalIntegral.integral_mul_const]
      refine norm_intervalIntegral_le_of_le zero_le_one hi_norm fun t ht ↦ ?_
      have hdist : ‖B r t - B_lim t‖ ≤ η := by
        have := hN r hr t ht; rw [dist_comm, dist_eq_norm] at this; exact this.le
      rw [Real.norm_eq_abs]
      exact (abs_trace_quad_le (K r t) (B r t - B_lim t)).trans
        (mul_le_mul_of_nonneg_left hdist (sq_nonneg _))
    have hlt_m : max M 0 * η < M' * η :=
      mul_lt_mul_of_pos_right (lt_add_one (max M 0)) hη_pos
    have hdiv_m : M' * η = ε := by dsimp [η]; field_simp [hM'_pos.ne']
    exact ((hle1.trans (mul_le_mul_of_nonneg_right ((hbdd r).trans (le_max_left M 0))
      hη_pos.le)).trans_lt hlt_m).trans_eq hdiv_m
  have hcost_limB : Tendsto
      (fun r ↦ ∫ t in (0 : ℝ)..1, (K r t * B_lim t * (K r t)ᵀ).trace) atTop (𝓝 c) := by
    have hsub := hcost.sub hdiff_zero; rw [sub_zero] at hsub
    refine hsub.congr fun r ↦ ?_
    have hi1 := intervalIntegrable_sub_Icc ((hK r).integrableOn_trace_quad (hB r)) h1_mem
    have hi2 : IntervalIntegrable
        (fun t ↦ (K r t * (B r t - B_lim t) * (K r t)ᵀ).trace) volume 0 1 :=
      intervalIntegrable_sub_Icc ((hK r).integrableOn_trace_quad ((hB r).sub hB_lim)) h1_mem
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; ext t; simp [Matrix.mul_sub, Matrix.sub_mul, sub_sub_cancel]
  have hpt_ineq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A A₀ : Matrix (Fin n) (Fin n) ℝ,
      (A₀ * B_lim t * A₀ᵀ).trace + 2 * ((A₀ * B_lim t)ᵀ * (A - A₀)).trace ≤
        (A * B_lim t * Aᵀ).trace := by
    intro t ht A A₀
    have hpsd := hB_psd t ht
    have hsym : (B_lim t)ᵀ = B_lim t := (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian).eq
    set D : Matrix (Fin n) (Fin n) ℝ := A - A₀
    have hnonneg : 0 ≤ (D * B_lim t * Dᵀ).trace := by
      have hrow : ∀ i : Fin n, (D * B_lim t * Dᵀ) i i =
          star (fun j ↦ D i j) ⬝ᵥ (B_lim t *ᵥ fun j ↦ D i j) := fun i ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
          star_trivial]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Matrix.trace]
      exact Finset.sum_nonneg fun i _ ↦ by
        rw [Matrix.diag_apply, hrow i]; simpa using hpsd.re_dotProduct_nonneg (fun j ↦ D i j)
    have hexpand : (A * B_lim t * Aᵀ).trace -
        ((A₀ * B_lim t * A₀ᵀ).trace + 2 * ((A₀ * B_lim t)ᵀ * D).trace) =
        (D * B_lim t * Dᵀ).trace := by
      have hA : A = A₀ + D := by simp [D]
      have hcross1 : (D * B_lim t * A₀ᵀ).trace = ((A₀ * B_lim t)ᵀ * D).trace := by
        calc (D * B_lim t * A₀ᵀ).trace
          _ = ((B_lim t * A₀ᵀ) * D).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = ((A₀ * B_lim t)ᵀ * D).trace := by rw [Matrix.transpose_mul, hsym]
      have hcross2 : (A₀ * B_lim t * Dᵀ).trace = ((A₀ * B_lim t)ᵀ * D).trace := by
        rw [← Matrix.trace_transpose (A₀ * B_lim t * Dᵀ)]
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
          Matrix.trace_mul_comm D (A₀ * B_lim t)ᵀ
      rw [hA]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.trace_add]
      linarith
    linarith
  let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ K_lim t * B_lim t
  have hΨ : IsSquareIntegrableOn Ψ := hK_lim.mul_continuousOn hB_lim
  set L₀ : ℝ := ∫ t in (0 : ℝ)..1, (K_lim t * B_lim t * (K_lim t)ᵀ).trace
  have hlhs_tend : Tendsto
      (fun r ↦ L₀ + 2 * ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * (K r t - K_lim t)).trace)
      atTop (𝓝 L₀) := by
    have hw := (hweak Ψ hΨ).sub_const (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_lim t).trace)
    rw [sub_self] at hw
    have hw' : Tendsto
        (fun r ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * (K r t - K_lim t)).trace) atTop (𝓝 0) :=
      hw.congr fun r ↦ by
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_sub_Icc (hΨ.integrableOn_trace_transpose_mul (hK r)) h1_mem)
          (intervalIntegrable_sub_Icc (hΨ.integrableOn_trace_transpose_mul hK_lim) h1_mem)]
        congr 1; ext t; rw [Matrix.mul_sub, Matrix.trace_sub]
    simpa using tendsto_const_nhds.add (hw'.const_mul 2)
  refine le_of_tendsto_of_tendsto hlhs_tend hcost_limB (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  have hi0 := intervalIntegrable_sub_Icc (hK_lim.integrableOn_trace_quad hB_lim) h1_mem
  have hi_lin := intervalIntegrable_sub_Icc
    (hΨ.integrableOn_trace_transpose_mul ((hK r).sub hK_lim)) h1_mem
  have hi_rhs := intervalIntegrable_sub_Icc ((hK r).integrableOn_trace_quad hB_lim) h1_mem
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi0 (hi_lin.const_mul 2)]
  exact intervalIntegral.integral_mono_on zero_le_one (hi0.add (hi_lin.const_mul 2)) hi_rhs
    fun t ht ↦ hpt_ineq t ht (K r t) (K_lim t)

/-- Almost-everywhere skew-symmetry is preserved under weak $L^2([0, 1])$ convergence. -/
theorem ae_skew_of_weak_l2 {n : ℕ} {Ω : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Ω_lim : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΩ_lim : IsSquareIntegrableOn Ω_lim)
    (hskew : ∀ j, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (Ω j t)ᵀ = -Ω j t)
    (hweak : ∀ Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn Ψ →
      Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * Ω j t).trace) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * Ω_lim t).trace))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (Ω_lim t)ᵀ = -Ω_lim t := by
  have hint_zero : ∫ t in Icc (0 : ℝ) 1, ‖(Ω_lim t)ᵀ + Ω_lim t‖ ^ 2 = 0 := by
    rw [integral_Icc_eq_intervalIntegral zero_le_one]
    let W : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (Ω_lim t)ᵀ + Ω_lim t
    let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ W t + (W t)ᵀ
    have hW : IsSquareIntegrableOn W := hΩ_lim.transpose.add hΩ_lim
    have hΨ : IsSquareIntegrableOn Ψ := hW.add hW.transpose
    have hΨ_symm : ∀ t, (Ψ t).IsSymm := fun t ↦ by rw [Matrix.IsSymm]; simp [Ψ, add_comm]
    have hseq_zero : ∀ j, ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * Ω j t).trace = 0 := fun j ↦ by
      rw [← integral_Icc_eq_intervalIntegral zero_le_one]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hskew j] with t ht
      rw [(hΨ_symm t).eq]; exact trace_mul_eq_zero_of_isSymm_of_skew (hΨ_symm t) ht
    have hlim_zero := tendsto_nhds_unique (hweak Ψ hΨ)
      (by simpa only [hseq_zero] using tendsto_const_nhds)
    have hident : (fun t ↦ ‖W t‖ ^ 2) = fun t ↦ ((Ψ t)ᵀ * Ω_lim t).trace := by
      ext t
      have hW_tr : (W t)ᵀ = W t := by
        simp [W, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hΨ_tr : (Ψ t)ᵀ = 2 • W t := by
        simp [Ψ, Matrix.transpose_add, hW_tr, two_smul]
      have h4 : (W t * W t).trace = (W t * (Ω_lim t)ᵀ).trace + (W t * Ω_lim t).trace := by
        conv_lhs => rw [show W t = (Ω_lim t)ᵀ + Ω_lim t from rfl, Matrix.mul_add, Matrix.trace_add]
      have h5 : (W t * (Ω_lim t)ᵀ).trace = (W t * Ω_lim t).trace := by
        rw [← Matrix.trace_transpose (W t * (Ω_lim t)ᵀ), Matrix.transpose_mul,
          Matrix.transpose_transpose, hW_tr, Matrix.trace_mul_comm]
      rw [frobenius_norm_sq_eq_trace_transpose_mul, hW_tr, hΨ_tr, Matrix.smul_mul,
        Matrix.trace_smul, nsmul_eq_mul]
      norm_cast; linarith
    rw [show (fun t ↦ ‖(Ω_lim t)ᵀ + Ω_lim t‖ ^ 2) = fun t ↦ ((Ψ t)ᵀ * Ω_lim t).trace from hident,
      hlim_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ sq_nonneg ‖(Ω_lim t)ᵀ + Ω_lim t‖)
    (hΩ_lim.transpose.add hΩ_lim).integrableOn_norm_sq).mp hint_zero] with t ht
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))

end WeakCompactness

end Papers.arxiv_2505_01975
