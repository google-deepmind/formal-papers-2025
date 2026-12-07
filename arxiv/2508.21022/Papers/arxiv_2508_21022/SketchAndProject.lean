module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2508_21022.Models

import Mathlib.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Regularized Projector Contraction and Randomized Block Kaczmarz Convergence

This module formalizes Loewner and spectral-norm contractions of regularized row-space projectors
and expected projectors (`P(S) ≼ I`, `‖P̄‖ ≤ 1`, `α ≤ 1`), subspace invariance of
`(ker P̄)ᗮ`, and linear convergence of regularized randomized block Kaczmarz under general and
squared-volume-sampled row mini-batch distributions (`arXiv:2508.21022v3`, Section 3.3) under
standard Lean axioms.

## Main declarations

1. **Regularized projector and expected projector bounds**:
   `posSemidef_regProj_sub_sq`, `posSemidef_one_sub_expectedProj`, `l2_opNorm_expectedProj_le_one`,
   `sketchRate_le_one`, `minPosSingularValue_mul_norm_sq_le_inner_of_posSemidef`,
   `ker_toEuclideanLin_le_ker_expectedProj`.
2. **Regularized randomized block Kaczmarz Markov chain and linear convergence**:
   `regBlockKaczmarzIterPMF`, `regBlockKaczmarzIterPMF_def`,
   `support_finite_regBlockKaczmarzIterPMF`, `regBlockKaczmarzStep_sub_eq`,
   `mem_orthogonal_ker_expectedProj_of_mem_support_regBlockKaczmarzIterPMF`,
   `expected_norm_sq_regBlockKaczmarzIterPMF_le_of_mem_orthogonal_ker`,
   `expected_norm_sq_regBlockKaczmarzIterPMF_le`,
   `expected_norm_sq_regBlockKaczmarzIterPMF_le_of_unique`,
   `expected_norm_sq_regBlockKaczmarzIterPMF_svsPMF_le`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 3.3.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

private lemma posSemidef_sub_mul_self_of_posSemidef_of_one_sub {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    (P - P * P).PosSemidef := by
  have h1 := hP.mul_mul_conjTranspose_same (1 - P)
  have h2 := h1P.mul_mul_conjTranspose_same P
  rw [h1P.isHermitian.eq] at h1; rw [hP.isHermitian.eq] at h2
  have halg : (1 - P) * P * (1 - P) + P * (1 - P) * P = P - P * P := by noncomm_ring
  exact halg ▸ h1.add h2

/-- Positive semidefiniteness of `P(S) - P(S)²` for the regularized row-space projector
`P(S) = regProj J lam S` when `0 ≤ lam`. -/
theorem posSemidef_regProj_sub_sq {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (S : RowBatch m k) :
    (regProj J lam S - regProj J lam S * regProj J lam S).PosSemidef :=
  posSemidef_sub_mul_self_of_posSemidef_of_one_sub
    (posSemidef_regProj J hlam S) (posSemidef_one_sub_regProj J hlam S)

private lemma sum_toReal_pmf_rowBatch {m k : ℕ} (μ : PMF (RowBatch m k)) :
    ∑ S : RowBatch m k, (μ S).toReal = 1 := by
  have htsum : ∑' S : RowBatch m k, μ S = 1 := μ.tsum_coe
  rw [tsum_eq_sum (s := Finset.univ) (fun S hS ↦ (hS (Finset.mem_univ S)).elim)] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum (fun S _ ↦ μ.apply_ne_top S), ENNReal.toReal_one] at hreal

private lemma posSemidef_sum_smul_univ {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (M : ι → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i, (M i).PosSemidef) :
    (∑ i : ι, w i • M i).PosSemidef := by
  classical
  refine Finset.sum_induction (fun i ↦ w i • M i) (fun A ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero (fun i _ ↦ (hM i).smul (hw i))

/-- Loewner contraction `expectedProj μ J lam ≼ 1` (stated as
`(1 - expectedProj μ J lam).PosSemidef`) when `0 ≤ lam`. -/
theorem posSemidef_one_sub_expectedProj {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 - expectedProj μ J lam).PosSemidef := by
  have hexp : 1 - expectedProj μ J lam =
      ∑ S : RowBatch m k, (μ S).toReal • (1 - regProj J lam S) := by
    rw [expectedProj_eq_sum]
    conv_lhs => rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), ← sum_toReal_pmf_rowBatch μ,
      Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ (smul_sub _ _ _).symm
  rw [hexp]
  exact posSemidef_sum_smul_univ (fun S ↦ (μ S).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun S ↦ 1 - regProj J lam S) (fun S ↦ posSemidef_one_sub_regProj J hlam S)

private lemma toEuclideanLin_eigenvectorBasis_of_isHermitian {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (i : Fin n) :
    P.toEuclideanLin (hP.eigenvectorBasis i) = hP.eigenvalues i • hP.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 (hP.mulVec_eigenvectorBasis i)

private lemma inner_toEuclideanLin_self_of_isHermitian {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪P.toEuclideanLin x, y⟫_ℝ = ⟪x, P.toEuclideanLin y⟫_ℝ := by
  have hPT : Pᵀ = P := by simpa [Matrix.IsHermitian] using hP
  rw [← hPT, inner_toEuclideanLin_transpose_left, hPT]

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_sub_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 - M).toEuclideanLin x = x - M.toEuclideanLin x := by
  ext i; change ((1 - M) *ᵥ x.ofLp) i = x.ofLp i - (M *ᵥ x.ofLp) i; simp [Matrix.sub_mulVec]

/-- Spectral norm contraction `‖expectedProj μ J lam‖ ≤ 1` when `0 ≤ lam`. -/
theorem l2_opNorm_expectedProj_le_one {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖expectedProj μ J lam‖ ≤ 1 := by
  let P := expectedProj μ J lam
  have hP := posSemidef_expectedProj μ J hlam
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hP.isHermitian]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
  let b := hP.isHermitian.eigenvectorBasis
  have hnonneg := matSeminormSq_nonneg (posSemidef_one_sub_expectedProj μ J hlam) (b i)
  rw [matSeminormSq_def, toEuclideanLin_one_sub_apply,
    toEuclideanLin_eigenvectorBasis_of_isHermitian hP.isHermitian i, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hnonneg
  linarith

/-- The sketch-and-project rate constant `sketchRate μ J lam` is at most `1` when `0 ≤ lam`. -/
theorem sketchRate_le_one {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sketchRate μ J lam ≤ 1 :=
  sketchRate_def μ J lam ▸ (expectedProj μ J lam).minPosSingularValue_le_opNorm.trans
    (l2_opNorm_expectedProj_le_one μ J hlam)

private lemma norm_sq_and_inner_eigenbasis_of_isHermitian {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ⟪hM.eigenvectorBasis i, x⟫_ℝ ^ 2 ∧
      ⟪x, M.toEuclideanLin x⟫_ℝ =
        ∑ i : Fin n, hM.eigenvalues i * ⟪hM.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let b := hM.eigenvectorBasis
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b i), sq]
  · rw [← b.sum_inner_mul_inner x (M.toEuclideanLin x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_toEuclideanLin_self_of_isHermitian hM (b i) x,
      toEuclideanLin_eigenvectorBasis_of_isHermitian hM i, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_comm x (b i)]; ring

/-- Rayleigh quotient lower bound on `(ker P)ᗮ` for a positive-semidefinite real matrix `P`:
`P.minPosSingularValue * ‖x‖² ≤ ⟪x, P x⟫` whenever `x ∈ (ker P.toEuclideanLin)ᗮ`. -/
theorem minPosSingularValue_mul_norm_sq_le_inner_of_posSemidef {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (LinearMap.ker P.toEuclideanLin)ᗮ) :
    P.minPosSingularValue * ‖x‖ ^ 2 ≤ ⟪x, P.toEuclideanLin x⟫_ℝ := by
  let b := hP.isHermitian.eigenvectorBasis
  rcases norm_sq_and_inner_eigenbasis_of_isHermitian hP.isHermitian x with ⟨hnorm_sq, hquad⟩
  rw [hnorm_sq, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases heig : hP.isHermitian.eigenvalues i = 0
  · have hker : b i ∈ LinearMap.ker P.toEuclideanLin := by
      rw [LinearMap.mem_ker, toEuclideanLin_eigenvectorBasis_of_isHermitian hP.isHermitian i,
        heig, zero_smul]
    rw [heig, (Submodule.mem_orthogonal _ _).mp hx (b i) hker]; simp
  · have hbi_orth : b i ∈ (LinearMap.ker P.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hmul : hP.isHermitian.eigenvalues i * ⟪w, b i⟫_ℝ = 0 := by
        rw [← inner_smul_right, ← toEuclideanLin_eigenvectorBasis_of_isHermitian hP.isHermitian i,
          ← inner_toEuclideanLin_self_of_isHermitian hP.isHermitian, LinearMap.mem_ker.mp hw,
          inner_zero_left]
      exact (mul_eq_zero.mp hmul).resolve_left heig
    have hsv := P.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hbi_orth
    rw [toEuclideanLin_eigenvectorBasis_of_isHermitian hP.isHermitian i, norm_smul,
      b.orthonormal.1 i, mul_one, mul_one, Real.norm_of_nonneg (hP.eigenvalues_nonneg i)] at hsv
    exact mul_le_mul_of_nonneg_right hsv (sq_nonneg _)

/-- Inclusion `ker J ⊆ ker (expectedProj μ J lam)` relating the null space of the linear system
to that of the expected regularized projector. -/
theorem ker_toEuclideanLin_le_ker_expectedProj {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    LinearMap.ker J.toEuclideanLin ≤ LinearMap.ker (expectedProj μ J lam).toEuclideanLin := by
  intro x hx; rw [LinearMap.mem_ker] at hx ⊢
  rw [expectedProj_eq_transpose_mul_expectedWeight_mul, toEuclideanLin_mul_apply, hx, map_zero]

/-- Marginal parameter law at step `t` of regularized randomized block Kaczmarz starting at `θ₀`
with row-batch distribution `μ`. -/
noncomputable def regBlockKaczmarzIterPMF {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (μ : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : PMF (EuclideanSpace ℝ (Fin n)) :=
  markovIterPMF θ₀ (fun _ θ ↦ μ.map (fun S ↦ regBlockKaczmarzStep J b lam S θ)) t

/-- Definitional expansion of `regBlockKaczmarzIterPMF`. -/
theorem regBlockKaczmarzIterPMF_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (μ : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    regBlockKaczmarzIterPMF J b lam μ θ₀ t =
      markovIterPMF θ₀ (fun _ θ ↦ μ.map (fun S ↦ regBlockKaczmarzStep J b lam S θ)) t := by rfl

/-- Finite support of `regBlockKaczmarzIterPMF`. -/
theorem support_finite_regBlockKaczmarzIterPMF {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (μ : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (regBlockKaczmarzIterPMF J b lam μ θ₀ t).support.Finite :=
  support_finite_markovIterPMF θ₀ _
    (fun _ _ ↦ support_finite_map_of_support_finite μ (Set.toFinite _) _) t

/-- Error-contraction identity `(θ' - θ*) = (I - P(S))(θ - θ*)` for a single regularized block
Kaczmarz step when `J θ* = b`. -/
theorem regBlockKaczmarzStep_sub_eq {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {θ_star : EuclideanSpace ℝ (Fin n)}
    (hsol : J.toEuclideanLin θ_star = b) (lam : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    regBlockKaczmarzStep J b lam S θ - θ_star =
      (1 - regProj J lam S).toEuclideanLin (θ - θ_star) := by
  rw [regBlockKaczmarzStep_def, ← hsol, subVec_toEuclideanLin, regProj_def,
    toEuclideanLin_one_sub_apply, toEuclideanLin_mul_apply, ← map_sub,
    show θ_star - θ = -(θ - θ_star) by abel, map_neg, map_neg]; abel

private lemma matSeminormSq_sub_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    matSeminormSq (P - P * P) x = ⟪x, P.toEuclideanLin x⟫_ℝ - ‖P.toEuclideanLin x‖ ^ 2 := by
  have hsub : (P - P * P).toEuclideanLin x = P.toEuclideanLin x - (P * P).toEuclideanLin x := by
    ext i; change ((P - P * P) *ᵥ x.ofLp) i = (P *ᵥ x.ofLp) i - ((P * P) *ᵥ x.ofLp) i
    simp [Matrix.sub_mulVec]
  rw [matSeminormSq_def, hsub, inner_sub_right, toEuclideanLin_mul_apply,
    ← inner_toEuclideanLin_self_of_isHermitian hP x (P.toEuclideanLin x),
    real_inner_self_eq_norm_sq]

private lemma toEuclideanLin_regProj_eq_zero_of_mem_ker_expectedProj {m n k : ℕ}
    {μ : PMF (RowBatch m k)} {J : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {S : RowBatch m k} (hS : S ∈ μ.support) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ LinearMap.ker (expectedProj μ J lam).toEuclideanLin) :
    (regProj J lam S).toEuclideanLin w = 0 := by
  have hsum_zero : ∑ S' : RowBatch m k,
      (μ S').toReal * ⟪w, (regProj J lam S').toEuclideanLin w⟫_ℝ = 0 := by
    calc ∑ S' : RowBatch m k, (μ S').toReal * ⟪w, (regProj J lam S').toEuclideanLin w⟫_ℝ
        = ⟪w, (∑ S' : RowBatch m k, (μ S').toReal • regProj J lam S').toEuclideanLin w⟫_ℝ := by
          rw [map_sum, LinearMap.sum_apply, inner_sum]
          exact Finset.sum_congr rfl fun S' _ ↦ by
            rw [map_smul, LinearMap.smul_apply, inner_smul_right]
      _ = ⟪w, (expectedProj μ J lam).toEuclideanLin w⟫_ℝ := by rw [expectedProj_eq_sum]
      _ = 0 := by rw [LinearMap.mem_ker.mp hw, inner_zero_right]
  have hterm_zero : (μ S).toReal * ⟪w, (regProj J lam S).toEuclideanLin w⟫_ℝ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun S' _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by simpa only [matSeminormSq_def] using
        matSeminormSq_nonneg (posSemidef_regProj J hlam S') w)).mp hsum_zero S (Finset.mem_univ S)
  have hquad_zero : ⟪w, (regProj J lam S).toEuclideanLin w⟫_ℝ = 0 :=
    (mul_eq_zero.mp hterm_zero).resolve_left
      (ENNReal.toReal_pos ((PMF.mem_support_iff μ S).mp hS) (μ.apply_ne_top S)).ne'
  let P := regProj J lam S
  have hsub := matSeminormSq_nonneg (posSemidef_regProj_sub_sq J hlam S) w
  rw [matSeminormSq_sub_mul_self (posSemidef_regProj J hlam S).isHermitian, hquad_zero] at hsub
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Invariance of `(ker (expectedProj μ J lam))ᗮ` for the error `θ - θ*` along the support of
`regBlockKaczmarzIterPMF` when `J θ* = b` and `0 ≤ lam`. -/
theorem mem_orthogonal_ker_expectedProj_of_mem_support_regBlockKaczmarzIterPMF {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {θ_star : EuclideanSpace ℝ (Fin n)} (hsol : J.toEuclideanLin θ_star = b)
    {lam : ℝ} (hlam : 0 ≤ lam) (μ : PMF (RowBatch m k))
    {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ - θ_star ∈ (LinearMap.ker (expectedProj μ J lam).toEuclideanLin)ᗮ) :
    ∀ (t : ℕ) {θ : EuclideanSpace ℝ (Fin n)},
      θ ∈ (regBlockKaczmarzIterPMF J b lam μ θ₀ t).support →
        θ - θ_star ∈ (LinearMap.ker (expectedProj μ J lam).toEuclideanLin)ᗮ
  | 0, θ, hθ => by
    rw [regBlockKaczmarzIterPMF_def, markovIterPMF_zero, PMF.support_pure,
      Set.mem_singleton_iff] at hθ
    rwa [hθ]
  | t + 1, θ, hθ => by
    rw [regBlockKaczmarzIterPMF_def, markovIterPMF_succ, PMF.mem_support_bind_iff] at hθ
    rcases hθ with ⟨θ_prev, hθ_prev, hstep⟩
    rw [PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨S, hS, rfl⟩
    have hprev := mem_orthogonal_ker_expectedProj_of_mem_support_regBlockKaczmarzIterPMF
      J hsol hlam μ hθ₀ t hθ_prev
    rw [regBlockKaczmarzStep_sub_eq J hsol lam S θ_prev, Submodule.mem_orthogonal]
    intro w hw
    rw [toEuclideanLin_one_sub_apply, inner_sub_right,
      (Submodule.mem_orthogonal _ _).mp hprev w hw,
      ← inner_toEuclideanLin_self_of_isHermitian (posSemidef_regProj J hlam S).isHermitian,
      toEuclideanLin_regProj_eq_zero_of_mem_ker_expectedProj hlam hS hw, inner_zero_left, sub_zero]

private lemma norm_one_sub_regProj_sq_le {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (S : RowBatch m k) (e : EuclideanSpace ℝ (Fin n)) :
    ‖(1 - regProj J lam S).toEuclideanLin e‖ ^ 2 ≤
      ‖e‖ ^ 2 - ⟪e, (regProj J lam S).toEuclideanLin e⟫_ℝ := by
  let P := regProj J lam S
  have hsub := matSeminormSq_nonneg (posSemidef_regProj_sub_sq J hlam S) e
  rw [matSeminormSq_sub_mul_self (posSemidef_regProj J hlam S).isHermitian] at hsub
  have hexp : ‖(1 - P).toEuclideanLin e‖ ^ 2 =
      ‖e‖ ^ 2 - 2 * ⟪e, P.toEuclideanLin e⟫_ℝ + ‖P.toEuclideanLin e‖ ^ 2 := by
    rw [toEuclideanLin_one_sub_apply, norm_sub_sq_real]
  linarith

private lemma integral_norm_regBlockKaczmarzStep_sub_sq_le {m n k : ℕ}
    (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {θ_star : EuclideanSpace ℝ (Fin n)}
    (hsol : J.toEuclideanLin θ_star = b) {lam : ℝ} (hlam : 0 ≤ lam)
    {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ - θ_star ∈ (LinearMap.ker (expectedProj μ J lam).toEuclideanLin)ᗮ) :
    ∫ S, ‖regBlockKaczmarzStep J b lam S θ - θ_star‖ ^ 2 ∂μ.toMeasure ≤
      (1 - sketchRate μ J lam) * ‖θ - θ_star‖ ^ 2 := by
  let e := θ - θ_star
  have hstep_le : ∫ S, ‖regBlockKaczmarzStep J b lam S θ - θ_star‖ ^ 2 ∂μ.toMeasure ≤
      ‖e‖ ^ 2 - ⟪e, (expectedProj μ J lam).toEuclideanLin e⟫_ℝ := by
    rw [integral_rowBatch_eq_sum]
    have hsum_le : ∑ S : RowBatch m k,
          (μ S).toReal • ‖regBlockKaczmarzStep J b lam S θ - θ_star‖ ^ 2 ≤
        ∑ S : RowBatch m k,
          (μ S).toReal * (‖e‖ ^ 2 - ⟪e, (regProj J lam S).toEuclideanLin e⟫_ℝ) :=
      Finset.sum_le_sum fun S _ ↦ by
        rw [smul_eq_mul, regBlockKaczmarzStep_sub_eq J hsol lam S θ]
        exact mul_le_mul_of_nonneg_left
          (norm_one_sub_regProj_sq_le J hlam S e) ENNReal.toReal_nonneg
    refine hsum_le.trans_eq ?_
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_pmf_rowBatch μ, one_mul,
      expectedProj_eq_sum, map_sum, LinearMap.sum_apply, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, LinearMap.smul_apply, inner_smul_right]
  have hrayleigh : sketchRate μ J lam * ‖e‖ ^ 2 ≤
      ⟪e, (expectedProj μ J lam).toEuclideanLin e⟫_ℝ :=
    sketchRate_def μ J lam ▸ minPosSingularValue_mul_norm_sq_le_inner_of_posSemidef
      (posSemidef_expectedProj μ J hlam) hθ
  linarith

private lemma integral_mono_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) {f g : α → ℝ}
    (hle : ∀ x ∈ p.support, f x ≤ g x) :
    ∫ x, f x ∂p.toMeasure ≤ ∫ x, g x ∂p.toMeasure := by
  classical
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp f,
    p.integral_toMeasure_eq_sum_of_support_finite hp g]
  exact Finset.sum_le_sum fun x hx ↦ by
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hle x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg

/-- Subspace linear convergence of regularized randomized block Kaczmarz: if `J θ* = b`,
`0 ≤ lam`, and `θ₀ - θ* ∈ (ker (expectedProj μ J lam))ᗮ`, then the expected squared parameter
error contracts by `(1 - sketchRate μ J lam)^t`. -/
theorem expected_norm_sq_regBlockKaczmarzIterPMF_le_of_mem_orthogonal_ker {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {θ_star : EuclideanSpace ℝ (Fin n)} (hsol : J.toEuclideanLin θ_star = b)
    {lam : ℝ} (hlam : 0 ≤ lam) (μ : PMF (RowBatch m k))
    {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ - θ_star ∈ (LinearMap.ker (expectedProj μ J lam).toEuclideanLin)ᗮ) (t : ℕ) :
    ∫ θ, ‖θ - θ_star‖ ^ 2 ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure ≤
      (1 - sketchRate μ J lam) ^ t * ‖θ₀ - θ_star‖ ^ 2 := by
  induction t with
  | zero =>
    rw [regBlockKaczmarzIterPMF_def, markovIterPMF_zero, integral_pure_toMeasure, pow_zero, one_mul]
  | succ t ih =>
    rw [regBlockKaczmarzIterPMF_def, integral_markovIterPMF_succ θ₀ _
      (fun _ _ ↦ support_finite_map_of_support_finite μ (Set.toFinite _) _) t,
      ← regBlockKaczmarzIterPMF_def]
    have hmono : ∫ θ, (∫ θ', ‖θ' - θ_star‖ ^ 2
          ∂(μ.map (fun S ↦ regBlockKaczmarzStep J b lam S θ)).toMeasure)
          ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure ≤
        ∫ θ, (1 - sketchRate μ J lam) * ‖θ - θ_star‖ ^ 2
          ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure :=
      integral_mono_of_support_finite _
        (support_finite_regBlockKaczmarzIterPMF J b lam μ θ₀ t) fun θ hθ_supp ↦ by
          rw [integral_map_toMeasure_of_support_finite μ (Set.toFinite _) _ (fun θ' ↦ ‖θ' -
            θ_star‖ ^ 2)]
          exact integral_norm_regBlockKaczmarzStep_sub_sq_le μ J hsol hlam
            (mem_orthogonal_ker_expectedProj_of_mem_support_regBlockKaczmarzIterPMF
              J hsol hlam μ hθ₀ t hθ_supp)
    calc _ ≤ ∫ θ, (1 - sketchRate μ J lam) * ‖θ - θ_star‖ ^ 2
            ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure := hmono
      _ = (1 - sketchRate μ J lam) *
            ∫ θ, ‖θ - θ_star‖ ^ 2 ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure :=
          integral_const_mul _ _
      _ ≤ (1 - sketchRate μ J lam) * ((1 - sketchRate μ J lam) ^ t * ‖θ₀ - θ_star‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by linarith [sketchRate_le_one μ J hlam])
      _ = (1 - sketchRate μ J lam) ^ (t + 1) * ‖θ₀ - θ_star‖ ^ 2 := by rw [pow_succ']; ring

/-- Full-rank linear convergence of regularized randomized block Kaczmarz: when `J θ* = b`,
`0 ≤ lam`, and `ker (expectedProj μ J lam) = ⊥` (so `θ*` is the unique solution of `J θ = b`),
the expected squared parameter error contracts by `(1 - sketchRate μ J lam)^t` from every initial
guess `θ₀`. -/
theorem expected_norm_sq_regBlockKaczmarzIterPMF_le {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {θ_star : EuclideanSpace ℝ (Fin n)} (hsol : J.toEuclideanLin θ_star = b)
    {lam : ℝ} (hlam : 0 ≤ lam) (μ : PMF (RowBatch m k))
    (hker : LinearMap.ker (expectedProj μ J lam).toEuclideanLin = ⊥)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ∫ θ, ‖θ - θ_star‖ ^ 2 ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure ≤
      (1 - sketchRate μ J lam) ^ t * ‖θ₀ - θ_star‖ ^ 2 :=
  expected_norm_sq_regBlockKaczmarzIterPMF_le_of_mem_orthogonal_ker J hsol hlam μ
    (by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top) t

private lemma ker_toEuclideanLin_eq_bot_of_unique {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {θ_star : EuclideanSpace ℝ (Fin n)}
    (hsol : J.toEuclideanLin θ_star = b)
    (huniq : ∀ θ : EuclideanSpace ℝ (Fin n), J.toEuclideanLin θ = b → θ = θ_star) :
    LinearMap.ker J.toEuclideanLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hx' : J.toEuclideanLin (θ_star + x) = b := by
    rw [map_add, hsol, LinearMap.mem_ker.mp hx, add_zero]
  exact add_left_cancel ((huniq (θ_star + x) hx').trans (add_zero θ_star).symm)

private lemma subMat_toEuclideanLin_eq_zero_of_regProj_eq_zero {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (S : RowBatch m k)
    {w : EuclideanSpace ℝ (Fin n)} (hproj : (regProj J lam S).toEuclideanLin w = 0) :
    (subMat S J).toEuclideanLin w = 0 := by
  let A := subMat S J
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have h0 : (A.pinv * A).toEuclideanLin w = 0 := by rwa [regProj_def, regPinv_zero] at hproj
    have hmul := congrArg A.toEuclideanLin h0
    rwa [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self,
      map_zero] at hmul
  · let N : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + lam • 1
    have hAtA : (Aᵀ * A).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    have hN_pd : N.PosDef := (Matrix.PosDef.one.smul hpos).posSemidef_add hAtA
    have h0 : (N.pinv * (Aᵀ * A)).toEuclideanLin w = 0 := by
      rwa [regProj_def, regPinv_eq_pinv_mul_transpose hlam, Matrix.mul_assoc] at hproj
    have hmul := congrArg N.toEuclideanLin h0
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, Matrix.IsUnit.pinv_eq_inv hN_pd.isUnit,
      Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det N).mp hN_pd.isUnit),
      Matrix.one_mul, map_zero] at hmul
    have hnorm : ‖A.toEuclideanLin w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_transpose_left,
        ← toEuclideanLin_mul_apply, hmul, inner_zero_left]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

private lemma svsWeight_zero_pos_iff_linearIndependent {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (S : RowBatch m k) :
    0 < svsWeight J 0 S ↔ LinearIndependent ℝ (fun r : Fin k ↦ J (batchEmb S r)) := by
  let M : Matrix (Fin k) (Fin k) ℝ := subMat S J * (subMat S J)ᵀ
  have hM_def : svsWeight J 0 S = M.det := by simp [svsWeight_def, M]
  rw [hM_def]; constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]; intro c hc r
    have hAtc : (subMat S J)ᵀ *ᵥ c = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc j
    have hMc : M *ᵥ c = 0 := by
      dsimp only [M]; rw [← Matrix.mulVec_mulVec, hAtc, Matrix.mulVec_zero]
    have hc0 : c = 0 := by
      calc c = (M⁻¹ * M) *ᵥ c := by
            rw [Matrix.nonsing_inv_mul M (IsUnit.mk0 _ hdet.ne'), Matrix.one_mulVec]
        _ = M⁻¹ *ᵥ (M *ᵥ c) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMc, Matrix.mulVec_zero]
    exact congrFun hc0 r
  · intro hli
    refine lt_of_le_of_ne (by simpa only [hM_def] using svsWeight_nonneg J le_rfl S) fun h0 ↦ ?_
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0.symm
    have hsum0 : ∑ j : Fin n, ((subMat S J)ᵀ *ᵥ c) j ^ 2 = 0 := by
      have hdot : dotProduct c (M *ᵥ c) = 0 := by rw [hMc, dotProduct_zero]
      dsimp only [M] at hdot
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct] at hdot
      simpa only [sq] using hdot
    have hAtc : (subMat S J)ᵀ *ᵥ c = 0 := by
      ext j; exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j))
    have hlin : ∑ r : Fin k, c r • J (batchEmb S r) = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAtc j
    exact hc_ne (funext fun r ↦ Fintype.linearIndependent_iff.mp hli c hlin r)

private lemma exists_rowBatch_mem_svsWeight_pos {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    {i₀ : Fin m} (hi₀J : J i₀ ≠ 0) :
    ∃ S : RowBatch m k, i₀ ∈ S.rows ∧ 0 < svsWeight J lam S := by
  classical
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · obtain ⟨S₁, hS₁_pos⟩ : ∃ S₁ : RowBatch m k, 0 < svsWeight J 0 S₁ := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) fun S _ ↦ hall S, svsPartition_def J k 0]
    let valid : Finset (Finset (Fin m)) := Finset.univ.powerset.filter
      (fun s ↦ i₀ ∈ s ∧ LinearIndependent ℝ (fun x : s ↦ J x.1))
    have hsing : ({i₀} : Finset (Fin m)) ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_singleton_self i₀, ?_⟩
      rw [Fintype.linearIndependent_iff]; intro c hc x
      have hx : x = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp x.2)
      subst hx
      rw [Finset.univ_unique, Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right hi₀J
    obtain ⟨s_max, hs_mem, hs_max⟩ := Finset.exists_max_image valid Finset.card ⟨{i₀}, hsing⟩
    obtain ⟨_, hi₀_max, hli_max⟩ := Finset.mem_filter.mp hs_mem
    have hspan_all : ∀ j : Fin m, J j ∈ Submodule.span ℝ (Set.range fun x : s_max ↦ J x.1) := by
      intro j; by_contra hnot
      have hj_not : j ∉ s_max := fun hj ↦ hnot (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have hins_li : LinearIndependent ℝ (fun x : ↥(insert j s_max) ↦ J x.1) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        let xj : ↥(insert j s_max) := ⟨j, Finset.mem_insert_self j s_max⟩
        have hcj : c xj = 0 := by
          by_contra hcj_ne; apply hnot
          have h1 : c xj • J j = -(∑ y ∈ Finset.univ.erase xj, c y • J y.1) :=
            eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ _ (Finset.mem_univ xj)).trans hc)
          have heq : J j = (-(c xj)⁻¹) • ∑ y ∈ Finset.univ.erase xj, c y • J y.1 := by
            rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hcj_ne, one_smul]
          rw [heq]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy ↦ ?_)
          have hy_s := Finset.mem_of_mem_insert_of_ne y.2
            (fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h))
          exact Submodule.smul_mem _ (c y) (Submodule.subset_span ⟨⟨y.1, hy_s⟩, rfl⟩)
        have hrest : ∑ x : s_max, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • J x.1 = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xj), hcj, zero_smul, zero_add] at hc
          rw [← hc]
          refine Finset.sum_bij (fun (x : s_max) _ ↦ (⟨x.1, Finset.mem_insert_of_mem x.2⟩ :
              ↥(insert j s_max)))
            (fun x _ ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ hj_not (by have hxj : x.1 = j := congrArg Subtype.val h; exact hxj ▸ x.2),
                Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(insert j s_max) → Fin m) h))
            (fun y hy ↦ ⟨⟨y.1, Finset.mem_of_mem_insert_of_ne y.2
              (fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h))⟩, Finset.mem_univ _,
              Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
        have hd := Fintype.linearIndependent_iff.mp hli_max _ hrest
        intro y
        by_cases hy : y.1 = j
        · exact (Subtype.ext hy : y = xj) ▸ hcj
        · exact hd ⟨y.1, Finset.mem_of_mem_insert_of_ne y.2 hy⟩
      have hins_mem : insert j s_max ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_insert_of_mem hi₀_max, hins_li⟩
      linarith [hs_max (insert j s_max) hins_mem,
        show s_max.card < (insert j s_max).card by rw [Finset.card_insert_of_notMem hj_not]; omega]
    have hk_le : k ≤ s_max.card := by
      have hli₁ := (svsWeight_zero_pos_iff_linearIndependent J S₁).mp hS₁_pos
      choose u hu using fun r : Fin k ↦
        (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan_all (batchEmb S₁ r))
      have hli_u : LinearIndependent ℝ u := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        refine Fintype.linearIndependent_iff.mp hli₁ c ?_
        simp_rw [← hu, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hcx : (∑ r : Fin k, c r • u r) x = 0 := congrFun hc x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcx
        simp_rw [← smul_assoc, smul_eq_mul]
        rw [← Finset.sum_smul, hcx, zero_smul]
      have hcard := hli_u.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hcard
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (show k - 1 ≤ (s_max.erase i₀).card by rw [Finset.card_erase_of_mem hi₀_max]; omega)
    let rows := insert i₀ T
    have hrows_sub : rows ⊆ s_max :=
      Finset.insert_subset hi₀_max (hTsub.trans (Finset.erase_subset _ _))
    let S : RowBatch m k := ⟨rows, by
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl), hTcard]
      omega⟩
    refine ⟨S, Finset.mem_insert_self i₀ T, (svsWeight_zero_pos_iff_linearIndependent J S).mpr ?_⟩
    exact hli_max.comp
      (fun r : Fin k ↦ (⟨batchEmb S r, hrows_sub (batchEmb_mem_rows S r)⟩ : s_max))
      (fun _ _ h ↦ (batchEmb S).injective (Subtype.ext_iff.mp h))
  · have hkm : k ≤ m := le_of_svsPartition_pos hpart
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (show k - 1 ≤ (Finset.univ.erase i₀ : Finset (Fin m)).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega)
    let S : RowBatch m k := ⟨insert i₀ T, by
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl), hTcard]
      omega⟩
    exact ⟨S, Finset.mem_insert_self i₀ T, svsWeight_pos_of_lam_pos J hpos S⟩

private lemma ker_expectedProj_svsPMF_le {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    LinearMap.ker (expectedProj (svsPMF J k lam hlam hpart) J lam).toEuclideanLin ≤
      LinearMap.ker J.toEuclideanLin := by
  let ν := svsPMF J k lam hlam hpart
  intro w hw; rw [LinearMap.mem_ker]; by_contra hJw
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, (J.toEuclideanLin w).ofLp i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hJw (WithLp.ofLp_injective 2 (funext hall))
  have hi₀J : J i₀ ≠ 0 := fun hrow ↦ hi₀ <| by
    change (J *ᵥ w.ofLp) i₀ = 0; simp [Matrix.mulVec, dotProduct, hrow]
  obtain ⟨S, hi₀S, hwS⟩ := exists_rowBatch_mem_svsWeight_pos J hk hlam hpart hi₀J
  have hS_supp : S ∈ ν.support := by
    rw [PMF.mem_support_iff, svsPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos hwS hpart
  have hsub0 := subMat_toEuclideanLin_eq_zero_of_regProj_eq_zero hlam S
    (toEuclideanLin_regProj_eq_zero_of_mem_ker_expectedProj hlam hS_supp hw)
  let r : Fin k := (S.rows.orderIsoOfFin S.card_eq).symm ⟨i₀, hi₀S⟩
  have h0 : (subVec S (J.toEuclideanLin w)).ofLp r = 0 := by
    rw [subVec_toEuclideanLin, hsub0, WithLp.ofLp_zero, Pi.zero_apply]
  rw [subVec_apply, batchEmb_apply] at h0
  have hr : S.rows.orderEmbOfFin S.card_eq r = i₀ :=
    congrArg Subtype.val
      (OrderIso.apply_symm_apply (S.rows.orderIsoOfFin S.card_eq) ⟨i₀, hi₀S⟩)
  rw [hr] at h0
  exact hi₀ h0

/-- Unique-solution linear convergence of regularized randomized block Kaczmarz: if `J θ* = b`
is the unique solution of `J θ = b`, `0 ≤ lam`, and `ker (expectedProj μ J lam) ≤ ker J`, then
the expected squared parameter error contracts by `(1 - sketchRate μ J lam)^t`. -/
theorem expected_norm_sq_regBlockKaczmarzIterPMF_le_of_unique {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {θ_star : EuclideanSpace ℝ (Fin n)} (hsol : J.toEuclideanLin θ_star = b)
    (huniq : ∀ θ : EuclideanSpace ℝ (Fin n), J.toEuclideanLin θ = b → θ = θ_star)
    {lam : ℝ} (hlam : 0 ≤ lam) (μ : PMF (RowBatch m k))
    (hker_le : LinearMap.ker (expectedProj μ J lam).toEuclideanLin ≤ LinearMap.ker J.toEuclideanLin)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ∫ θ, ‖θ - θ_star‖ ^ 2 ∂(regBlockKaczmarzIterPMF J b lam μ θ₀ t).toMeasure ≤
      (1 - sketchRate μ J lam) ^ t * ‖θ₀ - θ_star‖ ^ 2 :=
  expected_norm_sq_regBlockKaczmarzIterPMF_le J hsol hlam μ
    (le_bot_iff.mp (hker_le.trans (le_of_eq (ker_toEuclideanLin_eq_bot_of_unique hsol huniq)))) θ₀ t

/-- Linear convergence of regularized randomized block Kaczmarz under squared volume sampling
(`arXiv:2508.21022v3`, Section 3.3): when `J θ* = b` is the unique
solution of `J θ = b`, `1 ≤ k`, `0 ≤ lam`, and `0 < svsPartition J k lam`, the expected squared
parameter error contracts by `(1 - sketchRate (svsPMF J k lam hlam hpart) J lam)^t` from every
initial guess `θ₀`. -/
theorem expected_norm_sq_regBlockKaczmarzIterPMF_svsPMF_le {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {θ_star : EuclideanSpace ℝ (Fin n)} (hsol : J.toEuclideanLin θ_star = b)
    (huniq : ∀ θ : EuclideanSpace ℝ (Fin n), J.toEuclideanLin θ = b → θ = θ_star)
    (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let ν := svsPMF J k lam hlam hpart
    ∫ θ, ‖θ - θ_star‖ ^ 2 ∂(regBlockKaczmarzIterPMF J b lam ν θ₀ t).toMeasure ≤
      (1 - sketchRate ν J lam) ^ t * ‖θ₀ - θ_star‖ ^ 2 :=
  expected_norm_sq_regBlockKaczmarzIterPMF_le_of_unique J hsol huniq hlam
    (svsPMF J k lam hlam hpart) (ker_expectedProj_svsPMF_le J hk hlam hpart) θ₀ t

end Papers.arxiv_2508_21022
end
