module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Kosut, Daniel A. Lidar, Herschel
   Rabitz, "A Fundamental Bound for Robust Quantum Gate Control", arXiv:2507.01215 (v2),
   https://arxiv.org/abs/2507.01215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01215.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm

/-!
# Anti-Hermitian Resolvents, Method of Averaging, and Bellman–Grönwall Error Bounds

Formalization of anti-Hermitian resolvent norm bounds and optimality, rank-refined Frobenius norm
inequalities, interaction-picture Hamiltonian uncertainty bounds (with a bath-Hamiltonian
counterexample), the non-periodic method-of-averaging gauge transformation, tent-window bounds,
and Coddington–Levinson Bellman–Grönwall propagator error bounds under standard Lean axioms.

## Source correspondence & formalization notes

Corresponds to `arXiv:2507.01215v2` (`final.tex`), Section 4.1
(`\label{eq:Omunc def}`, lines 1434–1478) and Appendix B (`\label{sec:avgThm}`, lines 2429–2675:
`\label{eq:r2v}`, Lemma 3 `\label{lem:K-inv-bound}`, `\label{eq:Dbnd1}`–`\label{eq:Ebnd3}`). In
`\label{eq:Omunc def}` (line 1454), `uncertaintyHamiltonian` retains `I_S ⊗ H_B` whereas
`interactionUncertaintyHam` cancels `I_S ⊗ H_B`; see
`exists_counterexample_uncertaintyHamiltonian_norm_bound` and `Papers/arxiv_2507_01215/README.md`.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_01215

open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator Topology

/-- Real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealAveraging {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Anti-Hermitian resolvent bounds and optimality -/
section AntiHermitianResolvent
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lower Euclidean norm bound `‖x‖ ≤ ‖(1 + K) x‖` for any anti-Hermitian matrix `K`. -/
theorem norm_le_norm_one_add_antiHermitian {K : Matrix n n ℂ} (hK : Kᴴ = -K)
    (x : EuclideanSpace ℂ n) : ‖x‖ ≤ ‖(1 + K).toEuclideanLin x‖ := by
  have hadj : ⟪x, K.toEuclideanLin x⟫_ℂ = -⟪K.toEuclideanLin x, x⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hK,
      map_neg, LinearMap.neg_apply, inner_neg_left]
  have hre : RCLike.re ⟪x, K.toEuclideanLin x⟫_ℂ = 0 := by
    have h1 : (⟪x, K.toEuclideanLin x⟫_ℂ).re = -(⟪K.toEuclideanLin x, x⟫_ℂ).re := by
      simpa using congr_arg Complex.re hadj
    have h2 : (⟪K.toEuclideanLin x, x⟫_ℂ).re = (⟪x, K.toEuclideanLin x⟫_ℂ).re := by
      simpa using inner_re_symm (𝕜 := ℂ) (K.toEuclideanLin x) x
    change (⟪x, K.toEuclideanLin x⟫_ℂ).re = 0; linarith
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show (1 + K).toEuclideanLin x = x + K.toEuclideanLin x by simp [map_add],
    norm_add_sq (𝕜 := ℂ), hre]; linarith [sq_nonneg ‖K.toEuclideanLin x‖]
/-- Nonvanishing determinant `(1 + K).det ≠ 0` for any anti-Hermitian matrix `K`. -/
theorem det_one_add_antiHermitian_ne_zero {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    (1 + K).det ≠ 0 := fun hdet0 ↦ by
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
  have hle := norm_le_norm_one_add_antiHermitian hK (WithLp.toLp 2 v)
  rw [show (1 + K).toEuclideanLin (WithLp.toLp 2 v) = 0 from by ext i; exact congr_fun hv0 i,
    norm_zero] at hle
  exact hv_ne (congr_arg WithLp.ofLp (norm_le_zero_iff.mp hle))
/-- Invertibility `IsUnit (1 + K)` for any anti-Hermitian matrix `K`. -/
theorem isUnit_one_add_antiHermitian {K : Matrix n n ℂ} (hK : Kᴴ = -K) : IsUnit (1 + K) :=
  (Matrix.isUnit_iff_isUnit_det (1 + K)).mpr (det_one_add_antiHermitian_ne_zero hK).isUnit
/-- Induced `2`-norm bound `‖(1 + K)⁻¹‖ ≤ 1` for every anti-Hermitian matrix `K`. -/
theorem l2_opNorm_inv_one_add_antiHermitian_le_one {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    ‖(1 + K)⁻¹‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_; rw [one_mul]
  have hle := norm_le_norm_one_add_antiHermitian hK (toEuclideanCLM (𝕜 := ℂ) (1 + K)⁻¹ y)
  rwa [← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
      (det_one_add_antiHermitian_ne_zero hK) y] at hle
omit [Fintype n] [DecidableEq n] in
/-- Multiplication by `-i` sends any anti-Hermitian matrix `K` to a Hermitian matrix. -/
theorem isHermitian_neg_I_smul_of_antiHermitian {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    ((-Complex.I) • K).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, hK, smul_neg, neg_smul]
/-- Spectral identity `‖(1 + K)⁻¹‖_F² = ∑_i (1 + λ_i²)⁻¹` for an anti-Hermitian matrix `K`. -/
theorem frobeniusNorm_inv_one_add_antiHermitian_sq_eq {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    frobeniusNorm ((1 + K)⁻¹) ^ 2 =
      ∑ i : n, (1 + (isHermitian_neg_I_smul_of_antiHermitian hK).eigenvalues i ^ 2)⁻¹ := by
  set hH := isHermitian_neg_I_smul_of_antiHermitian hK
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ Vᴴ ∈ Matrix.unitaryGroup n ℂ :=
    ⟨by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV,
      by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV,
      by simpa [star_eq_conjTranspose] using Unitary.star_mem hV⟩
  have hspec : (-Complex.I) • K = V * diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  set d : n → ℂ := fun i ↦ 1 + Complex.I * (hH.eigenvalues i : ℂ)
  have hd_ne : ∀ i : n, d i ≠ 0 := fun i h0 ↦
    zero_ne_one ((Complex.zero_re ▸ congr_arg Complex.re h0).symm.trans (by simp [d]))
  have h1K : 1 + K = V * diagonal d * Vᴴ := by
    have hK_eq : K = Complex.I • (V * diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) * Vᴴ) := by
      rw [← hspec, smul_smul]; norm_num
    rw [show diagonal d = 1 + Complex.I • diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) from by
        ext i j; by_cases hij : i = j <;> simp [d, hij],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV.1, Matrix.mul_smul, Matrix.smul_mul,
      ← hK_eq]
  have hinv : (1 + K)⁻¹ = V * diagonal (fun i ↦ (d i)⁻¹) * Vᴴ := Matrix.inv_eq_left_inv <| by
    have hdiag : diagonal (fun i ↦ (d i)⁻¹) * diagonal d = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := n) (α := ℂ) with i; exact inv_mul_cancel₀ (hd_ne i)
    rw [h1K]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hVV.2.1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), hdiag,
      Matrix.one_mul, hVV.1]
  rw [hinv, frobeniusNorm_mul_unitary _ hVV.2.2, frobeniusNorm_unitary_mul hV,
    frobeniusNorm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), diagonal_apply_eq, norm_inv, inv_pow,
    ← Complex.normSq_eq_norm_sq]; congr 1; simp [d, Complex.normSq_apply, sq]
/-- Frobenius-norm bound `‖(1 + K)⁻¹‖_F ≤ √(card n)` for every anti-Hermitian matrix `K`. -/
theorem frobeniusNorm_inv_one_add_antiHermitian_le_sqrt_card {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    frobeniusNorm ((1 + K)⁻¹) ≤ Real.sqrt (Fintype.card n) := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _)]
  refine Real.sqrt_le_sqrt ((frobeniusNorm_inv_one_add_antiHermitian_sq_eq hK).trans_le ?_)
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))).trans_eq (by simp)
omit [Fintype n] in
/-- Anti-Hermiticity of the pure-imaginary scalar multiple `(i α) • 1` for real `α`. -/
theorem conjTranspose_I_mul_real_smul_one (α : ℝ) :
    ((Complex.I * (α : ℂ)) • (1 : Matrix n n ℂ))ᴴ =
      -((Complex.I * (α : ℂ)) • (1 : Matrix n n ℂ)) := by
  rw [conjTranspose_smul, conjTranspose_one, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, neg_smul]
/-- Exact induced `2`-norm `‖(1 + (i α) • 1)⁻¹‖ = (√(1 + α²))⁻¹` on a nonempty index type. -/
theorem l2_opNorm_inv_one_add_I_smul_one [Nonempty n] (α : ℝ) :
    ‖(1 + (Complex.I * (α : ℂ)) • (1 : Matrix n n ℂ))⁻¹‖ = (Real.sqrt (1 + α ^ 2))⁻¹ := by
  set z : ℂ := 1 + Complex.I * (α : ℂ)
  have hz : z ≠ 0 := fun h0 ↦
    zero_ne_one ((Complex.zero_re ▸ congr_arg Complex.re h0).symm.trans (by simp [z]))
  rw [show (1 : Matrix n n ℂ) + (Complex.I * (α : ℂ)) • 1 = z • 1 by simp [z, add_smul, one_smul],
    Matrix.inv_eq_left_inv (B := z⁻¹ • (1 : Matrix n n ℂ))
      (by rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hz, one_smul]),
    norm_smul, norm_inv, l2_opNorm_of_mem_unitaryGroup (Submonoid.one_mem _), mul_one,
    Complex.norm_def]; congr 2; simp [z, Complex.normSq_apply, sq]
/-- Sharpness `1 ≤ C` of any uniform anti-Hermitian bound `‖(1 + K)⁻¹‖ ≤ C` on nonempty `n`. -/
theorem one_le_of_forall_antiHermitian_opNorm_inv_le [Nonempty n] {C : ℝ}
    (hC : ∀ K : Matrix n n ℂ, Kᴴ = -K → ‖(1 + K)⁻¹‖ ≤ C) : 1 ≤ C := by
  simpa [l2_opNorm_inv_one_add_I_smul_one 0] using
    hC ((Complex.I * ((0 : ℝ) : ℂ)) • 1) (conjTranspose_I_mul_real_smul_one 0)
/-- Sharpness `√(card n) ≤ C` of any uniform anti-Hermitian bound `‖(1 + K)⁻¹‖_F ≤ C`. -/
theorem sqrt_card_le_of_forall_antiHermitian_frobeniusNorm_inv_le {C : ℝ}
    (hC : ∀ K : Matrix n n ℂ, Kᴴ = -K → frobeniusNorm ((1 + K)⁻¹) ≤ C) :
    Real.sqrt (Fintype.card n) ≤ C := by simpa using hC 0 (by simp)
end AntiHermitianResolvent

/-! ### 2. Rank-refined Frobenius norm bounds -/
section RankRefinedFrobenius
/-- Rank-refined comparison `‖A‖_F ≤ √(rank A) ‖A‖` between Frobenius and induced `2`-norms. -/
theorem frobeniusNorm_le_sqrt_rank_mul_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) : frobeniusNorm A ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ := by
  classical
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have htr_re : frobeniusNorm A ^ 2 ≤ ‖(A * Aᴴ).trace‖ := by
    rw [← frobeniusNorm_conjTranspose A, frobeniusNorm_sq_eq_re_trace, conjTranspose_conjTranspose]
    exact Complex.re_le_norm _
  have htr_clm := ContinuousLinearMap.norm_traceCLM_le_finrank_range_mul
    (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) (A * Aᴴ))
  rw [show TauCeti.traceCLM ℂ (EuclideanSpace ℂ m)
        (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) (A * Aᴴ)) = (A * Aᴴ).trace by
      simp [TauCeti.traceCLM_apply, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq],
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.l2_opNorm_toEuclideanCLM] at htr_clm
  have hrange_le : Module.finrank ℂ (LinearMap.range (A * Aᴴ).toEuclideanLin) ≤ A.rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]; refine Submodule.finrank_mono ?_
    rw [show (A * Aᴴ).toEuclideanLin = A.toEuclideanLin.comp Aᴴ.toEuclideanLin by
      simp [toEuclideanLin, toLpLin_mul_same]]; exact LinearMap.range_comp_le_range _ _
  have hop : ‖A * Aᴴ‖ ≤ ‖A‖ ^ 2 :=
    (l2_opNorm_mul A Aᴴ).trans_eq (by rw [l2_opNorm_conjTranspose, sq])
  exact htr_re.trans (htr_clm.trans ((mul_le_mul (Nat.cast_le.mpr hrange_le) hop
    (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])))
/-- Submultiplicative Frobenius bound `‖A * B‖_F ≤ min(√(rank A), √(rank B)) (‖A‖ ‖B‖)`. -/
theorem frobeniusNorm_mul_le_min_sqrt_rank {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    frobeniusNorm (A * B) ≤
      min (Real.sqrt (A.rank : ℝ)) (Real.sqrt (B.rank : ℝ)) * (‖A‖ * ‖B‖) := by
  rw [min_mul_of_nonneg _ _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))]
  exact le_min
    ((frobeniusNorm_mul_le_mul_opNorm A B).trans ((mul_le_mul_of_nonneg_right
      (frobeniusNorm_le_sqrt_rank_mul_opNorm A) (norm_nonneg B)).trans_eq (mul_assoc _ _ _)))
    ((frobeniusNorm_mul_le_opNorm_mul A B).trans ((mul_le_mul_of_nonneg_left
      (frobeniusNorm_le_sqrt_rank_mul_opNorm B) (norm_nonneg A)).trans_eq (by ring)))
end RankRefinedFrobenius

/-! ### 3. Interaction-picture uncertainty bounds and bath-term counterexample -/

section UncertaintyBounds
private theorem isBoundedBilinearMap_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsBoundedBilinearMap ℝ (fun p : Matrix m m ℂ × Matrix n n ℂ ↦ p.1 ⊗ₖ p.2) :=
  { add_left := Matrix.add_kronecker, smul_left := Matrix.smul_kronecker
    add_right := Matrix.kronecker_add, smul_right := Matrix.kronecker_smul
    bound := ⟨1, zero_lt_one, fun A B ↦ by simpa only [one_mul] using l2_opNorm_kronecker_le A B⟩ }
private theorem continuousOn_conj_mul {m : Type*} [Fintype m] {U M : ℝ → Matrix m m ℂ} {T : ℝ}
    (hU : ContinuousOn U (Icc 0 T)) (hM : ContinuousOn M (Icc 0 T)) :
    ContinuousOn (fun t ↦ (U t)ᴴ * M t * U t) (Icc 0 T) := by
  classical
  have hU' : ContinuousOn (fun t ↦ (U t)ᴴ) (Icc 0 T) := by
    rw [show (fun t ↦ (U t)ᴴ) = conjTransposeCLM m ∘ U from
      funext fun t ↦ (conjTransposeCLM_apply (U t)).symm]
    exact (conjTransposeCLM m).continuous.comp_continuousOn hU
  exact (hU'.mul hM).mul hU
/-- Pointwise induced `2`-norm bound on `interactionUncertaintyHam` under unitary propagators. -/
theorem interactionUncertaintyHam_norm_le {nS nB α : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Fintype α] {U_S H_Scoh : ℝ → Matrix nS nS ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) {t : ℝ}
    (hUS : U_S t ∈ Matrix.unitaryGroup nS ℂ) (hUB : U_B t ∈ Matrix.unitaryGroup nB ℂ) :
    ‖interactionUncertaintyHam U_S H_Scoh U_B S B t‖ ≤
      ‖H_Scoh t‖ + ∑ a : α, ‖S a‖ * ‖B a‖ := by
  have hUS' : (U_S t)ᴴ ∈ Matrix.unitaryGroup nS ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hUS
  have hUB' : (U_B t)ᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hUB
  rw [interactionUncertaintyHam_apply, interactionCouplingHam_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (l2_opNorm_kronecker_le _ _).trans
      ((mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg _)).trans_eq ?_)
    rw [mul_one, interactionCoherentHam_apply, l2_opNorm_mul_unitary _ hUS,
      l2_opNorm_unitary_mul hUS']
  · refine (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun a _ ↦ (l2_opNorm_kronecker_le _ _).trans_eq ?_)
    rw [interactionSysOp_apply, l2_opNorm_mul_unitary _ hUS, l2_opNorm_unitary_mul hUS',
      interactionBathOp_apply, l2_opNorm_mul_unitary _ hUB, l2_opNorm_unitary_mul hUB']
/-- Triangle-inequality bound on `timeAvg T (interactionUncertaintyHam ...)` for `0 < T`. -/
theorem timeAvg_interactionUncertaintyHam_norm_le {nS nB α : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Fintype α] {U_S H_Scoh : ℝ → Matrix nS nS ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) {T : ℝ}
    (hT : 0 < T) (hUS : ContinuousOn U_S (Icc 0 T)) (hHS : ContinuousOn H_Scoh (Icc 0 T))
    (hUB : ContinuousOn U_B (Icc 0 T)) :
    ‖timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B)‖ ≤
      ‖timeAvg T (interactionCoherentHam U_S H_Scoh)‖ +
        ∑ a : α,
          ‖timeAvg T (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t)‖ := by
  have hcoh_cont : ContinuousOn (interactionCoherentHam U_S H_Scoh) (Icc 0 T) := by
    rw [funext (interactionCoherentHam_apply U_S H_Scoh)]; exact continuousOn_conj_mul hUS hHS
  let kronOne := ((isBoundedBilinearMap_kronecker (m := nS) (n := nB)).isBoundedLinearMap_left
    (1 : Matrix nB nB ℂ)).toContinuousLinearMap
  have hcoh_kron_cont :
      ContinuousOn (fun t ↦ interactionCoherentHam U_S H_Scoh t ⊗ₖ (1 : Matrix nB nB ℂ))
        (Icc 0 T) := kronOne.continuous.comp_continuousOn hcoh_cont
  have hterm_cont : ∀ a : α,
      ContinuousOn (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t)
        (Icc 0 T) := fun a ↦ by
    have hSa : ContinuousOn (interactionSysOp U_S (S a)) (Icc 0 T) := by
      rw [funext (interactionSysOp_apply U_S (S a))]
      exact continuousOn_conj_mul hUS continuousOn_const
    have hBa : ContinuousOn (interactionBathOp U_B (B a)) (Icc 0 T) := by
      rw [funext (interactionBathOp_apply U_B (B a))]
      exact continuousOn_conj_mul hUB continuousOn_const
    exact isBoundedBilinearMap_kronecker.continuous.comp_continuousOn (hSa.prodMk hBa)
  have hfn2 := funext (interactionCouplingHam_apply U_S U_B S B)
  have hsum_cont : ContinuousOn (interactionCouplingHam U_S U_B S B) (Icc 0 T) := by
    rw [hfn2]; exact continuousOn_finsetSum Finset.univ fun a _ ↦ hterm_cont a
  have hdecomp : timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B) =
      timeAvg T (interactionCoherentHam U_S H_Scoh) ⊗ₖ (1 : Matrix nB nB ℂ) +
        ∑ a : α,
          timeAvg T (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t) := by
    rw [timeAvg_def, funext (interactionUncertaintyHam_apply U_S H_Scoh U_B S B),
      intervalIntegral.integral_add (hcoh_kron_cont.intervalIntegrable_of_Icc (μ := volume) hT.le)
        (hsum_cont.intervalIntegrable_of_Icc (μ := volume) hT.le), smul_add]; congr 1
    · change T⁻¹ • ∫ t in (0 : ℝ)..T, kronOne (interactionCoherentHam U_S H_Scoh t) =
        kronOne (timeAvg T (interactionCoherentHam U_S H_Scoh))
      rw [kronOne.intervalIntegral_comp_comm
        (hcoh_cont.intervalIntegrable_of_Icc (μ := volume) hT.le), ← map_smul, ← timeAvg_def]
    · rw [hfn2, intervalIntegral.integral_finsetSum
        (fun a _ ↦ (hterm_cont a).intervalIntegrable_of_Icc (μ := volume) hT.le), Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (timeAvg_def T _).symm
  rw [hdecomp]; refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
  exact (l2_opNorm_kronecker_le _ _).trans
    ((mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg _)).trans_eq (mul_one _))
/-- Counterexample on `[0, T]` (`0 < T`) showing that `uncertaintyHamiltonian` (retaining
`I_S ⊗ H_B`) can violate `max_{t ∈ [0, T]} ‖H_unc(t)‖ ≤ Ω_unc` even when
`max_{t ∈ [0, T]} ‖H_S^coh(t)‖ + ∑_a ‖S_a‖ * ‖B_a‖ ≤ Ω_unc`. -/
theorem exists_counterexample_uncertaintyHamiltonian_norm_bound :
    ∃ (H_Scoh : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (H_B : Matrix (Fin 2) (Fin 2) ℂ)
      (S B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (T Om_unc : ℝ),
      0 < T ∧ ContinuousOn H_Scoh (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (H_Scoh t).IsHermitian) ∧ H_B.IsHermitian ∧
      (∀ a, (S a).IsHermitian) ∧ (∀ a, (B a).IsHermitian) ∧
      (∀ t ∈ Icc 0 T, ‖H_Scoh t‖ + ∑ a : Fin 1, ‖S a‖ * ‖B a‖ ≤ Om_unc) ∧
      ∃ t₀ ∈ Icc 0 T, Om_unc <
        ‖uncertaintyHamiltonian H_Scoh H_B (couplingHamiltonian S B) t₀‖ := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0)
  let H0 := uncertaintyHamiltonian (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ))
    X (couplingHamiltonian (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)) 0
  refine ⟨fun _ ↦ 0, X, fun _ ↦ 0, fun _ ↦ 0, 1, 0, zero_lt_one, continuousOn_const,
    fun _ _ ↦ isHermitian_zero, by ext i j; fin_cases i <;> fin_cases j <;> simp [X],
    fun _ ↦ isHermitian_zero, fun _ ↦ isHermitian_zero,
    fun _ _ ↦ by simp, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
  have hentry : ‖H0 (0, 0) (0, 1)‖ = 1 := by
    simp [H0, X, uncertaintyHamiltonian_apply, couplingHamiltonian_def]
  linarith [Matrix.norm_apply_le_l2_opNorm H0 (0, 0) (0, 1)]
end UncertaintyBounds

/-! ### 4. Method-of-averaging gauge transformation and transformed ODE -/
section AveragingTransform
variable {n : Type*} [Fintype n] [DecidableEq n]
private theorem hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {T t : ℝ} (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, f τ) (f t) (Icc 0 T) t := by
  let _ : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)
/-- Averaging generator `K(t) = -i ∫_0^t (H_tilde(τ) - ⟨H_tilde⟩) dτ` on `Matrix n n ℂ`. -/
def averagingGen (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  -Complex.I • ∫ τ in (0 : ℝ)..t, (H_tilde τ - timeAvg T H_tilde)
theorem averagingGen_def (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) : averagingGen T H_tilde =
    fun t ↦ -Complex.I • ∫ τ in (0 : ℝ)..t, (H_tilde τ - timeAvg T H_tilde) := by rfl
@[simp] theorem averagingGen_apply (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) (t : ℝ) :
    averagingGen T H_tilde t =
      -Complex.I • ∫ τ in (0 : ℝ)..t, (H_tilde τ - timeAvg T H_tilde) := by rfl
/-- Transformed effective Hamiltonian `Δ(t) = (1 + K(t))⁻¹ (H_tilde(t) K(t) + ⟨H_tilde⟩)`. -/
def averagingHam (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (1 + averagingGen T H_tilde t)⁻¹ * (H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde)
theorem averagingHam_def (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) : averagingHam T H_tilde = fun t ↦
    (1 + averagingGen T H_tilde t)⁻¹ *
      (H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde) := by rfl
@[simp] theorem averagingHam_apply (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) (t : ℝ) :
    averagingHam T H_tilde t = (1 + averagingGen T H_tilde t)⁻¹ *
      (H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde) := by rfl
/-- Transformed propagator `V(t) = (1 + K(t))⁻¹ U_tilde(t)` under the method of averaging. -/
def averagingUnitary (T : ℝ) (H_tilde U_tilde : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (1 + averagingGen T H_tilde t)⁻¹ * U_tilde t
theorem averagingUnitary_def (T : ℝ) (H_tilde U_tilde : ℝ → Matrix n n ℂ) :
    averagingUnitary T H_tilde U_tilde =
      fun t ↦ (1 + averagingGen T H_tilde t)⁻¹ * U_tilde t := by rfl
@[simp] theorem averagingUnitary_apply (T : ℝ) (H_tilde U_tilde : ℝ → Matrix n n ℂ) (t : ℝ) :
    averagingUnitary T H_tilde U_tilde t = (1 + averagingGen T H_tilde t)⁻¹ * U_tilde t := by rfl
/-- Initial condition `averagingGen T H_tilde 0 = 0` of the averaging generator. -/
theorem averagingGen_zero (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) :
    averagingGen T H_tilde 0 = 0 := by simp [averagingGen_apply]
variable {T : ℝ} {H_tilde U_tilde : ℝ → Matrix n n ℂ}
/-- Terminal vanishing `averagingGen T H_tilde T = 0` for continuous `H_tilde` and `0 < T`. -/
theorem averagingGen_final (hT : 0 < T) (hH : ContinuousOn H_tilde (Icc 0 T)) :
    averagingGen T H_tilde T = 0 := by
  have hzero : ∫ τ in (0 : ℝ)..T, (H_tilde τ - timeAvg T H_tilde) = 0 := by
    rw [intervalIntegral.integral_sub (hH.intervalIntegrable_of_Icc (μ := volume) hT.le)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, timeAvg_def,
      smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]
  rw [averagingGen_apply, hzero, smul_zero]
/-- Hermiticity of the time average `timeAvg T H_tilde` of a continuous Hermitian family. -/
theorem isHermitian_timeAvg (hT : 0 ≤ T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) : (timeAvg T H_tilde).IsHermitian := by
  rw [Matrix.IsHermitian, timeAvg_def, ← conjTransposeCLM_apply, map_smul,
    ← (conjTransposeCLM n).intervalIntegral_comp_comm
      (hH_cont.intervalIntegrable_of_Icc (μ := volume) hT)]
  congr 1; refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hT]
  intro t ht; dsimp only; rw [conjTransposeCLM_apply, (hH_herm t ht).eq]
/-- Anti-Hermiticity of `averagingGen T H_tilde t` on `[0, T]` for Hermitian `H_tilde`. -/
theorem averagingGen_conjTranspose (hT : 0 ≤ T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (averagingGen T H_tilde t)ᴴ = -averagingGen T H_tilde t := by
  have havg_herm := isHermitian_timeAvg hT hH_cont hH_herm
  have hsub_int : IntervalIntegrable (fun τ ↦ H_tilde τ - timeAvg T H_tilde) volume 0 t :=
    ((hH_cont.mono (Icc_subset_Icc_right ht.2)).sub
      continuousOn_const).intervalIntegrable_of_Icc (μ := volume) ht.1
  rw [averagingGen_apply, conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    ← conjTransposeCLM_apply, ← (conjTransposeCLM n).intervalIntegral_comp_comm hsub_int,
    show (∫ τ in (0 : ℝ)..t, conjTransposeCLM n (H_tilde τ - timeAvg T H_tilde)) =
        ∫ τ in (0 : ℝ)..t, (H_tilde τ - timeAvg T H_tilde) from by
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le ht.1]; intro τ hτ; dsimp only
      rw [conjTransposeCLM_apply, conjTranspose_sub, (hH_herm τ ⟨hτ.1, hτ.2.trans ht.2⟩).eq,
        havg_herm.eq],
    neg_smul, neg_neg]
/-- Gauge relation `(1 + averagingGen T H_tilde t) * averagingUnitary ... t = U_tilde t`. -/
theorem one_add_averagingGen_mul_averagingUnitary (U_tilde : ℝ → Matrix n n ℂ)
    (hH_cont : ContinuousOn H_tilde (Icc 0 T)) (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 + averagingGen T H_tilde t) * averagingUnitary T H_tilde U_tilde t = U_tilde t := by
  have hdet := (det_one_add_antiHermitian_ne_zero
    (averagingGen_conjTranspose (ht.1.trans ht.2) hH_cont hH_herm ht)).isUnit
  rw [averagingUnitary_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
/-- Initial condition `averagingUnitary T H_tilde U_tilde 0 = 1` when `U_tilde 0 = 1`. -/
theorem averagingUnitary_zero (T : ℝ) (H_tilde : ℝ → Matrix n n ℂ) (hU0 : U_tilde 0 = 1) :
    averagingUnitary T H_tilde U_tilde 0 = 1 := by simp [averagingUnitary_apply, hU0]
/-- Terminal agreement `averagingUnitary T H_tilde U_tilde T = U_tilde T` for `0 < T`. -/
theorem averagingUnitary_final (U_tilde : ℝ → Matrix n n ℂ) (hT : 0 < T)
    (hH : ContinuousOn H_tilde (Icc 0 T)) : averagingUnitary T H_tilde U_tilde T = U_tilde T := by
  rw [averagingUnitary_apply, averagingGen_final hT hH, add_zero, inv_one, Matrix.one_mul]
/-- Derivative of `averagingGen T H_tilde` within `[0, T]` for continuous `H_tilde`. -/
theorem hasDerivWithinAt_averagingGen (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt (averagingGen T H_tilde)
      (-Complex.I • (H_tilde t - timeAvg T H_tilde)) (Icc 0 T) t :=
  (hasDerivWithinAt_integral_Icc (hH_cont.sub continuousOn_const) ht).const_smul (-Complex.I)
private theorem hasDerivWithinAt_inv_one_add_averagingGen (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (1 + averagingGen T H_tilde s)⁻¹)
      (-(1 + averagingGen T H_tilde t)⁻¹ * (-Complex.I • (H_tilde t - timeAvg T H_tilde)) *
        (1 + averagingGen T H_tilde t)⁻¹) (Icc 0 T) t := by
  have hu := isUnit_one_add_antiHermitian
    (averagingGen_conjTranspose (ht.1.trans ht.2) hH_cont hH_herm ht)
  let u0 : (Matrix n n ℂ)ˣ := hu.unit
  have hu0 : (u0 : Matrix n n ℂ) = 1 + averagingGen T H_tilde t := hu.unit_spec
  have hu0_inv : ((u0⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (1 + averagingGen T H_tilde t)⁻¹ :=
    (Matrix.inv_eq_right_inv (hu0 ▸ Units.mul_inv u0)).symm
  have hd_inv := hasFDerivAt_ringInverse (𝕜 := ℝ) u0; rw [hu0, hu0_inv] at hd_inv
  have hfn : (fun s ↦ (1 + averagingGen T H_tilde s)⁻¹) =
      Ring.inverse ∘ (fun s ↦ 1 + averagingGen T H_tilde s) := by
    ext s i j; rw [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]
  have hdM : HasDerivWithinAt (fun s ↦ 1 + averagingGen T H_tilde s)
      (-Complex.I • (H_tilde t - timeAvg T H_tilde)) (Icc 0 T) t := by
    simpa using (hasDerivWithinAt_averagingGen hH_cont ht).const_add (1 : Matrix n n ℂ)
  rw [hfn]; simpa [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc] using
    hd_inv.comp_hasDerivWithinAt t hdM
/-- Continuity of the transformed Hamiltonian `averagingHam T H_tilde` on `[0, T]`. -/
theorem continuousOn_averagingHam (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) :
    ContinuousOn (averagingHam T H_tilde) (Icc 0 T) := by
  have hinv : ContinuousOn (fun s ↦ (1 + averagingGen T H_tilde s)⁻¹) (Icc 0 T) :=
    fun _ ht ↦ (hasDerivWithinAt_inv_one_add_averagingGen hH_cont hH_herm ht).continuousWithinAt
  have hK : ContinuousOn (averagingGen T H_tilde) (Icc 0 T) :=
    fun _ ht ↦ (hasDerivWithinAt_averagingGen hH_cont ht).continuousWithinAt
  exact hinv.mul ((hH_cont.mul hK).add continuousOn_const)
/-- Transformed Schrödinger differential equation for `averagingUnitary T H_tilde U_tilde`. -/
theorem isSchrodingerPropagator_averagingUnitary (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T) :
    IsSchrodingerPropagator (averagingHam T H_tilde) (averagingUnitary T H_tilde U_tilde) T := by
  rw [isSchrodingerPropagator_iff] at hU ⊢; rcases hU with ⟨_, hU0, hU_deriv⟩
  set K := averagingGen T H_tilde; set M : ℝ → Matrix n n ℂ := fun s ↦ 1 + K s
  have hV_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (averagingUnitary T H_tilde U_tilde)
      (-Complex.I • (averagingHam T H_tilde t * averagingUnitary T H_tilde U_tilde t))
      (Icc 0 T) t := fun t ht ↦ by
    have hd_prod := (hasDerivWithinAt_inv_one_add_averagingGen hH_cont hH_herm ht).mul
      (hU_deriv t ht)
    set V_t := averagingUnitary T H_tilde U_tilde t
    have hU_exp : U_tilde t = V_t + K t * V_t := by
      rw [← one_add_averagingGen_mul_averagingUnitary U_tilde hH_cont hH_herm ht,
        Matrix.add_mul, Matrix.one_mul]
    have halg : (-(M t)⁻¹ * (-Complex.I • (H_tilde t - timeAvg T H_tilde)) * (M t)⁻¹) * U_tilde t +
        (M t)⁻¹ * (-Complex.I • (H_tilde t * U_tilde t)) =
          -Complex.I • (averagingHam T H_tilde t * V_t) := by
      have hV_def : (M t)⁻¹ * U_tilde t = V_t := rfl
      rw [Matrix.mul_assoc (-(M t)⁻¹ * _), hV_def, hU_exp, averagingHam_apply]
      change (-(M t)⁻¹ * (-Complex.I • (H_tilde t - timeAvg T H_tilde))) * V_t +
          (M t)⁻¹ * (-Complex.I • (H_tilde t * (V_t + K t * V_t))) =
        -Complex.I • ((M t)⁻¹ * (H_tilde t * K t + timeAvg T H_tilde) * V_t)
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, neg_smul,
        smul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub,
        smul_add, Matrix.mul_assoc]; abel
    change HasDerivWithinAt (fun s ↦ (M s)⁻¹ * U_tilde s) _ (Icc 0 T) t; rwa [halg] at hd_prod
  exact ⟨fun _ ht ↦ (hV_deriv _ ht).continuousWithinAt, averagingUnitary_zero T H_tilde hU0,
    hV_deriv⟩
private theorem averagingHam_factor_norm_le (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(1 + averagingGen T H_tilde t)⁻¹‖ *
        ‖H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde‖ ≤
      ‖H_tilde t‖ * ‖averagingGen T H_tilde t‖ + ‖timeAvg T H_tilde‖ := by
  refine (mul_le_mul_of_nonneg_right (l2_opNorm_inv_one_add_antiHermitian_le_one
    (averagingGen_conjTranspose (ht.1.trans ht.2) hH_cont hH_herm ht)) (norm_nonneg _)).trans ?_
  rw [one_mul]; exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) le_rfl)
/-- Pointwise induced `2`-norm bound on `averagingHam T H_tilde t` for `t ∈ [0, T]`. -/
theorem norm_averagingHam_le (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖averagingHam T H_tilde t‖ ≤
      ‖H_tilde t‖ * ‖averagingGen T H_tilde t‖ + ‖timeAvg T H_tilde‖ :=
  (l2_opNorm_mul _ _).trans (averagingHam_factor_norm_le hH_cont hH_herm ht)
/-- Rank-refined Frobenius-norm bound on `averagingHam T H_tilde t` for `t ∈ [0, T]`. -/
theorem frobeniusNorm_averagingHam_le_min_sqrt_rank (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) {t : ℝ} (ht : t ∈ Icc 0 T) :
    frobeniusNorm (averagingHam T H_tilde t) ≤
      min (Real.sqrt (((1 + averagingGen T H_tilde t)⁻¹).rank : ℝ))
        (Real.sqrt ((H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde).rank : ℝ)) *
        (‖H_tilde t‖ * ‖averagingGen T H_tilde t‖ + ‖timeAvg T H_tilde‖) :=
  (frobeniusNorm_mul_le_min_sqrt_rank _ _).trans (mul_le_mul_of_nonneg_left
    (averagingHam_factor_norm_le hH_cont hH_herm ht)
    (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
/-- Dimension-factor Frobenius-norm bound on `averagingHam T H_tilde t` for `t ∈ [0, T]`. -/
theorem frobeniusNorm_averagingHam_le_sqrt_card (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian) {t : ℝ} (ht : t ∈ Icc 0 T) :
    frobeniusNorm (averagingHam T H_tilde t) ≤
      Real.sqrt (Fintype.card n) *
        (‖H_tilde t‖ * ‖averagingGen T H_tilde t‖ + ‖timeAvg T H_tilde‖) :=
  (frobeniusNorm_le_sqrt_card_mul_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_averagingHam_le hH_cont hH_herm ht) (Real.sqrt_nonneg _))
end AveragingTransform

/-! ### 5. Tent-window bound and Coddington–Levinson Bellman–Grönwall inequalities -/
section TentAndGronwall
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Symmetric tent window `β(t) = min(t, T - t)` bounding the averaging integral on `[0, T]`. -/
def tentWindow (T t : ℝ) : ℝ := min t (T - t)
theorem tentWindow_def (T : ℝ) : tentWindow T = fun t ↦ min t (T - t) := by rfl
@[simp] theorem tentWindow_apply (T t : ℝ) : tentWindow T t = min t (T - t) := by rfl
/-- Cumulative averaging bound `c(t) = ∫_0^t (Om_unc * Om_dev * β(s) + Om_avg) ds`. -/
def averagingCumulativeBound (Om_unc Om_avg Om_dev T t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (Om_unc * Om_dev * tentWindow T s + Om_avg)
theorem averagingCumulativeBound_def (Om_unc Om_avg Om_dev T : ℝ) :
    averagingCumulativeBound Om_unc Om_avg Om_dev T =
      fun t ↦ ∫ s in (0 : ℝ)..t, (Om_unc * Om_dev * tentWindow T s + Om_avg) := by rfl
@[simp] theorem averagingCumulativeBound_apply (Om_unc Om_avg Om_dev T t : ℝ) :
    averagingCumulativeBound Om_unc Om_avg Om_dev T t =
      ∫ s in (0 : ℝ)..t, (Om_unc * Om_dev * tentWindow T s + Om_avg) := by rfl
variable {T Om_unc Om_avg Om_dev κ : ℝ} {H_tilde U_tilde : ℝ → Matrix n n ℂ}
/-- Tent-window bound `‖averagingGen T H_tilde t‖ ≤ Om_dev * tentWindow T t` on `[0, T]`. -/
theorem norm_averagingGen_le_tentWindow (hT : 0 < T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hOm_dev : ∀ s ∈ Icc 0 T, ‖H_tilde s - timeAvg T H_tilde‖ ≤ Om_dev)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖averagingGen T H_tilde t‖ ≤ Om_dev * tentWindow T t := by
  set f : ℝ → Matrix n n ℂ := fun s ↦ H_tilde s - timeAvg T H_tilde
  rw [averagingGen_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, tentWindow_apply,
    mul_min_of_nonneg _ _ ((norm_nonneg _).trans (hOm_dev 0 ⟨le_rfl, hT.le⟩))]
  refine le_min ?_ ?_
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := Om_dev)
      (f := f) fun s hs ↦ by rw [uIoc_of_le ht.1] at hs; exact hOm_dev s ⟨hs.1.le, hs.2.trans ht.2⟩
    rwa [sub_zero, abs_of_nonneg ht.1] at hb
  · have hf_cont : ContinuousOn f (Icc 0 T) := hH_cont.sub continuousOn_const
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      ((hf_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := volume) ht.2)
    have hfull : ∫ s in (0 : ℝ)..T, f s = 0 :=
      (smul_eq_zero.mp (averagingGen_final hT hH_cont)).resolve_left
        (neg_ne_zero.mpr Complex.I_ne_zero)
    rw [eq_neg_of_add_eq_zero_left (hsum.trans hfull), norm_neg]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T) (C := Om_dev)
      (f := f) fun s hs ↦ by rw [uIoc_of_le ht.2] at hs; exact hOm_dev s ⟨ht.1.trans hs.1.le, hs.2⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hb
/-- Closed-form value of `averagingCumulativeBound Om_unc Om_avg Om_dev T T` for `0 ≤ T`. -/
theorem averagingCumulativeBound_final (Om_unc Om_avg Om_dev : ℝ) (hT : 0 ≤ T) :
    averagingCumulativeBound Om_unc Om_avg Om_dev T T =
      T * Om_avg + (T * Om_unc) * (T * Om_dev) / 4 := by
  have hcont : Continuous (tentWindow T) := continuous_id.min (continuous_const.sub continuous_id)
  have htent : (∫ s in (0 : ℝ)..T, tentWindow T s) = T ^ 2 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (T / 2))
      (hcont.intervalIntegrable (μ := volume) (T / 2) T),
      show (∫ s in (0 : ℝ)..(T / 2), tentWindow T s) = ∫ s in (0 : ℝ)..(T / 2), s from by
        refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (div_nonneg hT zero_le_two)]
        exact fun s hs ↦ min_eq_left (by linarith [hs.2]),
      show (∫ s in (T / 2)..T, tentWindow T s) = ∫ s in (T / 2)..T, (T - s) from by
        refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (half_le_self hT)]
        exact fun s hs ↦ min_eq_right (by linarith [hs.1]),
      integral_id, intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable (μ := volume) (T / 2) T),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
  have hint1 : IntervalIntegrable (fun s ↦ (Om_unc * Om_dev) * tentWindow T s) volume 0 T :=
    (continuous_const.mul hcont).intervalIntegrable 0 T
  rw [averagingCumulativeBound_apply, intervalIntegral.integral_add hint1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, htent, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]; ring
/-- Identity `(effectiveTimeBandwidth ... / 2)² = averagingCumulativeBound ... T T`. -/
theorem sq_half_effectiveTimeBandwidth_eq_averagingCumulativeBound (Om_unc Om_avg Om_dev : ℝ)
    (hT : 0 ≤ T) (hnonneg : 0 ≤ (T * Om_unc) * (T * Om_dev) + 4 * T * Om_avg) :
    (effectiveTimeBandwidth T Om_unc Om_avg Om_dev / 2) ^ 2 =
      averagingCumulativeBound Om_unc Om_avg Om_dev T T := by
  rw [effectiveTimeBandwidth_def, div_pow, Real.sq_sqrt hnonneg,
    averagingCumulativeBound_final Om_unc Om_avg Om_dev hT]; ring
/-- Exact integral identity `∫_0^t δ(s) exp(∫_s^t δ) ds = exp(∫_0^t δ) - 1` for `0 ≤ t`. -/
theorem integral_mul_exp_integral_eq_exp_sub_one {δ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hδ : ContinuousOn δ (Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, δ s * Real.exp (∫ τ in s..t, δ τ)) =
      Real.exp (∫ s in (0 : ℝ)..t, δ s) - 1 := by
  set c : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, δ τ
  have hc_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt c (δ s) (Icc 0 t) s :=
    fun _ hs ↦ hasDerivWithinAt_integral_Icc hδ hs
  have hc_cont : ContinuousOn c (Icc 0 t) := fun s hs ↦ (hc_deriv s hs).continuousWithinAt
  have hcongr : (∫ s in (0 : ℝ)..t, δ s * Real.exp (∫ τ in s..t, δ τ)) =
      ∫ s in (0 : ℝ)..t, δ s * Real.exp (c t - c s) := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le ht]; intro s hs
    dsimp only; rw [eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      ((hδ.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
      ((hδ.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc (μ := volume) hs.2))]
  have hF_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ -Real.exp (c t - c r)) (δ s * Real.exp (c t - c s)) s := fun s hs ↦ by
    have hcs := (hc_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hsub : HasDerivAt (fun r ↦ c t - c r) (-δ s) s := by simpa using hcs.const_sub (c t)
    convert hsub.exp.neg using 1; ring
  have hF_cont : ContinuousOn (fun r ↦ -Real.exp (c t - c r)) (Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hc_cont)).neg
  have hc0 : c 0 = 0 := by simp [c]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv
    ((hδ.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.sub hc_cont))).intervalIntegrable_of_Icc (μ := volume) ht)]
  simp only [sub_self, Real.exp_zero, hc0, sub_zero]; ring
/-- Coddington–Levinson Bellman–Grönwall inequality: if `u, δ : ℝ → ℝ` are continuous on `[0, T]`
with `0 ≤ δ` and `u(t) ≤ ∫_0^t δ(s) * (1 + u(s)) ds`, then `u(t) ≤ exp(∫_0^t δ(s) ds) - 1`. -/
theorem bellman_gronwall_coddington_levinson {u δ : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hδ_cont : ContinuousOn δ (Icc 0 T))
    (hδ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ δ t)
    (hu_le : ∀ t ∈ Icc 0 T, u t ≤ ∫ s in (0 : ℝ)..t, δ s * (1 + u s))
    {t : ℝ} (ht : t ∈ Icc 0 T) : u t ≤ Real.exp (∫ s in (0 : ℝ)..t, δ s) - 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hu_le 0 ht
  · set I_fn : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, δ s * (1 + u s)
    set c : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, δ s
    have hI_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt I_fn (δ r * (1 + u r)) (Icc 0 T) r :=
      fun _ hr ↦ hasDerivWithinAt_integral_Icc (hδ_cont.mul (continuousOn_const.add hu_cont)) hr
    have hc_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt c (δ r) (Icc 0 T) r :=
      fun _ hr ↦ hasDerivWithinAt_integral_Icc hδ_cont hr
    set g : ℝ → ℝ := fun r ↦ (1 + I_fn r) * Real.exp (-c r)
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      (continuousOn_const.add fun r hr ↦ (hI_deriv r hr).continuousWithinAt).mul
        (Real.continuous_exp.comp_continuousOn fun r hr ↦ (hc_deriv r hr).continuousWithinAt.neg)
    have hg_le : g t ≤ g 0 := antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ (δ r * (u r - I_fn r)) * Real.exp (-c r)) (convex_Icc 0 T) hg_cont
      (fun r hr ↦ by
        rw [interior_Icc] at hr ⊢; have hr' := Ioo_subset_Icc_self hr
        convert (((hI_deriv r hr').const_add 1).mono Ioo_subset_Icc_self).mul
          (((hc_deriv r hr').neg.mono Ioo_subset_Icc_self).exp) using 1
        simp only [Pi.neg_apply]; ring)
      (fun r hr ↦ by
        rw [interior_Icc] at hr; have hr' := Ioo_subset_Icc_self hr
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hδ_nonneg r hr') (sub_nonpos.mpr (hu_le r hr')))
          (Real.exp_pos _).le)
      ⟨le_rfl, (ht_pos.trans_le ht.2).le⟩ ht ht.1
    rw [show g 0 = 1 by simp [g, I_fn, c]] at hg_le
    have hI_le : 1 + I_fn t ≤ Real.exp (c t) := by
      simpa [g, mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (c t)).le
    linarith [hu_le t ht]
omit [DecidableEq n] in
private theorem norm_toLp_matrix_eq_frobeniusNorm (A : Matrix n n ℂ) :
    ‖(WithLp.toLp 2 (fun p : n × n ↦ A p.1 p.2) : EuclideanSpace ℂ (n × n))‖ = frobeniusNorm A := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (frobeniusNorm_nonneg _),
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobeniusNorm_sq_eq_sum_sq]
private def frobeniusEuclideanCLM : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ (n × n) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ WithLp.toLp 2 (fun p : n × n ↦ A p.1 p.2)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (Fintype.card n)) fun A ↦
      (norm_toLp_matrix_eq_frobeniusNorm A).trans_le (frobeniusNorm_le_sqrt_card_mul_opNorm A)
/-- Duhamel-type integral equation for `averagingUnitary T H_tilde U_tilde t - 1` on `[0, T]`. -/
theorem averagingUnitary_sub_one_eq_integral (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    averagingUnitary T H_tilde U_tilde t - 1 = -Complex.I • ∫ s in (0 : ℝ)..t,
        averagingHam T H_tilde s * averagingUnitary T H_tilde U_tilde s := by
  rcases isSchrodingerPropagator_iff.mp
    (isSchrodingerPropagator_averagingUnitary hH_cont hH_herm hU) with ⟨hV_cont, hV0, hV_deriv⟩
  set rhs : ℝ → Matrix n n ℂ := fun s ↦
    -Complex.I • (averagingHam T H_tilde s * averagingUnitary T H_tilde U_tilde s)
  have hrhs_int : IntervalIntegrable rhs volume 0 t :=
    (((continuousOn_averagingHam hH_cont hH_herm).mul hV_cont).const_smul (-Complex.I) |>.mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hV_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hV_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hrhs_int
  rw [hV0] at hint_eq; rw [← hint_eq, intervalIntegral.integral_smul]
private theorem norm_map_averagingUnitary_sub_one_le_exp_sub_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : Matrix n n ℂ →L[ℝ] E) (hT : 0 < T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev) (hκ0 : 0 ≤ κ)
    (hΦ_I : ∀ A, ‖Φ (-Complex.I • A)‖ = ‖Φ A‖) (hΦ_mul : ∀ A B, ‖Φ (A * B)‖ ≤ ‖Φ A‖ * ‖Φ B‖)
    (hΔ : ∀ s ∈ Icc 0 T, ‖Φ (averagingHam T H_tilde s)‖ ≤
      κ * (‖H_tilde s‖ * ‖averagingGen T H_tilde s‖ + ‖timeAvg T H_tilde‖))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Φ (averagingUnitary T H_tilde U_tilde t - 1)‖ ≤
      Real.exp (κ * averagingCumulativeBound Om_unc Om_avg Om_dev T t) - 1 := by
  have hOm_unc0 := (norm_nonneg _).trans (hOm_unc 0 ⟨le_rfl, hT.le⟩)
  have hOm_dev0 := (norm_nonneg _).trans (hOm_dev 0 ⟨le_rfl, hT.le⟩)
  have hV_cont := (isSchrodingerPropagator_iff.mp
    (isSchrodingerPropagator_averagingUnitary hH_cont hH_herm hU)).1
  have hΔ_cont := continuousOn_averagingHam hH_cont hH_herm
  set δ : ℝ → ℝ := fun s ↦ κ * (Om_unc * Om_dev * tentWindow T s + Om_avg)
  set u : ℝ → ℝ := fun s ↦ ‖Φ (averagingUnitary T H_tilde U_tilde s - 1)‖
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (continuous_norm.comp Φ.continuous).comp_continuousOn (hV_cont.sub continuousOn_const)
  have hδ_cont : ContinuousOn δ (Icc 0 T) := continuousOn_const.mul (((continuous_const.mul
    (continuous_id.min (continuous_const.sub continuous_id))).add continuous_const).continuousOn)
  have hδ_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ δ s := fun s hs ↦
    mul_nonneg hκ0 (add_nonneg (mul_nonneg (mul_nonneg hOm_unc0 hOm_dev0)
      (le_min hs.1 (sub_nonneg.mpr hs.2))) ((norm_nonneg _).trans hOm_avg))
  have hbnd := bellman_gronwall_coddington_levinson hu_cont hδ_cont hδ_nonneg (fun r hr ↦ ?_) ht
  · rwa [intervalIntegral.integral_const_mul] at hbnd
  · have hprod_int : IntervalIntegrable
        (fun s ↦ averagingHam T H_tilde s * averagingUnitary T H_tilde U_tilde s) volume 0 r :=
      ((hΔ_cont.mul hV_cont).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hg_int : IntervalIntegrable (fun s ↦ δ s * (1 + u s)) volume 0 r :=
      ((hδ_cont.mul (continuousOn_const.add hu_cont)).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
    rw [show u r = ‖Φ (averagingUnitary T H_tilde U_tilde r - 1)‖ from rfl,
      averagingUnitary_sub_one_eq_integral hH_cont hH_herm hU hr,
      hΦ_I, ← Φ.intervalIntegral_comp_comm hprod_int]
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1
      (Filter.Eventually.of_forall fun s hs ↦ ?_) hg_int
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
    have hΔs : ‖Φ (averagingHam T H_tilde s)‖ ≤ δ s :=
      (hΔ s hsT).trans (mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul (hOm_unc s hsT)
        (norm_averagingGen_le_tentWindow hT hH_cont hOm_dev hsT) (norm_nonneg _) hOm_unc0)
        hOm_avg).trans_eq (by ring)) hκ0)
    set Δs := averagingHam T H_tilde s; set Vs := averagingUnitary T H_tilde U_tilde s
    rw [show Δs * Vs = Δs + Δs * (Vs - 1) by rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel],
      map_add]
    exact ((norm_add_le _ _).trans (add_le_add le_rfl (hΦ_mul Δs (Vs - 1)))).trans
      ((mul_one_add _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right hΔs (add_nonneg zero_le_one (norm_nonneg _))))
/-- Propagator error bound `‖averagingUnitary ... t - 1‖ ≤ exp(c(t)) - 1` on `[0, T]`. -/
theorem norm_averagingUnitary_sub_one_le_exp_sub_one (hT : 0 < T)
    (hH_cont : ContinuousOn H_tilde (Icc 0 T)) (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖averagingUnitary T H_tilde U_tilde t - 1‖ ≤
      Real.exp (averagingCumulativeBound Om_unc Om_avg Om_dev T t) - 1 := by
  simpa only [one_mul, ContinuousLinearMap.id_apply] using
    norm_map_averagingUnitary_sub_one_le_exp_sub_one (ContinuousLinearMap.id ℝ (Matrix n n ℂ))
      hT hH_cont hH_herm hU hOm_unc hOm_avg hOm_dev zero_le_one (fun A ↦ by simp [norm_smul])
      (fun A B ↦ l2_opNorm_mul A B) (fun s hs ↦ by
        simpa only [one_mul, ContinuousLinearMap.id_apply] using
          norm_averagingHam_le hH_cont hH_herm hs) ht
/-- Final-time operator-norm error bound on `U_tilde(T) - 1`. -/
theorem norm_interactionUnitary_sub_one_le_exp_sub_one (hT : 0 < T)
    (hH_cont : ContinuousOn H_tilde (Icc 0 T)) (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev) :
    ‖U_tilde T - 1‖ ≤ Real.exp (T * Om_avg + (T * Om_unc) * (T * Om_dev) / 4) - 1 ∧
      ‖U_tilde T - 1‖ ≤ Real.exp ((effectiveTimeBandwidth T Om_unc Om_avg Om_dev / 2) ^ 2) - 1 := by
  have hOm_unc0 := (norm_nonneg _).trans (hOm_unc 0 ⟨le_rfl, hT.le⟩)
  have hOm_avg0 := (norm_nonneg _).trans hOm_avg
  have hOm_dev0 := (norm_nonneg _).trans (hOm_dev 0 ⟨le_rfl, hT.le⟩)
  have hbnd := norm_averagingUnitary_sub_one_le_exp_sub_one hT hH_cont hH_herm hU
    hOm_unc hOm_avg hOm_dev ⟨hT.le, le_rfl⟩
  rw [averagingUnitary_final U_tilde hT hH_cont] at hbnd
  exact ⟨by rwa [averagingCumulativeBound_final Om_unc Om_avg Om_dev hT.le] at hbnd,
    by rwa [← sq_half_effectiveTimeBandwidth_eq_averagingCumulativeBound Om_unc Om_avg Om_dev hT.le
      (by positivity)] at hbnd⟩
/-- Final-time rank-refined Frobenius-norm error bound `‖U_tilde(T) - 1‖_F ≤ exp(κ c(T)) - 1`. -/
theorem frobeniusNorm_interactionUnitary_sub_one_le_exp_sub_one (hT : 0 < T)
    (hH_cont : ContinuousOn H_tilde (Icc 0 T)) (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev)
    (hκ : ∀ t ∈ Icc 0 T,
      min (Real.sqrt (((1 + averagingGen T H_tilde t)⁻¹).rank : ℝ))
        (Real.sqrt ((H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde).rank : ℝ)) ≤ κ) :
    frobeniusNorm (U_tilde T - 1) ≤
      Real.exp (κ * (T * Om_avg + (T * Om_unc) * (T * Om_dev) / 4)) - 1 := by
  have hκ0 := (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (hκ 0 ⟨le_rfl, hT.le⟩)
  have hnorm_clm : ∀ A, ‖frobeniusEuclideanCLM (n := n) A‖ = frobeniusNorm A :=
    norm_toLp_matrix_eq_frobeniusNorm
  have hbnd := norm_map_averagingUnitary_sub_one_le_exp_sub_one (frobeniusEuclideanCLM (n := n))
    hT hH_cont hH_herm hU hOm_unc hOm_avg hOm_dev hκ0 (fun A ↦ by simp [hnorm_clm])
    (fun A B ↦ by simpa only [hnorm_clm] using frobeniusNorm_mul_le A B)
    (fun s hs ↦ by
      rw [hnorm_clm]; exact (frobeniusNorm_averagingHam_le_min_sqrt_rank hH_cont hH_herm hs).trans
        (mul_le_mul_of_nonneg_right (hκ s hs) (by positivity))) ⟨hT.le, le_rfl⟩
  rwa [hnorm_clm, averagingUnitary_final U_tilde hT hH_cont,
    averagingCumulativeBound_final Om_unc Om_avg Om_dev hT.le] at hbnd
/-- Final-time Frobenius-norm error bound with `√(card n)` prefactor on `U_tilde T - 1`. -/
theorem frobeniusNorm_interactionUnitary_sub_one_le_exp_sqrt_card_sub_one (hT : 0 < T)
    (hH_cont : ContinuousOn H_tilde (Icc 0 T)) (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev) :
    frobeniusNorm (U_tilde T - 1) ≤
      Real.exp (Real.sqrt (Fintype.card n) *
        (T * Om_avg + (T * Om_unc) * (T * Om_dev) / 4)) - 1 := by
  refine frobeniusNorm_interactionUnitary_sub_one_le_exp_sub_one hT hH_cont hH_herm hU hOm_unc
    hOm_avg hOm_dev fun _ _ ↦ (min_le_left _ _).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_))
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))
end TentAndGronwall
end Papers.arxiv_2507_01215
