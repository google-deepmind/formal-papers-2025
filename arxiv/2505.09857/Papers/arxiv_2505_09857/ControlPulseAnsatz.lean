module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Papers.arxiv_2505_09857.HermiteRungeKutta
public import Papers.arxiv_2505_09857.QuantumBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Control Pulse Ansatz, B-Spline Carrier Envelopes, and Efficient Gradient Accumulation

Linear control pulse parametrizations, disjoint multi-index channel bases, analytical time- and
parameter-derivative jets, Cox–de Boor B-spline carrier-wave amplitude and local-support bounds,
parameter-count-independent discrete adjoint gradient accumulation, and the repaired transposed
Hermite jet recursion with exact matrix-vector multiplication complexity bounds.

## Main declarations
* `linearControlPulse`, `controlPulseAnsatz`, `blockControlBasis`, `controlPulseAnsatzJet`,
  `controlPulseAnsatzJetWithin`: linear pulse ansatz, drift-plus-control generator, disjoint
  per-channel multi-index basis, and time-derivative jets.
* `bsplineEnvelope`, `bsplineCarrierPulse`, `bsplineEnvelope_mem_Icc_of_mem_Icc`,
  `abs_bsplineEnvelope_le_of_mem_Icc`, `abs_bsplineCarrierPulse_le_of_mem_Icc`,
  `bsplineEnvelope_update_eq_of_lt`: clamped B-spline carrier pulses, partition-of-unity amplitude
  bounds, and compact `[k_i, k_{i + deg + 1})` parameter support.
* `derivMatrixParamDeriv`, `hermiteLeftOpParamDeriv`, `hermiteRightOpParamDeriv`,
  `channelDerivInner`, `channelBasisPairing`, `efficientStepGradCoeff`: Leibniz parameter-derivative
  jet recursion, `HasDerivAt` operator differentiation, and `P`-independent step-gradient weights.
* `scaledDerivMatrixTranspose`, `alg4UnshiftedStepOne`, `exists_rabi_alg4UnshiftedStepOne_ne`,
  `adjointStepMatvecCost`, `two_pow_sub_one_le_three_mul_forward_iff`: repaired scaled transpose
  recursion, benchmark Rabi counterexample, `2^q - 1` matvec count, and sharp `q ≤ 6` `3×` bound.

## Source correspondence
Corresponds to Section 3.3 (Eq. (18), lines 453–472) and Section 3.4
Part II (lines 657–785) of `arXiv:2505.09857` (`revised_manuscript.tex`):
* Eq. (18) (lines 453–469): `linearControlPulse`, `controlPulseAnsatz`,
  `controlPulseAnsatz_transpose_eq_neg`,
  `realSchrodingerMatrix_hamiltonianWithControl_eq_controlPulseAnsatz`, `blockControlBasis`,
  `card_sigma_fin_eq_sum`, `linearControlPulse_blockControlBasis`,
  `controlPulseAnsatz_blockControlBasis`, `iteratedDeriv_linearControlPulse`,
  `hasDerivAt_param_iteratedDeriv_linearControlPulse`, `controlPulseAnsatzJet`,
  `iteratedDeriv_controlPulseAnsatz`, `hasDerivAt_param_controlPulseAnsatzJet`,
  `hasDerivAt_param_iteratedDeriv_controlPulseAnsatz`.
* Section 3.3 B-spline carrier waves (line 470): `bsplineEnvelope`, `bsplineCarrierPulse`,
  `bsplineEnvelope_const_eq`, `bsplineEnvelope_mem_Icc_of_mem_Icc`,
  `abs_bsplineEnvelope_le_of_mem_Icc`, `abs_carrier_mul_bsplineEnvelope_le_of_mem_Icc`,
  `abs_bsplineCarrierPulse_le_of_mem_Icc`, `bsplineEnvelope_update_eq_of_lt`,
  `bsplineCarrierPulse_update_eq_of_lt`, `bsplineEnvelope_right_endpoint`.
* Theorem 2, Eqs. (29)–(32), Remark 3, Algorithm 3 (lines 658–728): `derivMatrixParamDeriv`,
  `hasDerivAt_derivMatrix`, `hermiteLeftOpParamDeriv`, `hermiteRightOpParamDeriv`,
  `hasDerivAt_hermiteLeftOp`, `hasDerivAt_hermiteRightOp`, `neg_add_hermiteOpParamDeriv_dotProduct`,
  `derivMatrixParamDeriv_mulVec_dotProduct_untransposed`, `derivMatrixParamDeriv_mulVec_dotProduct`,
  `sum_smul_mulVec_dotProduct_left`, `sum_smul_mulVec_dotProduct_transpose`,
  `sum_smul_mulVec_dotProduct_pair_transpose`, `channelDerivInner`,
  `derivMatrixParamDeriv_dotProduct_eq_channelDerivInner`, `channelBasisPairing`,
  `channelDerivInner_eq_sum_channelBasisPairing`,
  `derivMatrixParamDeriv_dotProduct_eq_sum_channelBasisPairing`, `efficientStepGradCoeff`,
  `neg_add_hermiteOpParamDeriv_eq_efficientStepGradCoeff`,
  `hasDerivAt_step_lagrangian_controlPulseAnsatzJet`.
* Eq. (33), Table 2, Algorithm 4 (lines 730–785): `scaledDerivMatrixTranspose`,
  `scaledDerivMatrixTranspose_eq`, `sum_alg4_left_eq_neg_hermiteLeftOp_transpose`,
  `sum_alg4_right_eq_hermiteRightOp_transpose`, `alg4UnshiftedStepOne`,
  `alg4UnshiftedStepOne_ne_of_transpose_mulVec_ne_zero`, `exists_rabi_alg4UnshiftedStepOne_ne`,
  `adjointStepMatvecCost`, `adjointStepMatvecCost_succ_eq_two_pow`, `sum_adjointStepMatvecCost_Icc`,
  `sum_adjointStepMatvecCost_le_three_mul_forward_iff`, `two_pow_sub_one_le_three_mul_forward_iff`.
-/

public section
noncomputable section

open scoped Matrix Nat

namespace Papers.arxiv_2505_09857

/-! ### 1. Linear control pulse ansatz, multi-index basis, and analytical jets -/
section ControlPulseAnsatz
private def entryCLM (α : Type*) (a b : α) : Matrix α α ℝ →L[ℝ] ℝ :=
  { toFun := fun B ↦ B a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrix_elem a b }
private def ofEntryCLM (α : Type*) : (α → α → ℝ) →L[ℝ] Matrix α α ℝ :=
  { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrixOf }
private lemma hasDerivAt_realMatrix_iff {α : Type*} [Finite α] {B : ℝ → Matrix α α ℝ}
    {B' : Matrix α α ℝ} {s₀ : ℝ} :
    HasDerivAt B B' s₀ ↔ ∀ a b, HasDerivAt (fun s ↦ B s a b) (B' a b) s₀ := by
  cases nonempty_fintype α; open scoped Matrix.Norms.Frobenius in
  exact ⟨fun h a b ↦ (entryCLM α a b).hasFDerivAt.comp_hasDerivAt s₀ h, fun h ↦
    (ofEntryCLM α).hasFDerivAt.comp_hasDerivAt s₀
      (hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ h a b)⟩
private lemma hasDerivAt_sum_update_mul {P : Type*} [Fintype P] [DecidableEq P]
    (θ f : P → ℝ) (k : P) :
    HasDerivAt (fun s : ℝ ↦ ∑ l : P, Function.update θ k s l * f l) (f k) (θ k) := by
  have h : HasDerivAt (fun s : ℝ ↦ ∑ l : P, Function.update θ k s l * f l)
      (∑ l : P, if l = k then f l else 0) (θ k) := HasDerivAt.fun_sum fun l _ ↦ by
    by_cases hlk : l = k
    · subst hlk; simpa [Function.update_self] using (hasDerivAt_id (θ l)).mul_const (f l)
    · simpa [Function.update_of_ne hlk, hlk] using hasDerivAt_const (θ k) (θ l * f l)
  simpa using h

section ScalarPulse
variable {P : Type*} [Fintype P]
/-- Scalar control pulse `\ctrlA(t; \theta) = \sum_k \theta_k \phi_k(t)`. -/
def linearControlPulse (ϕ : P → ℝ → ℝ) (θ : P → ℝ) (t : ℝ) : ℝ := ∑ k : P, θ k * ϕ k t
/-- Definitional expansion of `linearControlPulse`. -/
theorem linearControlPulse_def (ϕ : P → ℝ → ℝ) (θ : P → ℝ) (t : ℝ) :
    linearControlPulse ϕ θ t = ∑ k : P, θ k * ϕ k t := by rfl
@[simp, grind =] theorem linearControlPulse_zero_basis (θ : P → ℝ) (t : ℝ) :
    linearControlPulse (0 : P → ℝ → ℝ) θ t = 0 := by simp [linearControlPulse_def]
@[simp, grind =] theorem linearControlPulse_zero_param (ϕ : P → ℝ → ℝ) (t : ℝ) :
    linearControlPulse ϕ 0 t = 0 := by simp [linearControlPulse_def]
/-- `C^r` smoothness of `linearControlPulse ϕ θ` whenever each basis function `ϕ k` is `C^r`. -/
theorem contDiff_linearControlPulse {r : ℕ} {ϕ : P → ℝ → ℝ} (hϕ : ∀ k : P, ContDiff ℝ r (ϕ k))
    (θ : P → ℝ) : ContDiff ℝ r (linearControlPulse ϕ θ) :=
  ContDiff.sum fun k _ ↦ contDiff_const.mul (hϕ k)
/-- Exact `i`-th time derivative of `linearControlPulse` (`i ≤ r`) for `C^r` basis functions. -/
theorem iteratedDeriv_linearControlPulse {r i : ℕ} {ϕ : P → ℝ → ℝ}
    (hϕ : ∀ k : P, ContDiff ℝ r (ϕ k)) (hi : i ≤ r) (θ : P → ℝ) (t : ℝ) :
    iteratedDeriv i (linearControlPulse ϕ θ) t = ∑ k : P, θ k * iteratedDeriv i (ϕ k) t := by
  have hfun : linearControlPulse ϕ θ = fun s ↦ ∑ k : P, θ k * ϕ k s := rfl
  rw [hfun, iteratedDeriv_fun_sum (fun k _ ↦
    contDiffAt_const.mul (((hϕ k).of_le (Nat.cast_le.mpr hi)).contDiffAt))]
  exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_const_mul_field (θ k) (ϕ k)
/-- Exact parameter partial derivative of `iteratedDeriv i (linearControlPulse ϕ ·) t` (`i ≤ r`). -/
theorem hasDerivAt_param_iteratedDeriv_linearControlPulse [DecidableEq P] {r i : ℕ} {ϕ : P → ℝ → ℝ}
    (hϕ : ∀ l : P, ContDiff ℝ r (ϕ l)) (hi : i ≤ r) (θ : P → ℝ) (k : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDeriv i (linearControlPulse ϕ (Function.update θ k s)) t)
      (iteratedDeriv i (ϕ k) t) (θ k) := by
  have heq : (fun s : ℝ ↦ iteratedDeriv i (linearControlPulse ϕ (Function.update θ k s)) t) =
      fun s : ℝ ↦ ∑ l : P, Function.update θ k s l * iteratedDeriv i (ϕ l) t :=
    funext fun s ↦ iteratedDeriv_linearControlPulse hϕ hi (Function.update θ k s) t
  rw [heq]; exact hasDerivAt_sum_update_mul θ (fun l ↦ iteratedDeriv i (ϕ l) t) k
/-- `C^r` smoothness of `linearControlPulse ϕ θ` on `I` when each `ϕ k` is `C^r` on `I`. -/
theorem contDiffOn_linearControlPulse {r : ℕ} {ϕ : P → ℝ → ℝ} {I : Set ℝ}
    (hϕ : ∀ k : P, ContDiffOn ℝ r (ϕ k) I) (θ : P → ℝ) :
    ContDiffOn ℝ r (linearControlPulse ϕ θ) I :=
  ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hϕ k)
/-- Exact `i`-th domain derivative of `linearControlPulse` (`i ≤ r`) on `UniqueDiffOn` `I`. -/
theorem iteratedDerivWithin_linearControlPulse {r i : ℕ} {ϕ : P → ℝ → ℝ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hϕ : ∀ k : P, ContDiffOn ℝ r (ϕ k) I) (hi : i ≤ r) (θ : P → ℝ)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin i (linearControlPulse ϕ θ) I t =
      ∑ k : P, θ k * iteratedDerivWithin i (ϕ k) I t := by
  have hfun : linearControlPulse ϕ θ = fun s ↦ ∑ k : P, θ k * ϕ k s := rfl
  have hc : ∀ k ∈ (Finset.univ : Finset P),
      ContDiffWithinAt ℝ i (fun s ↦ θ k * ϕ k s) I t := fun k _ ↦
    contDiffWithinAt_const.mul (((hϕ k).of_le (Nat.cast_le.mpr hi)) t ht)
  rw [hfun, iteratedDerivWithin_fun_sum ht hI hc]
  exact Finset.sum_congr rfl fun k _ ↦ iteratedDerivWithin_const_mul_field (θ k) (ϕ k)
/-- Parameter partial derivative of `iteratedDerivWithin i (linearControlPulse ϕ ·) I t`. -/
theorem hasDerivAt_param_iteratedDerivWithin_linearControlPulse [DecidableEq P] {r i : ℕ}
    {ϕ : P → ℝ → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hϕ : ∀ l : P, ContDiffOn ℝ r (ϕ l) I)
    (hi : i ≤ r) (θ : P → ℝ) (k : P) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt
      (fun s : ℝ ↦ iteratedDerivWithin i (linearControlPulse ϕ (Function.update θ k s)) I t)
      (iteratedDerivWithin i (ϕ k) I t) (θ k) := by
  have heq : (fun s : ℝ ↦
      iteratedDerivWithin i (linearControlPulse ϕ (Function.update θ k s)) I t) =
      fun s : ℝ ↦ ∑ l : P, Function.update θ k s l * iteratedDerivWithin i (ϕ l) I t :=
    funext fun s ↦ iteratedDerivWithin_linearControlPulse hI hϕ hi (Function.update θ k s) ht
  rw [heq]; exact hasDerivAt_sum_update_mul θ (fun l ↦ iteratedDerivWithin i (ϕ l) I t) k
end ScalarPulse

section MatrixAnsatz
variable {α M P : Type*} [Fintype M] [Fintype P]
/-- Real drift-plus-control ODE generator `A_d + ∑ m, linearControlPulse (ϕ m) θ t • A_ctrl m`. -/
def controlPulseAnsatz (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ)
    (t : ℝ) (θ : P → ℝ) : Matrix α α ℝ := A_d + ∑ m : M, linearControlPulse (ϕ m) θ t • A_ctrl m
/-- Definitional expansion of `controlPulseAnsatz`. -/
theorem controlPulseAnsatz_def (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) :
    controlPulseAnsatz A_d A_ctrl ϕ t θ =
      A_d + ∑ m : M, linearControlPulse (ϕ m) θ t • A_ctrl m := by rfl
@[simp, grind =] theorem controlPulseAnsatz_apply (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (a b : α) :
    controlPulseAnsatz A_d A_ctrl ϕ t θ a b =
      A_d a b + ∑ m : M, linearControlPulse (ϕ m) θ t * A_ctrl m a b := by
  simp [controlPulseAnsatz_def, Matrix.sum_apply]
@[simp, grind =] theorem controlPulseAnsatz_zero_param (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) :
    controlPulseAnsatz A_d A_ctrl ϕ t 0 = A_d := by ext a b; simp
/-- Skew-symmetry preservation for `controlPulseAnsatz`. -/
theorem controlPulseAnsatz_transpose_eq_neg {A_d : Matrix α α ℝ} {A_ctrl : M → Matrix α α ℝ}
    (hAd : A_dᵀ = -A_d) (hAc : ∀ m : M, (A_ctrl m)ᵀ = -A_ctrl m) (ϕ : M → P → ℝ → ℝ) (t : ℝ)
    (θ : P → ℝ) :
    (controlPulseAnsatz A_d A_ctrl ϕ t θ)ᵀ = -controlPulseAnsatz A_d A_ctrl ϕ t θ := by
  rw [controlPulseAnsatz_def, Matrix.transpose_add, Matrix.transpose_sum, hAd, neg_add]; congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.transpose_smul, hAc m, smul_neg]
/-- Analytical `i`-th time-derivative jet matrix `A^{(i)}(t; \theta)` of `controlPulseAnsatz`. -/
def controlPulseAnsatzJet (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ)
    (t : ℝ) (θ : P → ℝ) (i : ℕ) : Matrix α α ℝ :=
  (if i = 0 then A_d else 0) + ∑ m : M, (∑ k : P, θ k * iteratedDeriv i (ϕ m k) t) • A_ctrl m
/-- Definitional expansion of `controlPulseAnsatzJet`. -/
theorem controlPulseAnsatzJet_def (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (i : ℕ) :
    controlPulseAnsatzJet A_d A_ctrl ϕ t θ i = (if i = 0 then A_d else 0) +
      ∑ m : M, (∑ k : P, θ k * iteratedDeriv i (ϕ m k) t) • A_ctrl m := by rfl
@[simp, grind =] theorem controlPulseAnsatzJet_zero (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) :
    controlPulseAnsatzJet A_d A_ctrl ϕ t θ 0 = controlPulseAnsatz A_d A_ctrl ϕ t θ := by
  simp [controlPulseAnsatzJet_def, controlPulseAnsatz_def, linearControlPulse_def]
@[simp, grind =] theorem controlPulseAnsatzJet_succ (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (i : ℕ) :
    controlPulseAnsatzJet A_d A_ctrl ϕ t θ (i + 1) =
      ∑ m : M, (∑ k : P, θ k * iteratedDeriv (i + 1) (ϕ m k) t) • A_ctrl m := by
  simp [controlPulseAnsatzJet_def]
/-- Parameter partial derivative of `controlPulseAnsatzJet` along `Function.update θ k`. -/
theorem hasDerivAt_param_controlPulseAnsatzJet [Finite α] [DecidableEq P] (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (k : P) (i : ℕ) :
    HasDerivAt (fun s : ℝ ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s) i)
      (∑ m : M, iteratedDeriv i (ϕ m k) t • A_ctrl m) (θ k) := by
  rw [hasDerivAt_realMatrix_iff]; intro a b
  simp only [controlPulseAnsatzJet_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hasDerivAt_sum_update_mul θ (fun l ↦ iteratedDeriv i (ϕ m l) t) k).mul_const (A_ctrl m a b)
  exact ((hasDerivAt_const (θ k) ((if i = 0 then A_d else 0) a b)).fun_add hsum).congr_deriv
    (zero_add _)
/-- Domain-restricted `i`-th time-derivative jet matrix `A^{(i)}(t; \theta)` on `I`. -/
def controlPulseAnsatzJetWithin (I : Set ℝ) (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (i : ℕ) : Matrix α α ℝ :=
  (if i = 0 then A_d else 0) +
    ∑ m : M, (∑ k : P, θ k * iteratedDerivWithin i (ϕ m k) I t) • A_ctrl m
/-- Definitional expansion of `controlPulseAnsatzJetWithin`. -/
theorem controlPulseAnsatzJetWithin_def (I : Set ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (i : ℕ) :
    controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ i = (if i = 0 then A_d else 0) +
      ∑ m : M, (∑ k : P, θ k * iteratedDerivWithin i (ϕ m k) I t) • A_ctrl m := by rfl
@[simp, grind =] theorem controlPulseAnsatzJetWithin_zero (I : Set ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) :
    controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ 0 = controlPulseAnsatz A_d A_ctrl ϕ t θ := by
  simp [controlPulseAnsatzJetWithin_def, controlPulseAnsatz_def, linearControlPulse_def,
    iteratedDerivWithin_zero]
@[simp, grind =] theorem controlPulseAnsatzJetWithin_succ (I : Set ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (i : ℕ) :
    controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ (i + 1) =
      ∑ m : M, (∑ k : P, θ k * iteratedDerivWithin (i + 1) (ϕ m k) I t) • A_ctrl m := by
  simp [controlPulseAnsatzJetWithin_def]
@[simp, grind =] theorem controlPulseAnsatzJetWithin_univ (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) (i : ℕ) :
    controlPulseAnsatzJetWithin Set.univ A_d A_ctrl ϕ t θ i =
      controlPulseAnsatzJet A_d A_ctrl ϕ t θ i := by
  simp [controlPulseAnsatzJetWithin_def, controlPulseAnsatzJet_def, iteratedDerivWithin_univ]
/-- Parameter partial derivative of `controlPulseAnsatzJetWithin` along `Function.update θ k`. -/
theorem hasDerivAt_param_controlPulseAnsatzJetWithin [Finite α] [DecidableEq P] (I : Set ℝ)
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ)
    (θ : P → ℝ) (k : P) (i : ℕ) :
    HasDerivAt
      (fun s : ℝ ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t (Function.update θ k s) i)
      (∑ m : M, iteratedDerivWithin i (ϕ m k) I t • A_ctrl m) (θ k) := by
  rw [hasDerivAt_realMatrix_iff]; intro a b
  simp only [controlPulseAnsatzJetWithin_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hasDerivAt_sum_update_mul θ (fun l ↦ iteratedDerivWithin i (ϕ m l) I t) k).mul_const
      (A_ctrl m a b)
  exact ((hasDerivAt_const (θ k) ((if i = 0 then A_d else 0) a b)).fun_add hsum).congr_deriv
    (zero_add _)
end MatrixAnsatz

/-- Real Schrödinger representation of a complex drift-plus-control Hamiltonian with pulses
`linearControlPulse (ϕ m) θ t` coincides with `controlPulseAnsatz`. -/
theorem realSchrodingerMatrix_hamiltonianWithControl_eq_controlPulseAnsatz
    {ι M P : Type*} [Fintype M] [Fintype P] (H_d : Matrix ι ι ℂ) (H_ctrl : M → Matrix ι ι ℂ)
    (ϕ : M → P → ℝ → ℝ) (t : ℝ) (θ : P → ℝ) :
    realSchrodingerMatrix (hamiltonianWithControl H_d
        (fun s p ↦ ∑ m : M, (linearControlPulse (ϕ m) p s : ℂ) • H_ctrl m) t θ) =
      controlPulseAnsatz (realSchrodingerMatrix H_d)
        (fun m ↦ realSchrodingerMatrix (H_ctrl m)) ϕ t θ := by
  have hsum : ∀ (s : Finset M) (g : M → Matrix ι ι ℂ),
      realSchrodingerMatrix (∑ m ∈ s, g m) = ∑ m ∈ s, realSchrodingerMatrix (g m) := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, realSchrodingerMatrix_add, ih, Finset.sum_insert hm]
  rw [hamiltonianWithControl_def, realSchrodingerMatrix_add, hsum, controlPulseAnsatz_def]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [show (linearControlPulse (ϕ m) θ t : ℂ) • H_ctrl m =
      linearControlPulse (ϕ m) θ t • H_ctrl m by ext; simp [Complex.real_smul],
      realSchrodingerMatrix_smul]
/-- Disjoint per-channel basis supported on channel `m = j` for multi-index parameters `⟨m, k⟩`. -/
def blockControlBasis {N_C : ℕ} (n_j : Fin N_C → ℕ)
    (basis : ∀ j : Fin N_C, Fin (n_j j) → ℝ → ℝ) (j : Fin N_C)
    (p : Σ m : Fin N_C, Fin (n_j m)) (t : ℝ) : ℝ :=
  if h : p.1 = j then basis j (h ▸ p.2) t else 0
/-- Definitional expansion of `blockControlBasis`. -/
theorem blockControlBasis_def {N_C : ℕ} (n_j : Fin N_C → ℕ)
    (basis : ∀ j : Fin N_C, Fin (n_j j) → ℝ → ℝ) (j : Fin N_C)
    (p : Σ m : Fin N_C, Fin (n_j m)) (t : ℝ) :
    blockControlBasis n_j basis j p t = if h : p.1 = j then basis j (h ▸ p.2) t else 0 := by rfl
@[simp, grind =] theorem blockControlBasis_same {N_C : ℕ} (n_j : Fin N_C → ℕ)
    (basis : ∀ j : Fin N_C, Fin (n_j j) → ℝ → ℝ) (j : Fin N_C) (k : Fin (n_j j)) (t : ℝ) :
    blockControlBasis n_j basis j ⟨j, k⟩ t = basis j k t := by simp [blockControlBasis_def]
/-- Vanishing of `blockControlBasis` on any off-channel multi-index `m ≠ j`. -/
theorem blockControlBasis_of_ne {N_C : ℕ} (n_j : Fin N_C → ℕ)
    (basis : ∀ j : Fin N_C, Fin (n_j j) → ℝ → ℝ) {m j : Fin N_C} (hm : m ≠ j)
    (k : Fin (n_j m)) (t : ℝ) : blockControlBasis n_j basis j ⟨m, k⟩ t = 0 := by
  simp [blockControlBasis_def, hm]
/-- Total parameter count `|Σ m : Fin N_C, Fin (n_j m)| = ∑ m, n_j m`. -/
theorem card_sigma_fin_eq_sum {N_C : ℕ} (n_j : Fin N_C → ℕ) :
    Fintype.card (Σ m : Fin N_C, Fin (n_j m)) = ∑ m : Fin N_C, n_j m := by simp
/-- On `blockControlBasis`, `linearControlPulse` collapses to `∑ k, θ ⟨j, k⟩ * basis j k t`. -/
theorem linearControlPulse_blockControlBasis {N_C : ℕ} (n_j : Fin N_C → ℕ)
    (basis : ∀ j : Fin N_C, Fin (n_j j) → ℝ → ℝ) (j : Fin N_C)
    (θ : (Σ m : Fin N_C, Fin (n_j m)) → ℝ) (t : ℝ) :
    linearControlPulse (blockControlBasis n_j basis j) θ t =
      ∑ k : Fin (n_j j), θ ⟨j, k⟩ * basis j k t := by
  rw [linearControlPulse_def, Fintype.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [blockControlBasis_same]
  · exact fun m _ hm ↦ Finset.sum_eq_zero fun k _ ↦ by rw [blockControlBasis_of_ne n_j basis hm,
      mul_zero]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
/-- On `blockControlBasis`, `controlPulseAnsatz` expands into per-channel basis sums. -/
theorem controlPulseAnsatz_blockControlBasis {α : Type*} {N_C : ℕ} (n_j : Fin N_C → ℕ)
    (A_d : Matrix α α ℝ) (A_ctrl : Fin N_C → Matrix α α ℝ)
    (basis : ∀ j : Fin N_C, Fin (n_j j) → ℝ → ℝ) (t : ℝ)
    (θ : (Σ m : Fin N_C, Fin (n_j m)) → ℝ) :
    controlPulseAnsatz A_d A_ctrl (blockControlBasis n_j basis) t θ =
      A_d + ∑ j : Fin N_C, (∑ k : Fin (n_j j), θ ⟨j, k⟩ * basis j k t) • A_ctrl j := by
  rw [controlPulseAnsatz_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [linearControlPulse_blockControlBasis]
section SmoothAnsatzJet
open scoped Matrix.Norms.Frobenius
private lemma iteratedDeriv_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {r : ℕ} (hf : ContDiff ℝ r f) :
    ∀ {i : ℕ}, i ≤ r → ∀ t : ℝ, iteratedDeriv i (fun s ↦ L (f s)) t = L (iteratedDeriv i f t) := by
  intro i; induction i generalizing f r with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro hi t; obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hf' := hf; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf'
    have hd : deriv (fun s ↦ L (f s)) = fun s ↦ L (deriv f s) :=
      funext fun s ↦ (L.hasFDerivAt.comp_hasDerivAt s hf'.1.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ', hd, ih hf'.2.2 (by omega), ← iteratedDeriv_succ']
variable {α M P : Type*} [Fintype α] [Fintype M] [Fintype P]
/-- `C^r` smoothness of `s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ` when every `ϕ m k` is `C^r`. -/
theorem contDiff_controlPulseAnsatz {r : ℕ} (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    {ϕ : M → P → ℝ → ℝ} (hϕ : ∀ m k, ContDiff ℝ r (ϕ m k)) (θ : P → ℝ) :
    ContDiff ℝ r (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ) := by
  change ContDiff ℝ r (fun s ↦ ofEntryCLM α (fun a b ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ a b))
  refine (ofEntryCLM α).contDiff.comp (contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ ?_)
  simp only [controlPulseAnsatz_apply]
  exact contDiff_const.add (ContDiff.sum fun m _ ↦
    (contDiff_linearControlPulse (hϕ m) θ).mul contDiff_const)
/-- Exact `i`-th time derivative (`i ≤ r`) of `controlPulseAnsatz` equals `controlPulseAnsatzJet`.
-/
theorem iteratedDeriv_controlPulseAnsatz {r i : ℕ} (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) {ϕ : M → P → ℝ → ℝ} (hϕ : ∀ m k, ContDiff ℝ r (ϕ m k)) (hi : i ≤ r)
    (t : ℝ) (θ : P → ℝ) :
    iteratedDeriv i (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ) t =
      controlPulseAnsatzJet A_d A_ctrl ϕ t θ i := by
  have hcA := contDiff_controlPulseAnsatz A_d A_ctrl hϕ θ; ext a b
  have hproj := iteratedDeriv_clm_comp (entryCLM α a b) hcA hi t
  change iteratedDeriv i (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ a b) t =
    (iteratedDeriv i (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ) t) a b at hproj
  rw [← hproj]; simp only [controlPulseAnsatz_apply, controlPulseAnsatzJet_def, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hc_pulse : ∀ m : M,
      ContDiffAt ℝ i (fun s ↦ linearControlPulse (ϕ m) θ s * A_ctrl m a b) t := fun m ↦
    (((contDiff_linearControlPulse (hϕ m) θ).of_le (Nat.cast_le.mpr hi)).contDiffAt).mul
      contDiffAt_const
  change iteratedDeriv i ((fun _ ↦ A_d a b) +
    fun s ↦ ∑ m : M, linearControlPulse (ϕ m) θ s * A_ctrl m a b) t = _
  rw [iteratedDeriv_add contDiffAt_const (ContDiffAt.sum fun m _ ↦ hc_pulse m),
    iteratedDeriv_fun_sum (fun m _ ↦ hc_pulse m)]; congr 1
  · rcases i with _ | i <;> simp [iteratedDeriv_const]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (fun s ↦ linearControlPulse (ϕ m) θ s * A_ctrl m a b) =
        fun s ↦ A_ctrl m a b * linearControlPulse (ϕ m) θ s := funext fun _ ↦ mul_comm _ _
    rw [hmul, iteratedDeriv_const_mul_field, iteratedDeriv_linearControlPulse (hϕ m) hi θ t,
      mul_comm]
/-- Parameter partial derivative of the `i`-th time derivative (`i ≤ r`) of `controlPulseAnsatz`. -/
theorem hasDerivAt_param_iteratedDeriv_controlPulseAnsatz [DecidableEq P] {r i : ℕ}
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) {ϕ : M → P → ℝ → ℝ}
    (hϕ : ∀ m l, ContDiff ℝ r (ϕ m l)) (hi : i ≤ r) (t : ℝ) (θ : P → ℝ) (k : P) :
    HasDerivAt
      (fun s : ℝ ↦
        iteratedDeriv i (fun u ↦ controlPulseAnsatz A_d A_ctrl ϕ u (Function.update θ k s)) t)
      (∑ m : M, iteratedDeriv i (ϕ m k) t • A_ctrl m) (θ k) := by
  have heq : (fun s : ℝ ↦
      iteratedDeriv i (fun u ↦ controlPulseAnsatz A_d A_ctrl ϕ u (Function.update θ k s)) t) =
      fun s : ℝ ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s) i :=
    funext fun s ↦ iteratedDeriv_controlPulseAnsatz A_d A_ctrl hϕ hi t (Function.update θ k s)
  rw [heq]; exact hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t θ k i
private lemma iteratedDerivWithin_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {r : ℕ}
    (hf : ContDiffOn ℝ r f I) :
    ∀ {i : ℕ}, i ≤ r → ∀ {t : ℝ}, t ∈ I →
      iteratedDerivWithin i (fun s ↦ L (f s)) I t = L (iteratedDerivWithin i f I t) := by
  intro i; induction i generalizing f r with
  | zero => intro _ t ht; simp [iteratedDerivWithin_zero]
  | succ i ih =>
    intro hi t ht; obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hf' := hf; rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hI] at hf'
    have hEq : Set.EqOn (derivWithin (fun s ↦ L (f s)) I) (fun s ↦ L (derivWithin f I s)) I :=
      fun s hs ↦ (L.hasFDerivAt.comp_hasDerivWithinAt s
        (hf'.1 s hs).hasDerivWithinAt).derivWithin (hI s hs)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hEq ht,
      ih hf'.2.2 (by omega) ht, ← iteratedDerivWithin_succ']
/-- `C^r` smoothness of `s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ` on `I`. -/
theorem contDiffOn_controlPulseAnsatz {r : ℕ} {I : Set ℝ} (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) {ϕ : M → P → ℝ → ℝ}
    (hϕ : ∀ m k, ContDiffOn ℝ r (ϕ m k) I) (θ : P → ℝ) :
    ContDiffOn ℝ r (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ) I := by
  change ContDiffOn ℝ r
    (fun s ↦ ofEntryCLM α (fun a b ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ a b)) I
  refine (ofEntryCLM α).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr fun b ↦ ?_)
  simp only [controlPulseAnsatz_apply]
  exact contDiffOn_const.add (ContDiffOn.sum fun m _ ↦
    (contDiffOn_linearControlPulse (hϕ m) θ).mul contDiffOn_const)
/-- Exact `i`-th domain time derivative (`i ≤ r`) of `controlPulseAnsatz` on `UniqueDiffOn` `I`
equals `controlPulseAnsatzJetWithin`. -/
theorem iteratedDerivWithin_controlPulseAnsatz {r i : ℕ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) {ϕ : M → P → ℝ → ℝ}
    (hϕ : ∀ m k, ContDiffOn ℝ r (ϕ m k) I) (hi : i ≤ r) {t : ℝ} (ht : t ∈ I) (θ : P → ℝ) :
    iteratedDerivWithin i (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ) I t =
      controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ i := by
  have hcA := contDiffOn_controlPulseAnsatz A_d A_ctrl hϕ θ; ext a b
  have hproj := iteratedDerivWithin_clm_comp (entryCLM α a b) hI hcA hi ht
  change iteratedDerivWithin i (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ a b) I t =
    (iteratedDerivWithin i (fun s ↦ controlPulseAnsatz A_d A_ctrl ϕ s θ) I t) a b at hproj
  rw [← hproj]; simp only [controlPulseAnsatz_apply, controlPulseAnsatzJetWithin_def,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hc_pulse : ∀ m : M,
      ContDiffWithinAt ℝ i (fun s ↦ linearControlPulse (ϕ m) θ s * A_ctrl m a b) I t :=
    fun m ↦ (((contDiffOn_linearControlPulse (hϕ m) θ).of_le
      (Nat.cast_le.mpr hi)) t ht).mul contDiffWithinAt_const
  change iteratedDerivWithin i ((fun _ ↦ A_d a b) +
    fun s ↦ ∑ m : M, linearControlPulse (ϕ m) θ s * A_ctrl m a b) I t = _
  rw [iteratedDerivWithin_add ht hI contDiffWithinAt_const
      (ContDiffWithinAt.sum fun m _ ↦ hc_pulse m),
    iteratedDerivWithin_fun_sum ht hI fun m _ ↦ hc_pulse m]; congr 1
  · rcases i with _ | i <;> simp [iteratedDerivWithin_const]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (fun s ↦ linearControlPulse (ϕ m) θ s * A_ctrl m a b) =
        fun s ↦ A_ctrl m a b * linearControlPulse (ϕ m) θ s := funext fun _ ↦ mul_comm _ _
    rw [hmul, iteratedDerivWithin_const_mul_field,
      iteratedDerivWithin_linearControlPulse hI (hϕ m) hi θ ht, mul_comm]
/-- Parameter partial derivative of the `i`-th domain time derivative (`i ≤ r`) of
`controlPulseAnsatz`. -/
theorem hasDerivAt_param_iteratedDerivWithin_controlPulseAnsatz [DecidableEq P] {r i : ℕ}
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    {ϕ : M → P → ℝ → ℝ} (hϕ : ∀ m l, ContDiffOn ℝ r (ϕ m l) I) (hi : i ≤ r) {t : ℝ}
    (ht : t ∈ I) (θ : P → ℝ) (k : P) :
    HasDerivAt
      (fun s : ℝ ↦ iteratedDerivWithin i
        (fun u ↦ controlPulseAnsatz A_d A_ctrl ϕ u (Function.update θ k s)) I t)
      (∑ m : M, iteratedDerivWithin i (ϕ m k) I t • A_ctrl m) (θ k) := by
  have heq : (fun s : ℝ ↦ iteratedDerivWithin i
      (fun u ↦ controlPulseAnsatz A_d A_ctrl ϕ u (Function.update θ k s)) I t) =
      fun s : ℝ ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t (Function.update θ k s) i :=
    funext fun s ↦ iteratedDerivWithin_controlPulseAnsatz hI A_d A_ctrl hϕ hi ht
      (Function.update θ k s)
  rw [heq]; exact hasDerivAt_param_controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ k i
end SmoothAnsatzJet
end ControlPulseAnsatz

/-! ### 2. Cox–de Boor B-spline carrier-wave envelopes, amplitude bounds, and local support -/
section BSplinePulses
/-- Clamped Cox–de Boor B-spline envelope evaluated with `BSpline.clampedBasis`. -/
def bsplineEnvelope (knots : ℕ → ℝ) (deg n : ℕ) (θ : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), θ i * BSpline.clampedBasis knots deg n i.1 t
/-- Definitional expansion of `bsplineEnvelope`. -/
theorem bsplineEnvelope_def (knots : ℕ → ℝ) (deg n : ℕ) (θ : Fin (n + 1) → ℝ) (t : ℝ) :
    bsplineEnvelope knots deg n θ t =
      ∑ i : Fin (n + 1), θ i * BSpline.clampedBasis knots deg n i.1 t := by rfl
@[simp, grind =] theorem bsplineEnvelope_zero_param (knots : ℕ → ℝ) (deg n : ℕ) (t : ℝ) :
    bsplineEnvelope knots deg n 0 t = 0 := by simp [bsplineEnvelope_def]
/-- `bsplineEnvelope` as a `linearControlPulse` over `Fin (n + 1)`. -/
theorem bsplineEnvelope_eq_linearControlPulse (knots : ℕ → ℝ) (deg n : ℕ)
    (θ : Fin (n + 1) → ℝ) (t : ℝ) : bsplineEnvelope knots deg n θ t =
      linearControlPulse (fun i : Fin (n + 1) ↦ BSpline.clampedBasis knots deg n i.1) θ t := by rfl
/-- Carrier-modulated B-spline control pulse `\cos(\omega t + \mathrm{phase}) S(t; \theta)`. -/
def bsplineCarrierPulse (knots : ℕ → ℝ) (deg n : ℕ) (ω phase : ℝ) (θ : Fin (n + 1) → ℝ)
    (t : ℝ) : ℝ := Real.cos (ω * t + phase) * bsplineEnvelope knots deg n θ t
/-- Definitional expansion of `bsplineCarrierPulse`. -/
theorem bsplineCarrierPulse_def (knots : ℕ → ℝ) (deg n : ℕ) (ω phase : ℝ)
    (θ : Fin (n + 1) → ℝ) (t : ℝ) : bsplineCarrierPulse knots deg n ω phase θ t =
      Real.cos (ω * t + phase) * bsplineEnvelope knots deg n θ t := by rfl
@[simp, grind =] theorem bsplineCarrierPulse_zero_param (knots : ℕ → ℝ) (deg n : ℕ)
    (ω phase t : ℝ) : bsplineCarrierPulse knots deg n ω phase 0 t = 0 := by
  simp [bsplineCarrierPulse_def]
/-- At phase `-\pi / 2`, `bsplineCarrierPulse` realizes `\sin(\omega t) S(t; \theta)`. -/
theorem bsplineCarrierPulse_neg_pi_div_two (knots : ℕ → ℝ) (deg n : ℕ) (ω : ℝ)
    (θ : Fin (n + 1) → ℝ) (t : ℝ) : bsplineCarrierPulse knots deg n ω (-Real.pi / 2) θ t =
      Real.sin (ω * t) * bsplineEnvelope knots deg n θ t := by
  rw [bsplineCarrierPulse_def, show ω * t + -Real.pi / 2 = ω * t - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]
/-- Constant-coefficient reproduction `S(t; c) = c` on `[knots deg, knots (n + 1)]`. -/
theorem bsplineEnvelope_const_eq {knots : ℕ → ℝ} (hk : Monotone knots) {deg n : ℕ}
    (hk_lt : knots deg < knots (n + 1)) (c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (knots deg) (knots (n + 1))) :
    bsplineEnvelope knots deg n (fun _ ↦ c) t = c := by
  have hdeg : deg ≤ n := by by_contra h; exact not_le_of_gt hk_lt (hk (by omega))
  rw [bsplineEnvelope_def, ← Finset.mul_sum,
    BSpline.sum_clampedBasis_fin_eq_one hk hdeg hk_lt ht, mul_one]
/-- Convex-hull containment `bsplineEnvelope knots deg n θ t ∈ [a, b]` on `[k_deg, k_{n+1}]`. -/
theorem bsplineEnvelope_mem_Icc_of_mem_Icc {knots : ℕ → ℝ} (hk : Monotone knots) {deg n : ℕ}
    (hk_lt : knots deg < knots (n + 1)) {θ : Fin (n + 1) → ℝ} {a b : ℝ}
    (hθ : ∀ i : Fin (n + 1), θ i ∈ Set.Icc a b) {t : ℝ}
    (ht : t ∈ Set.Icc (knots deg) (knots (n + 1))) :
    bsplineEnvelope knots deg n θ t ∈ Set.Icc a b := by
  have hdeg : deg ≤ n := by by_contra h; exact not_le_of_gt hk_lt (hk (by omega))
  have hsum := BSpline.sum_clampedBasis_fin_eq_one hk hdeg hk_lt ht
  have hnn : ∀ i : Fin (n + 1), 0 ≤ BSpline.clampedBasis knots deg n i.1 t := fun i ↦
    BSpline.clampedBasis_nonneg hk deg n i.1 t
  rw [bsplineEnvelope_def]; refine ⟨?_, ?_⟩
  · calc a = ∑ i : Fin (n + 1), a * BSpline.clampedBasis knots deg n i.1 t := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hθ i).1 (hnn i)
  · calc _ ≤ ∑ i : Fin (n + 1), b * BSpline.clampedBasis knots deg n i.1 t :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hθ i).2 (hnn i)
      _ = b := by rw [← Finset.mul_sum, hsum, mul_one]
/-- Partition-of-unity amplitude bound `|bsplineEnvelope knots deg n θ t| ≤ B`. -/
theorem abs_bsplineEnvelope_le_of_mem_Icc {knots : ℕ → ℝ} (hk : Monotone knots) {deg n : ℕ}
    (hk_lt : knots deg < knots (n + 1)) {θ : Fin (n + 1) → ℝ} {B : ℝ}
    (hθ : ∀ i : Fin (n + 1), |θ i| ≤ B) {t : ℝ} (ht : t ∈ Set.Icc (knots deg) (knots (n + 1))) :
    |bsplineEnvelope knots deg n θ t| ≤ B :=
  abs_le.mpr (bsplineEnvelope_mem_Icc_of_mem_Icc hk hk_lt (fun i ↦ abs_le.mp (hθ i)) ht)
/-- Amplitude bound on `Set.Icc (knots deg) (knots (n + 1))` for `|a t| ≤ 1`. -/
theorem abs_carrier_mul_bsplineEnvelope_le_of_mem_Icc {knots : ℕ → ℝ} (hk : Monotone knots)
    {deg n : ℕ} (hk_lt : knots deg < knots (n + 1)) {a : ℝ → ℝ} {t : ℝ} (ha : |a t| ≤ 1)
    {θ : Fin (n + 1) → ℝ} {B : ℝ} (hθ : ∀ i : Fin (n + 1), |θ i| ≤ B)
    (ht : t ∈ Set.Icc (knots deg) (knots (n + 1))) :
    |a t * bsplineEnvelope knots deg n θ t| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg (θ 0)).trans (hθ 0)
  rw [abs_mul]
  exact (mul_le_mul ha (abs_bsplineEnvelope_le_of_mem_Icc hk hk_lt hθ ht) (abs_nonneg _)
    zero_le_one).trans (by linarith)
/-- Partition-of-unity amplitude bound `|bsplineCarrierPulse knots deg n ω phase θ t| ≤ B`. -/
theorem abs_bsplineCarrierPulse_le_of_mem_Icc {knots : ℕ → ℝ} (hk : Monotone knots) {deg n : ℕ}
    (hk_lt : knots deg < knots (n + 1)) (ω phase : ℝ) {θ : Fin (n + 1) → ℝ} {B : ℝ}
    (hθ : ∀ i : Fin (n + 1), |θ i| ≤ B) {t : ℝ} (ht : t ∈ Set.Icc (knots deg) (knots (n + 1))) :
    |bsplineCarrierPulse knots deg n ω phase θ t| ≤ B :=
  abs_carrier_mul_bsplineEnvelope_le_of_mem_Icc (a := fun s ↦ Real.cos (ω * s + phase)) hk hk_lt
    (Real.abs_cos_le_one (ω * t + phase)) hθ ht
/-- Compact local support on `t < knots (n + 1)` outside `[knots i, knots (i + deg + 1))`. -/
theorem bsplineEnvelope_update_eq_of_lt {knots : ℕ → ℝ} (hk : Monotone knots) {deg n : ℕ}
    (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (s : ℝ) {t : ℝ} (ht_lt : t < knots (n + 1))
    (ht_supp : t ∉ Set.Ico (knots i.1) (knots (i.1 + deg + 1))) :
    bsplineEnvelope knots deg n (Function.update θ i s) t = bsplineEnvelope knots deg n θ t := by
  rw [bsplineEnvelope_def, bsplineEnvelope_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; rw [BSpline.clampedBasis_eq_basis_of_lt knots deg n j.1 ht_lt,
      BSpline.basis_eq_zero_of_notMem hk ht_supp, mul_zero, mul_zero]
  · rw [Function.update_of_ne hji]
/-- Compact local support of `bsplineCarrierPulse` on `t < knots (n + 1)`. -/
theorem bsplineCarrierPulse_update_eq_of_lt {knots : ℕ → ℝ} (hk : Monotone knots) {deg n : ℕ}
    (ω phase : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (s : ℝ) {t : ℝ}
    (ht_lt : t < knots (n + 1)) (ht_supp : t ∉ Set.Ico (knots i.1) (knots (i.1 + deg + 1))) :
    bsplineCarrierPulse knots deg n ω phase (Function.update θ i s) t =
      bsplineCarrierPulse knots deg n ω phase θ t := by
  rw [bsplineCarrierPulse_def, bsplineCarrierPulse_def,
    bsplineEnvelope_update_eq_of_lt hk θ i s ht_lt ht_supp]
/-- Right-endpoint evaluation `bsplineEnvelope knots deg n θ (knots (n + 1)) = θ ⟨n, ...⟩`. -/
theorem bsplineEnvelope_right_endpoint {knots : ℕ → ℝ} {deg n : ℕ}
    (hk_lt : knots deg < knots (n + 1)) (θ : Fin (n + 1) → ℝ) :
    bsplineEnvelope knots deg n θ (knots (n + 1)) = θ ⟨n, Nat.lt_succ_self n⟩ := by
  rw [bsplineEnvelope_def]; simp_rw [BSpline.clampedBasis_right hk_lt]
  rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
  · simp
  · exact fun j _ hj ↦ by simp [show j.1 ≠ n from fun h ↦ hj (Fin.ext h)]
  · exact fun hn ↦ False.elim (hn (Finset.mem_univ _))
end BSplinePulses

/-! ### 3. Parameter-derivative jet recursion and parameter-independent gradient accumulation -/
section EfficientGradientAccumulation
private lemma hasDerivAt_realMatrix_smul {α : Type*} [Finite α] (c : ℝ)
    {B : ℝ → Matrix α α ℝ} {B' : Matrix α α ℝ} {s₀ : ℝ} (h : HasDerivAt B B' s₀) :
    HasDerivAt (fun s ↦ c • B s) (c • B') s₀ := by
  rw [hasDerivAt_realMatrix_iff] at h ⊢
  intro a b; simp only [Matrix.smul_apply, smul_eq_mul]; exact (h a b).const_mul c
private lemma hasDerivAt_realMatrix_neg {α : Type*} [Finite α]
    {B : ℝ → Matrix α α ℝ} {B' : Matrix α α ℝ} {s₀ : ℝ} (h : HasDerivAt B B' s₀) :
    HasDerivAt (fun s ↦ -B s) (-B') s₀ := by
  simpa only [neg_one_smul] using hasDerivAt_realMatrix_smul (-1 : ℝ) h
private lemma hasDerivAt_realMatrix_sum {α ι : Type*} [Finite α] (u : Finset ι)
    {B : ι → ℝ → Matrix α α ℝ} {B' : ι → Matrix α α ℝ} {s₀ : ℝ}
    (h : ∀ i ∈ u, HasDerivAt (B i) (B' i) s₀) :
    HasDerivAt (fun s ↦ ∑ i ∈ u, B i s) (∑ i ∈ u, B' i) s₀ := by
  rw [hasDerivAt_realMatrix_iff]; intro a b; simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun i hi ↦ (hasDerivAt_realMatrix_iff.mp (h i hi)) a b

section FintypeCarrier
variable {α : Type*} [Fintype α]
private lemma hasDerivAt_realMatrix_mul {M₁ M₂ : ℝ → Matrix α α ℝ} {M₁' M₂' : Matrix α α ℝ}
    {s₀ : ℝ} (h₁ : HasDerivAt M₁ M₁' s₀) (h₂ : HasDerivAt M₂ M₂' s₀) :
    HasDerivAt (fun s ↦ M₁ s * M₂ s) (M₁' * M₂ s₀ + M₁ s₀ * M₂') s₀ := by
  rw [hasDerivAt_realMatrix_iff] at h₁ h₂ ⊢
  intro a b; simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun c _ ↦ (h₁ a c).mul (h₂ c b)
private lemma hasDerivAt_neg_mulVec_add_dotProduct {L R : ℝ → Matrix α α ℝ}
    {L' R' : Matrix α α ℝ} {s₀ : ℝ} (hL : HasDerivAt L L' s₀) (hR : HasDerivAt R R' s₀)
    (w_curr w_next lam : α → ℝ) :
    HasDerivAt (fun s ↦ -((L s *ᵥ w_next + R s *ᵥ w_curr) ⬝ᵥ lam))
      (-((L' *ᵥ w_next + R' *ᵥ w_curr) ⬝ᵥ lam)) s₀ := by
  have hLe := hasDerivAt_realMatrix_iff.mp hL; have hRe := hasDerivAt_realMatrix_iff.mp hR
  have hpos : HasDerivAt (fun s ↦ (L s *ᵥ w_next + R s *ᵥ w_curr) ⬝ᵥ lam)
      ((L' *ᵥ w_next + R' *ᵥ w_curr) ⬝ᵥ lam) s₀ := by
    simp only [dotProduct, Pi.add_apply, Matrix.mulVec]
    exact HasDerivAt.fun_sum fun a _ ↦
      (((HasDerivAt.fun_sum fun b _ ↦ (hLe a b).mul_const (w_next b)).fun_add
        (HasDerivAt.fun_sum fun b _ ↦ (hRe a b).mul_const (w_curr b)))).mul_const (lam a)
  simpa only [neg_one_mul] using hpos.const_mul (-1 : ℝ)
private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec (B : Matrix α α ℝ)
    (x y : α → ℝ) : (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
/-- Channel-factored inner product `((∑_m dc_m • A_ctrl m) *ᵥ x) ⬝ᵥ y`. -/
theorem sum_smul_mulVec_dotProduct_left {M : Type*} [Fintype M] (dc : M → ℝ)
    (A_ctrl : M → Matrix α α ℝ) (x y : α → ℝ) :
    ((∑ m : M, dc m • A_ctrl m) *ᵥ x) ⬝ᵥ y = ∑ m : M, dc m * ((A_ctrl m *ᵥ x) ⬝ᵥ y) := by
  rw [Matrix.sum_mulVec, sum_dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
/-- Transposed channel-factored inner product `∑_m dc_m (x ⬝ᵥ ((A_ctrl m)ᵀ *ᵥ y))`. -/
theorem sum_smul_mulVec_dotProduct_transpose {M : Type*} [Fintype M] (dc : M → ℝ)
    (A_ctrl : M → Matrix α α ℝ) (x y : α → ℝ) :
    ((∑ m : M, dc m • A_ctrl m) *ᵥ x) ⬝ᵥ y = ∑ m : M, dc m * (x ⬝ᵥ ((A_ctrl m)ᵀ *ᵥ y)) := by
  rw [sum_smul_mulVec_dotProduct_left]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec]
/-- Shared-vector evaluation of both `t_n` and `t_{n+1}` channel inner products from the single
`|M|`-vector family `v_ctrl m = (A_ctrl m)ᵀ *ᵥ y`. -/
theorem sum_smul_mulVec_dotProduct_pair_transpose {M : Type*} [Fintype M] (dc_curr dc_next : M → ℝ)
    (A_ctrl : M → Matrix α α ℝ) (x₁ x₂ y : α → ℝ) :
    let v_ctrl : M → (α → ℝ) := fun m ↦ (A_ctrl m)ᵀ *ᵥ y
    (((∑ m : M, dc_curr m • A_ctrl m) *ᵥ x₁) ⬝ᵥ y = ∑ m : M, dc_curr m * (x₁ ⬝ᵥ v_ctrl m)) ∧
      (((∑ m : M, dc_next m • A_ctrl m) *ᵥ x₂) ⬝ᵥ y = ∑ m : M, dc_next m * (x₂ ⬝ᵥ v_ctrl m)) :=
  ⟨sum_smul_mulVec_dotProduct_transpose dc_curr A_ctrl x₁ y,
    sum_smul_mulVec_dotProduct_transpose dc_next A_ctrl x₂ y⟩
/-- Recursive evaluator for `\langle (\partial D_{n,j}) w, y \rangle` using precomputed channel
vectors `ctrl_w m i = A_ctrl m *ᵥ (D_{n,i} *ᵥ w)`. -/
def channelDerivInner {M : Type*} [Fintype M] (A_deriv : ℕ → Matrix α α ℝ)
    (ctrl_w : M → ℕ → (α → ℝ)) (dc : M → ℕ → ℝ) : ℕ → (α → ℝ) → ℝ
  | 0, _ => 0
  | j + 1, y => (Finset.range (j + 1)).attach.sum fun i ↦ (j.choose i.1 : ℝ) *
      ((∑ m : M, dc m (j - i.1) * (ctrl_w m i.1 ⬝ᵥ y)) +
        channelDerivInner A_deriv ctrl_w dc i.1 ((A_deriv (j - i.1))ᵀ *ᵥ y))
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem channelDerivInner_zero {M : Type*} [Fintype M]
    (A_deriv : ℕ → Matrix α α ℝ) (ctrl_w : M → ℕ → (α → ℝ)) (dc : M → ℕ → ℝ) (y : α → ℝ) :
    channelDerivInner A_deriv ctrl_w dc 0 y = 0 := by simp [channelDerivInner]
@[simp, grind =] theorem channelDerivInner_succ {M : Type*} [Fintype M]
    (A_deriv : ℕ → Matrix α α ℝ) (ctrl_w : M → ℕ → (α → ℝ)) (dc : M → ℕ → ℝ) (j : ℕ) (y : α → ℝ) :
    channelDerivInner A_deriv ctrl_w dc (j + 1) y = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ((∑ m : M, dc m (j - i) * (ctrl_w m i ⬝ᵥ y)) +
        channelDerivInner A_deriv ctrl_w dc i ((A_deriv (j - i))ᵀ *ᵥ y)) := by
  conv_lhs => rw [channelDerivInner]
  exact Finset.sum_attach (Finset.range (j + 1)) fun i ↦ (j.choose i : ℝ) *
    ((∑ m : M, dc m (j - i) * (ctrl_w m i ⬝ᵥ y)) +
      channelDerivInner A_deriv ctrl_w dc i ((A_deriv (j - i))ᵀ *ᵥ y))
/-- Parameter-type-free scalar pairing weights extracted solely from `A_deriv` and `ctrl_w`. -/
def channelBasisPairing {M : Type*} (A_deriv : ℕ → Matrix α α ℝ) (ctrl_w : M → ℕ → (α → ℝ)) :
    ℕ → (α → ℝ) → M → ℕ → ℝ
  | 0, _, _, _ => 0
  | j + 1, y, m, r =>
      (∑ i ∈ Finset.range (j + 1), if j - i = r then (j.choose i : ℝ) * (ctrl_w m i ⬝ᵥ y) else 0) +
      (Finset.range (j + 1)).attach.sum fun i ↦
        (j.choose i.1 : ℝ) * channelBasisPairing A_deriv ctrl_w i.1 ((A_deriv (j - i.1))ᵀ *ᵥ y) m r
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem channelBasisPairing_zero {M : Type*} (A_deriv : ℕ → Matrix α α ℝ)
    (ctrl_w : M → ℕ → (α → ℝ)) (y : α → ℝ) (m : M) (r : ℕ) :
    channelBasisPairing A_deriv ctrl_w 0 y m r = 0 := by simp [channelBasisPairing]
@[simp, grind =] theorem channelBasisPairing_succ {M : Type*} (A_deriv : ℕ → Matrix α α ℝ)
    (ctrl_w : M → ℕ → (α → ℝ)) (j : ℕ) (y : α → ℝ) (m : M) (r : ℕ) :
    channelBasisPairing A_deriv ctrl_w (j + 1) y m r =
      (∑ i ∈ Finset.range (j + 1), if j - i = r then (j.choose i : ℝ) * (ctrl_w m i ⬝ᵥ y) else 0) +
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * channelBasisPairing A_deriv ctrl_w i ((A_deriv (j - i))ᵀ *ᵥ y) m r := by
  conv_lhs => rw [channelBasisPairing]
  congr 1
  exact Finset.sum_attach (Finset.range (j + 1)) fun i ↦
    (j.choose i : ℝ) * channelBasisPairing A_deriv ctrl_w i ((A_deriv (j - i))ᵀ *ᵥ y) m r
/-- `channelBasisPairing` vanishes for derivative orders `r ≥ j`. -/
theorem channelBasisPairing_eq_zero_of_le {M : Type*} (A_deriv : ℕ → Matrix α α ℝ)
    (ctrl_w : M → ℕ → (α → ℝ)) {j r : ℕ} (hjr : j ≤ r) (y : α → ℝ) (m : M) :
    channelBasisPairing A_deriv ctrl_w j y m r = 0 := by
  induction j using Nat.strongRecOn generalizing y with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [channelBasisPairing_succ, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro i hi
        rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega), mul_zero]
      · intro i hi; exact ite_eq_right (by have := Finset.mem_range.mp hi; omega)
/-- Decomposition of `channelDerivInner` as a scalar pairing against `channelBasisPairing`. -/
theorem channelDerivInner_eq_sum_channelBasisPairing {M : Type*} [Fintype M]
    (A_deriv : ℕ → Matrix α α ℝ) (ctrl_w : M → ℕ → (α → ℝ)) (dc : M → ℕ → ℝ) (j : ℕ) (y : α → ℝ) :
    channelDerivInner A_deriv ctrl_w dc j y =
      ∑ m : M, ∑ r ∈ Finset.range j, dc m r * channelBasisPairing A_deriv ctrl_w j y m r := by
  induction j using Nat.strongRecOn generalizing y with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [channelDerivInner_succ]
      have hterm : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ((∑ m : M, dc m (j - i) * (ctrl_w m i ⬝ᵥ y)) +
            channelDerivInner A_deriv ctrl_w dc i ((A_deriv (j - i))ᵀ *ᵥ y)) =
          ∑ m : M, ∑ r ∈ Finset.range (j + 1), dc m r *
            ((if j - i = r then (j.choose i : ℝ) * (ctrl_w m i ⬝ᵥ y) else 0) +
              (j.choose i : ℝ) *
                channelBasisPairing A_deriv ctrl_w i ((A_deriv (j - i))ᵀ *ᵥ y) m r) := by
        intro i hi; have hij : i < j + 1 := Finset.mem_range.mp hi
        rw [ih i hij ((A_deriv (j - i))ᵀ *ᵥ y)]
        have hext : ∀ m : M,
            ∑ r ∈ Finset.range i, dc m r *
                channelBasisPairing A_deriv ctrl_w i ((A_deriv (j - i))ᵀ *ᵥ y) m r =
              ∑ r ∈ Finset.range (j + 1), dc m r *
                channelBasisPairing A_deriv ctrl_w i ((A_deriv (j - i))ᵀ *ᵥ y) m r := fun m ↦
          Finset.sum_subset (Finset.range_mono hij.le) fun r _ hrnot ↦ by
            rw [channelBasisPairing_eq_zero_of_le A_deriv ctrl_w
              (not_lt.mp (hrnot ∘ Finset.mem_range.mpr)), mul_zero]
        simp_rw [hext]; rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hbase : (j.choose i : ℝ) * (dc m (j - i) * (ctrl_w m i ⬝ᵥ y)) =
            ∑ r ∈ Finset.range (j + 1),
              dc m r * (if j - i = r then (j.choose i : ℝ) * (ctrl_w m i ⬝ᵥ y) else 0) := by
          rw [Finset.sum_eq_single (j - i) (fun r _ hr ↦ by rw [ite_eq_right hr.symm, mul_zero])
            (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))), ite_eq_left rfl]; ring
        rw [hbase, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, channelBasisPairing_succ]
private lemma weighted_sum_channelBasisPairing_Icc {M : Type*} [Fintype M] (s : ℕ) (wt : ℕ → ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) (ctrl_w : M → ℕ → (α → ℝ)) (dc : M → ℕ → ℝ) (lam : α → ℝ) :
    ∑ j ∈ Finset.Icc 1 s, wt j *
        (∑ m : M, ∑ r ∈ Finset.range j, dc m r * channelBasisPairing A_deriv ctrl_w j lam m r) =
      ∑ m : M, ∑ r ∈ Finset.range s, dc m r *
        (∑ j ∈ Finset.Icc 1 s, wt j * channelBasisPairing A_deriv ctrl_w j lam m r) := by
  have hext : ∀ j ∈ Finset.Icc 1 s,
      wt j * (∑ m : M, ∑ r ∈ Finset.range j,
          dc m r * channelBasisPairing A_deriv ctrl_w j lam m r) =
        ∑ m : M, ∑ r ∈ Finset.range s,
          dc m r * (wt j * channelBasisPairing A_deriv ctrl_w j lam m r) := by
    intro j hj; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_subset (Finset.range_mono (Finset.mem_Icc.mp hj).2) fun r _ hrnot ↦ by
      rw [channelBasisPairing_eq_zero_of_le A_deriv ctrl_w
        (not_lt.mp (hrnot ∘ Finset.mem_range.mpr)), mul_zero], Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm

section DecidableCarrier
variable [DecidableEq α]
/-- Recursive parameter-derivative jet operator `\partial D_{n,j} / \partial \theta_k`. -/
def derivMatrixParamDeriv (A_deriv dA_deriv : ℕ → Matrix α α ℝ) : ℕ → Matrix α α ℝ
  | 0 => 0
  | j + 1 => (Finset.range (j + 1)).attach.sum fun i ↦ (j.choose i.1 : ℝ) •
      (dA_deriv (j - i.1) * derivMatrix A_deriv i.1 +
        A_deriv (j - i.1) * derivMatrixParamDeriv A_deriv dA_deriv i.1)
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem derivMatrixParamDeriv_zero (A_deriv dA_deriv : ℕ → Matrix α α ℝ) :
    derivMatrixParamDeriv A_deriv dA_deriv 0 = 0 := by simp [derivMatrixParamDeriv]
@[simp, grind =] theorem derivMatrixParamDeriv_succ (A_deriv dA_deriv : ℕ → Matrix α α ℝ) (j : ℕ) :
    derivMatrixParamDeriv A_deriv dA_deriv (j + 1) = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) • (dA_deriv (j - i) * derivMatrix A_deriv i +
        A_deriv (j - i) * derivMatrixParamDeriv A_deriv dA_deriv i) := by
  conv_lhs => rw [derivMatrixParamDeriv]
  exact Finset.sum_attach (Finset.range (j + 1)) fun i ↦ (j.choose i : ℝ) •
    (dA_deriv (j - i) * derivMatrix A_deriv i +
      A_deriv (j - i) * derivMatrixParamDeriv A_deriv dA_deriv i)
/-- First-order parameter-derivative jet `derivMatrixParamDeriv A_deriv dA_deriv 1 = dA_deriv 0`. -/
theorem derivMatrixParamDeriv_one (A_deriv dA_deriv : ℕ → Matrix α α ℝ) :
    derivMatrixParamDeriv A_deriv dA_deriv 1 = dA_deriv 0 := by simp
@[simp] theorem derivMatrixParamDeriv_zero_right (A_deriv : ℕ → Matrix α α ℝ) (j : ℕ) :
    derivMatrixParamDeriv A_deriv 0 j = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [derivMatrixParamDeriv_succ]; exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Pi.zero_apply, zero_mul, zero_add, ih i (Finset.mem_range.mp hi), mul_zero, smul_zero]
/-- Exact scalar parameter differentiation of `s ↦ derivMatrix (A_fam s) j`. -/
theorem hasDerivAt_derivMatrix {A_fam : ℝ → ℕ → Matrix α α ℝ} {dA_deriv : ℕ → Matrix α α ℝ}
    {s₀ : ℝ} {j : ℕ} (hA : ∀ r < j, HasDerivAt (fun s ↦ A_fam s r) (dA_deriv r) s₀) :
    HasDerivAt (fun s ↦ derivMatrix (A_fam s) j)
      (derivMatrixParamDeriv (A_fam s₀) dA_deriv j) s₀ := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | j
    · rw [hasDerivAt_realMatrix_iff]; intro a b
      simpa only [derivMatrix_zero, derivMatrixParamDeriv_zero, Matrix.zero_apply] using
        hasDerivAt_const s₀ ((1 : Matrix α α ℝ) a b)
    · have hfun : (fun s ↦ derivMatrix (A_fam s) (j + 1)) = fun s ↦ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) • (A_fam s (j - i) * derivMatrix (A_fam s) i) :=
        funext fun s ↦ derivMatrix_succ (A_fam s) j
      rw [hfun, derivMatrixParamDeriv_succ]; refine hasDerivAt_realMatrix_sum _ fun i hi ↦ ?_
      have hij : i < j + 1 := Finset.mem_range.mp hi
      exact hasDerivAt_realMatrix_smul (j.choose i : ℝ)
        (hasDerivAt_realMatrix_mul (hA (j - i) (by omega))
          (ih i hij fun r hr ↦ hA r (by omega)))
/-- Parameter-derivative operator `\partial L_{n+1,q} / \partial \theta_k` of `hermiteLeftOp`. -/
def hermiteLeftOpParamDeriv (p q : ℕ) (Δt : ℝ) (A_deriv dA_deriv : ℕ → Matrix α α ℝ) :
    Matrix α α ℝ :=
  -∑ j ∈ Finset.Icc 1 q, ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) •
    derivMatrixParamDeriv A_deriv dA_deriv j
/-- Definitional expansion of `hermiteLeftOpParamDeriv`. -/
theorem hermiteLeftOpParamDeriv_def (p q : ℕ) (Δt : ℝ) (A_deriv dA_deriv : ℕ → Matrix α α ℝ) :
    hermiteLeftOpParamDeriv p q Δt A_deriv dA_deriv =
      -∑ j ∈ Finset.Icc 1 q, ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) •
        derivMatrixParamDeriv A_deriv dA_deriv j := by rfl
@[simp, grind =] theorem hermiteLeftOpParamDeriv_zero_right (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) : hermiteLeftOpParamDeriv p q Δt A_deriv 0 = 0 := by
  simp [hermiteLeftOpParamDeriv_def]
/-- Parameter-derivative operator `\partial R_{n,p} / \partial \theta_k` of `hermiteRightOp`. -/
def hermiteRightOpParamDeriv (p q : ℕ) (Δt : ℝ) (A_deriv dA_deriv : ℕ → Matrix α α ℝ) :
    Matrix α α ℝ :=
  ∑ j ∈ Finset.Icc 1 p,
    ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • derivMatrixParamDeriv A_deriv dA_deriv j
/-- Definitional expansion of `hermiteRightOpParamDeriv`. -/
theorem hermiteRightOpParamDeriv_def (p q : ℕ) (Δt : ℝ) (A_deriv dA_deriv : ℕ → Matrix α α ℝ) :
    hermiteRightOpParamDeriv p q Δt A_deriv dA_deriv = ∑ j ∈ Finset.Icc 1 p,
      ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • derivMatrixParamDeriv A_deriv dA_deriv j := by
  rfl
@[simp, grind =] theorem hermiteRightOpParamDeriv_zero_right (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) : hermiteRightOpParamDeriv p q Δt A_deriv 0 = 0 := by
  simp [hermiteRightOpParamDeriv_def]
/-- Exact differentiation of `s ↦ hermiteLeftOp p q Δt (A_fam s)` for `r < q`. -/
theorem hasDerivAt_hermiteLeftOp (p q : ℕ) (Δt : ℝ) {A_fam : ℝ → ℕ → Matrix α α ℝ}
    {dA_deriv : ℕ → Matrix α α ℝ} {s₀ : ℝ}
    (hA : ∀ r < q, HasDerivAt (fun s ↦ A_fam s r) (dA_deriv r) s₀) :
    HasDerivAt (fun s ↦ hermiteLeftOp p q Δt (A_fam s))
      (hermiteLeftOpParamDeriv p q Δt (A_fam s₀) dA_deriv) s₀ := by
  have hfun : (fun s ↦ hermiteLeftOp p q Δt (A_fam s)) = fun s ↦ -∑ j ∈ Finset.Icc 1 q,
      ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) • derivMatrix (A_fam s) j :=
    funext fun s ↦ hermiteLeftOp_def p q Δt (A_fam s)
  rw [hfun, hermiteLeftOpParamDeriv_def]
  exact hasDerivAt_realMatrix_neg (hasDerivAt_realMatrix_sum _ fun j hj ↦
    hasDerivAt_realMatrix_smul _
      (hasDerivAt_derivMatrix fun r hr ↦ hA r (lt_of_lt_of_le hr (Finset.mem_Icc.mp hj).2)))
/-- Exact differentiation of `s ↦ hermiteRightOp p q Δt (A_fam s)` for `r < p`. -/
theorem hasDerivAt_hermiteRightOp (p q : ℕ) (Δt : ℝ) {A_fam : ℝ → ℕ → Matrix α α ℝ}
    {dA_deriv : ℕ → Matrix α α ℝ} {s₀ : ℝ}
    (hA : ∀ r < p, HasDerivAt (fun s ↦ A_fam s r) (dA_deriv r) s₀) :
    HasDerivAt (fun s ↦ hermiteRightOp p q Δt (A_fam s))
      (hermiteRightOpParamDeriv p q Δt (A_fam s₀) dA_deriv) s₀ := by
  have hfun : (fun s ↦ hermiteRightOp p q Δt (A_fam s)) = fun s ↦ ∑ j ∈ Finset.Icc 1 p,
      ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • derivMatrix (A_fam s) j :=
    funext fun s ↦ hermiteRightOp_def p q Δt (A_fam s)
  rw [hfun, hermiteRightOpParamDeriv_def]
  exact hasDerivAt_realMatrix_sum _ fun j hj ↦ hasDerivAt_realMatrix_smul _
    (hasDerivAt_derivMatrix fun r hr ↦ hA r (lt_of_lt_of_le hr (Finset.mem_Icc.mp hj).2))
/-- Separated step-inner-product expansion retaining `\Delta t^j` powers. -/
theorem neg_add_hermiteOpParamDeriv_dotProduct (p q : ℕ) (Δt : ℝ)
    (A_curr dA_curr A_next dA_next : ℕ → Matrix α α ℝ) (w_curr w_next lam : α → ℝ) :
    -((hermiteLeftOpParamDeriv p q Δt A_next dA_next *ᵥ w_next +
        hermiteRightOpParamDeriv p q Δt A_curr dA_curr *ᵥ w_curr) ⬝ᵥ lam) =
      (∑ j ∈ Finset.Icc 1 q, ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) *
        ((derivMatrixParamDeriv A_next dA_next j *ᵥ w_next) ⬝ᵥ lam)) -
      ∑ j ∈ Finset.Icc 1 p, ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) *
        ((derivMatrixParamDeriv A_curr dA_curr j *ᵥ w_curr) ⬝ᵥ lam) := by
  rw [hermiteLeftOpParamDeriv_def, hermiteRightOpParamDeriv_def, Matrix.neg_mulVec,
    Matrix.sum_mulVec, Matrix.sum_mulVec, add_dotProduct, neg_dotProduct, sum_dotProduct,
    sum_dotProduct]
  simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]; ring
/-- Untransposed Leibniz inner-product recursion for `(derivMatrixParamDeriv _ _ (j + 1) *ᵥ w) ⬝ᵥ
lam`. -/
theorem derivMatrixParamDeriv_mulVec_dotProduct_untransposed
    (A_deriv dA_deriv : ℕ → Matrix α α ℝ) (w lam : α → ℝ) (j : ℕ) :
    (derivMatrixParamDeriv A_deriv dA_deriv (j + 1) *ᵥ w) ⬝ᵥ lam =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (((dA_deriv (j - i) *ᵥ (derivMatrix A_deriv i *ᵥ w)) ⬝ᵥ lam) +
          ((A_deriv (j - i) *ᵥ (derivMatrixParamDeriv A_deriv dA_deriv i *ᵥ w)) ⬝ᵥ lam)) := by
  rw [derivMatrixParamDeriv_succ, Matrix.sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    smul_dotProduct, add_dotProduct, smul_eq_mul]
/-- Transposed Leibniz inner-product recursion shifting `A_n^{(j - i)}` onto `lam`. -/
theorem derivMatrixParamDeriv_mulVec_dotProduct (A_deriv dA_deriv : ℕ → Matrix α α ℝ)
    (w lam : α → ℝ) (j : ℕ) :
    (derivMatrixParamDeriv A_deriv dA_deriv (j + 1) *ᵥ w) ⬝ᵥ lam =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (((dA_deriv (j - i) *ᵥ (derivMatrix A_deriv i *ᵥ w)) ⬝ᵥ lam) +
          ((derivMatrixParamDeriv A_deriv dA_deriv i *ᵥ w) ⬝ᵥ ((A_deriv (j - i))ᵀ *ᵥ lam))) := by
  rw [derivMatrixParamDeriv_mulVec_dotProduct_untransposed]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec (A_deriv (j - i))]
/-- Exact agreement of `\langle (\partial D_{n,j}) w, y \rangle` with `channelDerivInner`. -/
theorem derivMatrixParamDeriv_dotProduct_eq_channelDerivInner {M : Type*} [Fintype M]
    (A_deriv : ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (dc : M → ℕ → ℝ)
    (w y : α → ℝ) (j : ℕ) :
    (derivMatrixParamDeriv A_deriv (fun r ↦ ∑ m : M, dc m r • A_ctrl m) j *ᵥ w) ⬝ᵥ y =
      channelDerivInner A_deriv (fun m i ↦ A_ctrl m *ᵥ (derivMatrix A_deriv i *ᵥ w)) dc j y := by
  induction j using Nat.strongRecOn generalizing y with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [derivMatrixParamDeriv_mulVec_dotProduct, channelDerivInner_succ]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [sum_smul_mulVec_dotProduct_left, ih i (Finset.mem_range.mp hi)]
/-- Exact parameter-count-independent representation of `\langle (\partial D_{n,j}) w, y \rangle`
via `channelBasisPairing`. -/
theorem derivMatrixParamDeriv_dotProduct_eq_sum_channelBasisPairing {M : Type*} [Fintype M]
    (A_deriv : ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (dc : M → ℕ → ℝ)
    (w y : α → ℝ) (j : ℕ) :
    (derivMatrixParamDeriv A_deriv (fun r ↦ ∑ m : M, dc m r • A_ctrl m) j *ᵥ w) ⬝ᵥ y =
      ∑ m : M, ∑ r ∈ Finset.range j, dc m r *
        channelBasisPairing A_deriv
          (fun m i ↦ A_ctrl m *ᵥ (derivMatrix A_deriv i *ᵥ w)) j y m r := by
  rw [derivMatrixParamDeriv_dotProduct_eq_channelDerivInner,
    channelDerivInner_eq_sum_channelBasisPairing]
/-- Parameter-independent scalar coefficient pair `(coeff_curr, coeff_next)` for the single-step
gradient accumulation term. -/
def efficientStepGradCoeff {M : Type*} (p q : ℕ) (Δt : ℝ) (A_curr A_next : ℕ → Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (w_curr w_next lam : α → ℝ) : (M → ℕ → ℝ) × (M → ℕ → ℝ) :=
  (fun m r ↦ -∑ j ∈ Finset.Icc 1 p, ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) *
      channelBasisPairing A_curr (fun m' i ↦ A_ctrl m' *ᵥ (derivMatrix A_curr i *ᵥ w_curr))
        j lam m r,
    fun m r ↦ ∑ j ∈ Finset.Icc 1 q,
      ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) *
        channelBasisPairing A_next (fun m' i ↦ A_ctrl m' *ᵥ (derivMatrix A_next i *ᵥ w_next))
          j lam m r)
/-- Definitional expansion of `efficientStepGradCoeff`. -/
theorem efficientStepGradCoeff_def {M : Type*} (p q : ℕ) (Δt : ℝ)
    (A_curr A_next : ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (w_curr w_next lam : α → ℝ) :
    efficientStepGradCoeff p q Δt A_curr A_next A_ctrl w_curr w_next lam =
      (fun m r ↦ -∑ j ∈ Finset.Icc 1 p, ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) *
          channelBasisPairing A_curr (fun m' i ↦ A_ctrl m' *ᵥ (derivMatrix A_curr i *ᵥ w_curr))
            j lam m r,
        fun m r ↦ ∑ j ∈ Finset.Icc 1 q,
          ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) *
            channelBasisPairing A_next (fun m' i ↦ A_ctrl m' *ᵥ (derivMatrix A_next i *ᵥ w_next))
              j lam m r) := by rfl
/-- Exact reduction of `-\langle (\partial L_{n+1,q}) w_{n+1} + (\partial R_{n,p}) w_n,
\lambda_{n+1} \rangle` to scalar contractions with `efficientStepGradCoeff`. -/
theorem neg_add_hermiteOpParamDeriv_eq_efficientStepGradCoeff {M : Type*} [Fintype M]
    (p q : ℕ) (Δt : ℝ) (A_curr A_next : ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (dc_curr dc_next : M → ℕ → ℝ) (w_curr w_next lam : α → ℝ) :
    let coeff := efficientStepGradCoeff p q Δt A_curr A_next A_ctrl w_curr w_next lam;
    -((hermiteLeftOpParamDeriv p q Δt A_next (fun r ↦ ∑ m : M, dc_next m r • A_ctrl m) *ᵥ w_next +
        hermiteRightOpParamDeriv p q Δt A_curr (fun r ↦ ∑ m : M, dc_curr m r • A_ctrl m) *ᵥ
          w_curr) ⬝ᵥ lam) =
      (∑ m : M, ∑ r ∈ Finset.range p, dc_curr m r * coeff.1 m r) +
      (∑ m : M, ∑ r ∈ Finset.range q, dc_next m r * coeff.2 m r) := by
  intro coeff; rw [neg_add_hermiteOpParamDeriv_dotProduct]
  simp_rw [derivMatrixParamDeriv_dotProduct_eq_sum_channelBasisPairing]
  rw [weighted_sum_channelBasisPairing_Icc q, weighted_sum_channelBasisPairing_Icc p,
    sub_eq_add_neg, add_comm]
  congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by dsimp [coeff, efficientStepGradCoeff]; ring
/-- End-to-end exact parameter derivative of the single-step discrete Lagrangian inner product for
`controlPulseAnsatzJet` via the `P`-independent table `efficientStepGradCoeff`. -/
theorem hasDerivAt_step_lagrangian_controlPulseAnsatzJet {M P : Type*} [Fintype M] [Fintype P]
    [DecidableEq P] (p q : ℕ) (Δt t_curr t_next : ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (w_curr w_next lam : α → ℝ)
    (k : P) :
    let coeff := efficientStepGradCoeff p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t_curr θ)
      (controlPulseAnsatzJet A_d A_ctrl ϕ t_next θ) A_ctrl w_curr w_next lam;
    HasDerivAt
      (fun s : ℝ ↦ -((hermiteLeftOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ t_next (Function.update θ k s)) *ᵥ w_next +
        hermiteRightOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ t_curr (Function.update θ k s)) *ᵥ w_curr) ⬝ᵥ lam))
      ((∑ m : M, ∑ r ∈ Finset.range p, iteratedDeriv r (ϕ m k) t_curr * coeff.1 m r) +
        (∑ m : M, ∑ r ∈ Finset.range q, iteratedDeriv r (ϕ m k) t_next * coeff.2 m r))
      (θ k) := by
  intro coeff
  have hL := hasDerivAt_hermiteLeftOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t_next (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t_next θ k r
  have hR := hasDerivAt_hermiteRightOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t_curr (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t_curr θ k r
  rw [Function.update_eq_self k θ] at hL hR
  have hdot := hasDerivAt_neg_mulVec_add_dotProduct hL hR w_curr w_next lam
  rwa [neg_add_hermiteOpParamDeriv_eq_efficientStepGradCoeff] at hdot
/-- End-to-end exact parameter derivative of the single-step discrete Lagrangian inner product for
`controlPulseAnsatzJetWithin` on `I` via `efficientStepGradCoeff`. -/
theorem hasDerivAt_step_lagrangian_controlPulseAnsatzJetWithin {M P : Type*} [Fintype M]
    [Fintype P] [DecidableEq P] (I : Set ℝ) (p q : ℕ) (Δt t_curr t_next : ℝ)
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ)
    (w_curr w_next lam : α → ℝ) (k : P) :
    let coeff := efficientStepGradCoeff p q Δt
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_curr θ)
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_next θ) A_ctrl w_curr w_next lam;
    HasDerivAt
      (fun s : ℝ ↦ -((hermiteLeftOp p q Δt
          (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_next (Function.update θ k s)) *ᵥ w_next +
        hermiteRightOp p q Δt
          (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_curr (Function.update θ k s)) *ᵥ
            w_curr) ⬝ᵥ lam))
      ((∑ m : M, ∑ r ∈ Finset.range p, iteratedDerivWithin r (ϕ m k) I t_curr * coeff.1 m r) +
        (∑ m : M, ∑ r ∈ Finset.range q, iteratedDerivWithin r (ϕ m k) I t_next * coeff.2 m r))
      (θ k) := by
  intro coeff
  have hL := hasDerivAt_hermiteLeftOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_next (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_next θ k r
  have hR := hasDerivAt_hermiteRightOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_curr (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t_curr θ k r
  rw [Function.update_eq_self k θ] at hL hR
  have hdot := hasDerivAt_neg_mulVec_add_dotProduct hL hR w_curr w_next lam
  rwa [neg_add_hermiteOpParamDeriv_eq_efficientStepGradCoeff] at hdot
end DecidableCarrier
end FintypeCarrier
end EfficientGradientAccumulation

/-! ### 4. Adjoint transpose recursion, unshifted-index counterexample, and matvec sharpness -/
section AdjointTransposeAndComplexity
section TransposeRecurrence
variable {α : Type*} [Fintype α]
/-- Repaired recursive evaluation of `(j!)⁻¹ • ((D_{n,j})ᵀ *ᵥ x)` for the adjoint evolution. -/
def scaledDerivMatrixTranspose (A_deriv : ℕ → Matrix α α ℝ) : ℕ → (α → ℝ) → (α → ℝ)
  | 0, x => x
  | j + 1, x => ((j + 1 : ℝ)⁻¹) • (Finset.range (j + 1)).attach.sum fun i ↦
      scaledDerivMatrixTranspose A_deriv i.1
        ((((j - i.1)! : ℝ)⁻¹) • ((A_deriv (j - i.1))ᵀ *ᵥ x))
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem scaledDerivMatrixTranspose_zero (A_deriv : ℕ → Matrix α α ℝ)
    (x : α → ℝ) : scaledDerivMatrixTranspose A_deriv 0 x = x := by simp [scaledDerivMatrixTranspose]
@[simp, grind =] theorem scaledDerivMatrixTranspose_succ (A_deriv : ℕ → Matrix α α ℝ) (j : ℕ)
    (x : α → ℝ) : scaledDerivMatrixTranspose A_deriv (j + 1) x =
      ((j + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (j + 1),
        scaledDerivMatrixTranspose A_deriv i ((((j - i)! : ℝ)⁻¹) • ((A_deriv (j - i))ᵀ *ᵥ x)) := by
  conv_lhs => rw [scaledDerivMatrixTranspose]
  congr 1
  exact Finset.sum_attach (Finset.range (j + 1)) fun i ↦
    scaledDerivMatrixTranspose A_deriv i ((((j - i)! : ℝ)⁻¹) • ((A_deriv (j - i))ᵀ *ᵥ x))
/-- Unshifted `j = 1` (`i = 0`) evaluation `(A_n^{(1)})ᵀ *ᵥ x` from literal `j - i` indexing. -/
def alg4UnshiftedStepOne (A_deriv : ℕ → Matrix α α ℝ) (x : α → ℝ) : α → ℝ := (A_deriv 1)ᵀ *ᵥ x
/-- Definitional expansion of `alg4UnshiftedStepOne`. -/
theorem alg4UnshiftedStepOne_def (A_deriv : ℕ → Matrix α α ℝ) (x : α → ℝ) :
    alg4UnshiftedStepOne A_deriv x = (A_deriv 1)ᵀ *ᵥ x := by rfl
@[simp, grind =] theorem alg4UnshiftedStepOne_constMatrixDeriv (A_d : Matrix α α ℝ) (x : α → ℝ) :
    alg4UnshiftedStepOne (constMatrixDeriv A_d) x = 0 := by simp [alg4UnshiftedStepOne_def]

section DecidableEq
variable [DecidableEq α]
/-- Exact identification `scaledDerivMatrixTranspose A_deriv j x = (j!)⁻¹ • ((D_{n,j})ᵀ *ᵥ x)`. -/
theorem scaledDerivMatrixTranspose_eq (A_deriv : ℕ → Matrix α α ℝ) (j : ℕ) (x : α → ℝ) :
    scaledDerivMatrixTranspose A_deriv j x = ((j ! : ℝ)⁻¹) • ((derivMatrix A_deriv j)ᵀ *ᵥ x) := by
  induction j using Nat.strongRecOn generalizing x with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [scaledDerivMatrixTranspose_succ, derivMatrix_transpose_succ, Matrix.sum_mulVec,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i (by omega), Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
        smul_smul, smul_smul, smul_smul]; congr 1
      have hch : (j.choose i : ℝ) * (i ! : ℝ) * ((j - i)! : ℝ) = (j ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
      have hne : ∀ k : ℕ, (k ! : ℝ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hj1 : ((j + 1 : ℝ)) ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast; field_simp [hne i, hne (j - i), hj1, hne j]; linarith
/-- Top-level adjoint linear combination reproducing `-((L_{n,q})ᵀ *ᵥ lam)`. -/
theorem sum_alg4_left_eq_neg_hermiteLeftOp_transpose (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) (lam : α → ℝ) :
    ∑ j ∈ Finset.Icc 1 q, ((-1 : ℝ) ^ j * hermiteCoeff q p j * Δt ^ j) •
        scaledDerivMatrixTranspose A_deriv j lam = -((hermiteLeftOp p q Δt A_deriv)ᵀ *ᵥ lam) := by
  rw [hermiteLeftOp_transpose, Matrix.neg_mulVec, neg_neg, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledDerivMatrixTranspose_eq, Matrix.smul_mulVec, smul_smul]; congr 1
  rw [div_eq_mul_inv]; ring
/-- Top-level adjoint linear combination reproducing `(R_{n,p})ᵀ *ᵥ lam`. -/
theorem sum_alg4_right_eq_hermiteRightOp_transpose (p q : ℕ) (Δt : ℝ) (A_deriv : ℕ → Matrix α α ℝ)
    (lam : α → ℝ) :
    ∑ j ∈ Finset.Icc 1 p, (hermiteCoeff p q j * Δt ^ j) •
        scaledDerivMatrixTranspose A_deriv j lam = (hermiteRightOp p q Δt A_deriv)ᵀ *ᵥ lam := by
  rw [hermiteRightOp_transpose, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledDerivMatrixTranspose_eq, Matrix.smul_mulVec, smul_smul]; congr 1
  rw [div_eq_mul_inv]; ring
/-- For constant `A_d` with `A_dᵀ *ᵥ x ≠ 0`, `alg4UnshiftedStepOne` differs from `(D_{n,1})ᵀ x`. -/
theorem alg4UnshiftedStepOne_ne_of_transpose_mulVec_ne_zero {A_d : Matrix α α ℝ} {x : α → ℝ}
    (hx : A_dᵀ *ᵥ x ≠ 0) :
    alg4UnshiftedStepOne (constMatrixDeriv A_d) x ≠
      ((1 ! : ℝ)⁻¹) • ((derivMatrix (constMatrixDeriv A_d) 1)ᵀ *ᵥ x) := by
  rw [alg4UnshiftedStepOne_constMatrixDeriv, derivMatrix_one, constMatrixDeriv_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  exact hx.symm
end DecidableEq
end TransposeRecurrence
/-- Concrete counterexample on the real-valued Schrödinger generator of the benchmark Rabi
oscillator (`rabiHamiltonian rabiBenchmarkOmega`). -/
theorem exists_rabi_alg4UnshiftedStepOne_ne :
    let A_rabi := constMatrixDeriv (realSchrodingerMatrix (rabiHamiltonian rabiBenchmarkOmega))
    ∃ x : Fin 2 ⊕ Fin 2 → ℝ,
      alg4UnshiftedStepOne A_rabi x ≠ ((1 ! : ℝ)⁻¹) • ((derivMatrix A_rabi 1)ᵀ *ᵥ x) := by
  intro A_rabi
  refine ⟨complexToRealVec (Fin 2) ![1, 0], alg4UnshiftedStepOne_ne_of_transpose_mulVec_ne_zero ?_⟩
  intro hzero
  rw [(realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (rabiHamiltonian_isHermitian _),
    Matrix.neg_mulVec, realSchrodingerMatrix_mulVec] at hzero
  have hcoord := congr_fun hzero (Sum.inl 1)
  simp only [Pi.neg_apply, Pi.zero_apply, complexToRealVec_apply_inl, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rabiHamiltonian_apply_one_zero, rabiHamiltonian_apply_one_one, mul_one, mul_zero, add_zero,
    smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.star_def, Complex.conj_re,
    Complex.neg_im, Complex.I_im, Complex.conj_im] at hcoord
  exact rabiBenchmarkOmega_im_ne_zero (by linarith)
/-- Recursive matrix-vector multiplication count `\mathrm{cost}[(D_{n,j})^T]`. -/
def adjointStepMatvecCost : ℕ → ℕ
  | 0 => 0
  | j + 1 => 1 + (Finset.range (j + 1)).attach.sum fun i ↦ adjointStepMatvecCost i.1
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem adjointStepMatvecCost_zero : adjointStepMatvecCost 0 = 0 := by
  simp [adjointStepMatvecCost]
@[simp, grind =] theorem adjointStepMatvecCost_succ (j : ℕ) :
    adjointStepMatvecCost (j + 1) = 1 + ∑ i ∈ Finset.range (j + 1), adjointStepMatvecCost i := by
  conv_lhs => rw [adjointStepMatvecCost]
  congr 1; exact Finset.sum_attach (Finset.range (j + 1)) adjointStepMatvecCost
/-- Exponential single-term adjoint matvec count `\mathrm{cost}[(D_{n,j+1})^T] = 2^j`. -/
theorem adjointStepMatvecCost_succ_eq_two_pow (j : ℕ) :
    adjointStepMatvecCost (j + 1) = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [adjointStepMatvecCost_succ, Finset.sum_range_succ, ← add_assoc,
      ← adjointStepMatvecCost_succ, ih, pow_succ]; omega
/-- Total adjoint matvec count `\sum_{j=1}^q \mathrm{cost}[(D_{n,j})^T] = 2^q - 1`. -/
theorem sum_adjointStepMatvecCost_Icc (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, adjointStepMatvecCost j = 2 ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hpow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    rw [hsplit, Finset.sum_insert (by simp), adjointStepMatvecCost_succ_eq_two_pow, ih, pow_succ]
    omega
/-- Sharpness of the `3×` adjoint-to-forward matvec bound: `2^q - 1 ≤ 3 * (q * (q + 1) / 2) ↔
q ≤ 6` (symmetric method order `2q ≤ 12`, with exact equality `63 = 63` at `q = 6`). -/
theorem two_pow_sub_one_le_three_mul_forward_iff (q : ℕ) :
    2 ^ q - 1 ≤ 3 * (q * (q + 1) / 2) ↔ q ≤ 6 := by
  refine ⟨fun hle ↦ ?_, fun hq ↦ by interval_cases q <;> decide⟩
  by_contra hgt
  have hstrict : ∀ m : ℕ, 7 ≤ m → 3 * (m * (m + 1)) + 2 < 2 * 2 ^ m := fun m hm ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk := ih (by omega); rw [show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ]; nlinarith
  have h1 := hstrict q (by omega)
  have h2 := Nat.mul_div_le (q * (q + 1)) 2
  have h3 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  omega
/-- Sum-form sharpness `\sum_{j=1}^q \mathrm{cost}[(D_{n,j})^T] ≤ 3 \sum_{j=1}^q j ↔ q ≤ 6`. -/
theorem sum_adjointStepMatvecCost_le_three_mul_forward_iff (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, adjointStepMatvecCost j ≤ 3 * ∑ j ∈ Finset.Icc 1 q, j ↔ q ≤ 6 := by
  rw [sum_adjointStepMatvecCost_Icc, sum_matvec_count_Icc,
    two_pow_sub_one_le_three_mul_forward_iff]
end AdjointTransposeAndComplexity

end Papers.arxiv_2505_09857
