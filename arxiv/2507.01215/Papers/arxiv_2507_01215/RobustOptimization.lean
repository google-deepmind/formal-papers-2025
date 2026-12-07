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

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2507_01215.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Robust Quantum Gate Optimization and Single-Qubit Spin-Bath Analysis

Bath-aware and bath-agnostic interaction-picture robustness measures, single-stage and two-stage
constrained gate synthesis formulations, and the single-qubit Pauli control system coupled via `σ_z`
to multi-qubit commuting and non-commuting spin baths under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2507.01215v2` (`final.tex`), Sections 6–7: `\label{eq:Jrbst
set}`–`\label{eq:intrinsic unc}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_01215

open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

/-- Real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealRobustOpt {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Matrix continuity, Kronecker operator norms, and time-average factorization -/

private theorem continuousOn_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    exact (show (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha) ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem intervalIntegrable_sum_aux {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b :=
  (show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext; simp) ▸ IntervalIntegrable.sum s hf
private theorem intervalIntegral_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {a b : ℝ} {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun x : ℝ ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hi, intervalIntegral.integral_add
      (hf i (Finset.mem_insert_self i s)) (intervalIntegrable_sum_aux s hs),
      Finset.sum_insert hi, ih hs]
private theorem continuousOn_matrix_iff {m n : Type*} {s : Set ℝ} {M : ℝ → Matrix m n ℂ} :
    ContinuousOn M s ↔ ∀ i j, ContinuousOn (fun t ↦ M t i j) s :=
  continuousOn_pi.trans (forall_congr' fun _ ↦ continuousOn_pi)
private theorem continuousOn_conj_mul {n : Type*} [Fintype n] {s : Set ℝ}
    {U H : ℝ → Matrix n n ℂ} (hU : ContinuousOn U s) (hH : ContinuousOn H s) :
    ContinuousOn (fun t ↦ (U t)ᴴ * H t * U t) s := by
  rw [continuousOn_matrix_iff] at hU hH ⊢; intro i j
  exact (show (fun t ↦ ((U t)ᴴ * H t * U t) i j) =
      fun t ↦ ∑ k : n, (∑ l : n, star (U t l i) * H t l k) * U t k j from
    funext fun _ ↦ by simp [Matrix.mul_apply]) ▸ continuousOn_sum_aux Finset.univ fun k _ ↦
      (continuousOn_sum_aux Finset.univ fun l _ ↦
        (continuous_star.comp_continuousOn (hU l i)).mul (hH l k)).mul (hU k j)
private theorem continuousOn_interactionSysOp {nS : Type*} [Fintype nS] {s : Set ℝ}
    {U_S : ℝ → Matrix nS nS ℂ} (hU_S : ContinuousOn U_S s) (S_0 : Matrix nS nS ℂ) :
    ContinuousOn (interactionSysOp U_S S_0) s :=
  (show interactionSysOp U_S S_0 = fun t ↦ (U_S t)ᴴ * S_0 * U_S t by ext; simp) ▸
    continuousOn_conj_mul hU_S continuousOn_const
private theorem continuousOn_interactionBathOp {nB : Type*} [Fintype nB] {s : Set ℝ}
    {U_B : ℝ → Matrix nB nB ℂ} (hU_B : ContinuousOn U_B s) (B_0 : Matrix nB nB ℂ) :
    ContinuousOn (interactionBathOp U_B B_0) s :=
  (show interactionBathOp U_B B_0 = fun t ↦ (U_B t)ᴴ * B_0 * U_B t by ext; simp) ▸
    continuousOn_conj_mul hU_B continuousOn_const
private theorem continuousOn_kronecker {m n : Type*} {s : Set ℝ} {A : ℝ → Matrix m m ℂ}
    {B : ℝ → Matrix n n ℂ} (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun t ↦ A t ⊗ₖ B t) s := by
  rw [continuousOn_matrix_iff] at hA hB ⊢; exact fun ⟨i, k⟩ ⟨j, l⟩ ↦ (hA i j).mul (hB k l)
/-- Time averaging commutes with taking the Kronecker product with a constant right factor. -/
theorem timeAvg_kronecker_const {nS nB : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS]
    [DecidableEq nB] (T : ℝ) {A : ℝ → Matrix nS nS ℂ} (hA : ContinuousOn A (uIcc 0 T))
    (B_0 : Matrix nB nB ℂ) : timeAvg T (fun t ↦ A t ⊗ₖ B_0) = timeAvg T A ⊗ₖ B_0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [timeAvg_matrix_apply T (continuousOn_kronecker hA continuousOn_const) (i, k) (j, l),
    Matrix.kroneckerMap_apply, timeAvg_matrix_apply T hA i j]
  simp only [kroneckerMap_apply, intervalIntegral.integral_mul_const, real_smul]; ring
/-- The `ℓ²` operator norm of `1 ⊗ₖ B` over a nonempty index type `m` equals `‖B‖`. -/
theorem l2_opNorm_one_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty m] (B : Matrix n n ℂ) : ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ = ‖B‖ := by
  refine le_antisymm ((l2_opNorm_kronecker_le (1 : Matrix m m ℂ) B).trans
    (by nlinarith [Matrix.l2_opNorm_one_le (n := m) (𝕜 := ℂ), norm_nonneg B])) ?_
  obtain ⟨i₀⟩ := ‹Nonempty m›; rw [l2_opNorm_def B]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((1 : Matrix m m ℂ) ⊗ₖ B)) fun v ↦ ?_
  let x : EuclideanSpace ℂ (m × n) :=
    WithLp.toLp 2 fun p : m × n ↦ if p.1 = i₀ then v.ofLp p.2 else 0
  have hx : ‖x‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg v)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [x, hi]) (by simp)]
    simp [x]
  have hvec : ∀ (i : m) (k : n),
      (((1 : Matrix m m ℂ) ⊗ₖ B) *ᵥ x.ofLp) (i, k) = if i = i₀ then (B *ᵥ v.ofLp) k else 0 :=
    fun i k ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, x]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi'.symm])
        (by simp)]; by_cases hi : i = i₀ <;> simp [hi]
  set Tv := ((toEuclideanLin (𝕜 := ℂ) (m := n) (n := n)).trans LinearMap.toContinuousLinearMap B) v
  have hTv : Tv.ofLp = B *ᵥ v.ofLp := rfl
  have hnorm : ‖Tv‖ =
      ‖(WithLp.toLp 2 (((1 : Matrix m m ℂ) ⊗ₖ B) *ᵥ x.ofLp) : EuclideanSpace ℂ (m × n))‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; symm
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ Finset.sum_eq_zero (M := ℝ) fun k _ ↦ by simp [hvec, hi]) (by simp)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [hvec, hTv]
  rw [hnorm, ← hx]; exact Matrix.l2_opNorm_mulVec ((1 : Matrix m m ℂ) ⊗ₖ B) x
private theorem l2_opNorm_unitary_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty m] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (B : Matrix n n ℂ) : ‖U ⊗ₖ B‖ = ‖B‖ := by
  rw [show U ⊗ₖ B = (U ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) by
    rw [← mul_kronecker_mul, mul_one, one_mul],
    l2_opNorm_unitary_mul (kronecker_mem_unitaryGroup hU (Submonoid.one_mem _)),
    l2_opNorm_one_kronecker]

/-! ### 2. Robustness measures and optimization formulations -/

section RobustOptimizationFormulations
private theorem le_fold_max_univ {α : Type*} [Fintype α] (f : α → ℝ) (a : α) :
    f a ≤ Finset.univ.fold max 0 f :=
  (Finset.le_fold_max (f a)).mpr (Or.inr ⟨a, Finset.mem_univ a, le_rfl⟩)
variable {nS nB α : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS] [DecidableEq nB] [Fintype α]
/-- Bath-aware interaction-picture robustness measure `J_rbst`. -/
def bathAwareRobustnessMeasure (T : ℝ) (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (U_B : ℝ → Matrix nB nB ℂ) (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) : ℝ :=
  max ‖timeAvg T (interactionCoherentHam U_S H_Scoh)‖ (Finset.univ.fold max 0 fun a ↦
    ‖timeAvg T (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t)‖)
theorem bathAwareRobustnessMeasure_def (T : ℝ) (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (U_B : ℝ → Matrix nB nB ℂ) (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) :
    bathAwareRobustnessMeasure T U_S H_Scoh U_B S B =
      max ‖timeAvg T (interactionCoherentHam U_S H_Scoh)‖ (Finset.univ.fold max 0 fun a ↦
        ‖timeAvg T (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t)‖) := by
  rfl
/-- The bath-aware interaction-picture robustness measure is nonnegative. -/
theorem bathAwareRobustnessMeasure_nonneg (T : ℝ) (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (U_B : ℝ → Matrix nB nB ℂ) (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) :
    0 ≤ bathAwareRobustnessMeasure T U_S H_Scoh U_B S B := (norm_nonneg _).trans (le_max_left _ _)
/-- Bath-agnostic interaction-picture robustness measure `J_rbst` requiring no bath model. -/
def bathAgnosticRobustnessMeasure (T : ℝ) (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (S : α → Matrix nS nS ℂ) : ℝ :=
  max ‖timeAvg T (interactionCoherentHam U_S H_Scoh)‖
    (Finset.univ.fold max 0 fun a ↦ ‖timeAvg T (interactionSysOp U_S (S a))‖)
theorem bathAgnosticRobustnessMeasure_def (T : ℝ) (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (S : α → Matrix nS nS ℂ) : bathAgnosticRobustnessMeasure T U_S H_Scoh S =
      max ‖timeAvg T (interactionCoherentHam U_S H_Scoh)‖
        (Finset.univ.fold max 0 fun a ↦ ‖timeAvg T (interactionSysOp U_S (S a))‖) := by rfl
/-- The bath-agnostic interaction-picture robustness measure is nonnegative. -/
theorem bathAgnosticRobustnessMeasure_nonneg (T : ℝ) (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (S : α → Matrix nS nS ℂ) : 0 ≤ bathAgnosticRobustnessMeasure T U_S H_Scoh S :=
  (norm_nonneg _).trans (le_max_left _ _)
/-- Triangle-inequality bound on the time-averaged interaction uncertainty Hamiltonian norm. -/
theorem norm_timeAvg_interactionUncertaintyHam_le (T : ℝ) {U_S H_Scoh : ℝ → Matrix nS nS ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} (hU_S : ContinuousOn U_S (uIcc 0 T))
    (hH_Scoh : ContinuousOn H_Scoh (uIcc 0 T)) (hU_B : ContinuousOn U_B (uIcc 0 T))
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) :
    ‖timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B)‖ ≤
      (1 + (Fintype.card α : ℝ)) * bathAwareRobustnessMeasure T U_S H_Scoh U_B S B := by
  let Hc := interactionCoherentHam U_S H_Scoh
  let term (a : α) (t : ℝ) := interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t
  have hcoh : ContinuousOn Hc (uIcc 0 T) :=
    (show Hc = fun t ↦ (U_S t)ᴴ * H_Scoh t * U_S t by ext; simp [Hc]) ▸
      continuousOn_conj_mul hU_S hH_Scoh
  have hterm : ∀ a : α, ContinuousOn (term a) (uIcc 0 T) := fun a ↦
    continuousOn_kronecker (continuousOn_interactionSysOp hU_S (S a))
      (continuousOn_interactionBathOp hU_B (B a))
  have hsum : ContinuousOn (interactionCouplingHam U_S U_B S B) (uIcc 0 T) :=
    (show interactionCouplingHam U_S U_B S B = fun t ↦ ∑ a : α, term a t by ext; simp [term]) ▸
      continuousOn_sum_aux Finset.univ fun a _ ↦ hterm a
  have hsplit : timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B) =
      timeAvg T Hc ⊗ₖ (1 : Matrix nB nB ℂ) + ∑ a : α, timeAvg T (term a) := by
    rw [← timeAvg_kronecker_const T hcoh (1 : Matrix nB nB ℂ)]
    simp only [timeAvg_def, interactionUncertaintyHam_apply, Hc]
    rw [intervalIntegral.integral_add
      (continuousOn_kronecker hcoh continuousOn_const).intervalIntegrable hsum.intervalIntegrable,
      smul_add]; congr 1; simp only [interactionCouplingHam_apply]
    rw [intervalIntegral_sum_aux Finset.univ (fun a _ ↦ (hterm a).intervalIntegrable),
      Finset.smul_sum]
  have hnorm_coh : ‖timeAvg T Hc ⊗ₖ (1 : Matrix nB nB ℂ)‖ ≤
      bathAwareRobustnessMeasure T U_S H_Scoh U_B S B :=
    (l2_opNorm_kronecker_le _ _).trans ((mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le
      (norm_nonneg _)).trans (by rw [mul_one]; exact le_max_left _ _))
  rw [hsplit]; exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans <|
    (add_le_add hnorm_coh (Finset.sum_le_sum fun a _ ↦
      (show _ ≤ bathAwareRobustnessMeasure T U_S H_Scoh U_B S B from
        (le_fold_max_univ (fun x ↦ ‖timeAvg T (term x)‖) a).trans (le_max_right _ _)))).trans
      (by simp [add_mul])
/-- Bound on the time-averaged coupling norm when the interaction bath operator is constant. -/
theorem norm_timeAvg_coupling_le_of_const_bath (T : ℝ) {U_S : ℝ → Matrix nS nS ℂ}
    (hU_S : ContinuousOn U_S (uIcc 0 T)) {U_B : ℝ → Matrix nB nB ℂ}
    (S_a : Matrix nS nS ℂ) (B_a : Matrix nB nB ℂ)
    (hB_const : ∀ t ∈ uIcc 0 T, interactionBathOp U_B B_a t = B_a) :
    ‖timeAvg T (fun t ↦ interactionSysOp U_S S_a t ⊗ₖ interactionBathOp U_B B_a t)‖ ≤
      ‖timeAvg T (interactionSysOp U_S S_a)‖ * ‖B_a‖ := by
  have heq : timeAvg T (fun t ↦ interactionSysOp U_S S_a t ⊗ₖ interactionBathOp U_B B_a t) =
      timeAvg T (fun t ↦ interactionSysOp U_S S_a t ⊗ₖ B_a) := by
    simp only [timeAvg_def]
    exact congr_arg (T⁻¹ • ·) (intervalIntegral.integral_congr fun t ht ↦ by rw [hB_const t ht])
  rw [heq, timeAvg_kronecker_const T (continuousOn_interactionSysOp hU_S S_a) B_a]
  exact l2_opNorm_kronecker_le _ _
/-- Constant interaction bath operators bound the bath-aware measure by the bath-agnostic one. -/
theorem bathAwareRobustnessMeasure_le_of_const_bath (T : ℝ) {U_S H_Scoh : ℝ → Matrix nS nS ℂ}
    (hU_S : ContinuousOn U_S (uIcc 0 T)) {U_B : ℝ → Matrix nB nB ℂ}
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ)
    (hB_const : ∀ a : α, ∀ t ∈ uIcc 0 T, interactionBathOp U_B (B a) t = B a) :
    bathAwareRobustnessMeasure T U_S H_Scoh U_B S B ≤
      max 1 (Finset.univ.fold max 0 fun a ↦ ‖B a‖) *
        bathAgnosticRobustnessMeasure T U_S H_Scoh S := by
  set M_B : ℝ := max 1 (Finset.univ.fold max 0 fun a ↦ ‖B a‖); have hMB : 1 ≤ M_B := le_max_left _ _
  have hJ := bathAgnosticRobustnessMeasure_nonneg T U_S H_Scoh S
  have h1 : bathAgnosticRobustnessMeasure T U_S H_Scoh S ≤
      M_B * bathAgnosticRobustnessMeasure T U_S H_Scoh S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hMB hJ
  rw [bathAwareRobustnessMeasure_def, max_le_iff]; refine ⟨(le_max_left _ _).trans h1, ?_⟩
  rw [Finset.fold_max_le]; refine ⟨mul_nonneg (zero_le_one.trans hMB) hJ, fun a _ ↦ ?_⟩
  have hSa : ‖timeAvg T (interactionSysOp U_S (S a))‖ ≤
      bathAgnosticRobustnessMeasure T U_S H_Scoh S :=
    (le_fold_max_univ (fun x ↦ ‖timeAvg T (interactionSysOp U_S (S x))‖) a).trans (le_max_right _ _)
  exact (norm_timeAvg_coupling_le_of_const_bath T hU_S (S a) (B a) (hB_const a)).trans <|
    (mul_le_mul hSa ((le_fold_max_univ (fun x ↦ ‖B x‖) a).trans (le_max_right _ _))
      (norm_nonneg _) hJ).trans (mul_comm _ _).le
/-- Weighted single-stage robust gate synthesis objective `(1 - F_nom(v)) + λ * J_rbst(v)`. -/
def singleStageObjective {V : Type*} (F_nom J_rbst : V → ℝ) (lam : ℝ) (v : V) : ℝ :=
  (1 - F_nom v) + lam * J_rbst v
theorem singleStageObjective_def {V : Type*} (F_nom J_rbst : V → ℝ) (lam : ℝ) :
    singleStageObjective F_nom J_rbst lam = fun v ↦ (1 - F_nom v) + lam * J_rbst v := by rfl
@[simp] theorem singleStageObjective_apply {V : Type*} (F_nom J_rbst : V → ℝ) (lam : ℝ) (v : V) :
    singleStageObjective F_nom J_rbst lam v = (1 - F_nom v) + lam * J_rbst v := by rfl
/-- Two-stage Stage-2 feasible control set `{v ∈ V_cal | f_0 ≤ F_nom(v)}`. -/
def stageTwoFeasibleSet {V : Type*} (V_cal : Set V) (F_nom : V → ℝ) (f_0 : ℝ) : Set V :=
  {v ∈ V_cal | f_0 ≤ F_nom v}
theorem stageTwoFeasibleSet_def {V : Type*} (V_cal : Set V) (F_nom : V → ℝ) (f_0 : ℝ) :
    stageTwoFeasibleSet V_cal F_nom f_0 = {v ∈ V_cal | f_0 ≤ F_nom v} := by rfl
@[simp] theorem mem_stageTwoFeasibleSet_iff {V : Type*} {V_cal : Set V} {F_nom : V → ℝ} {f_0 : ℝ}
    {v : V} : v ∈ stageTwoFeasibleSet V_cal F_nom f_0 ↔ v ∈ V_cal ∧ f_0 ≤ F_nom v := by rfl
/-- Single-stage optimality (`0 < lam`) bounds `J_rbst` whenever `F_nom v_star ≤ F_nom v`. -/
theorem J_rbst_le_of_isMinOn_singleStageObjective {V : Type*} {V_cal : Set V}
    {F_nom J_rbst : V → ℝ} {lam : ℝ} {v_star v : V}
    (hmin : IsMinOn (singleStageObjective F_nom J_rbst lam) V_cal v_star)
    (hlam : 0 < lam) (hv : v ∈ V_cal) (hF : F_nom v_star ≤ F_nom v) :
    J_rbst v_star ≤ J_rbst v := by
  have hineq : singleStageObjective F_nom J_rbst lam v_star ≤
      singleStageObjective F_nom J_rbst lam v := hmin hv
  simp only [singleStageObjective_apply] at hineq; exact le_of_mul_le_mul_left (by linarith) hlam
/-- Equivalence of single-stage optimality and `F_nom = 1 ∧ J_rbst = 0` when feasible. -/
theorem isMinOn_singleStageObjective_iff_ideal {V : Type*} {V_cal : Set V}
    {F_nom J_rbst : V → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hF_le : ∀ v ∈ V_cal, F_nom v ≤ 1) (hJ_nonneg : ∀ v ∈ V_cal, 0 ≤ J_rbst v)
    (hideal : ∃ v₀ ∈ V_cal, F_nom v₀ = 1 ∧ J_rbst v₀ = 0) {v_star : V} (hv_star : v_star ∈ V_cal) :
    IsMinOn (singleStageObjective F_nom J_rbst lam) V_cal v_star ↔
      F_nom v_star = 1 ∧ J_rbst v_star = 0 := by
  rcases hideal with ⟨v₀, hv₀, hFv₀, hJv₀⟩
  refine ⟨fun hmin ↦ ?_, fun ⟨hFv, hJv⟩ v hv ↦ ?_⟩
  · have hle0 : singleStageObjective F_nom J_rbst lam v_star ≤
        singleStageObjective F_nom J_rbst lam v₀ := hmin hv₀
    simp only [singleStageObjective_apply, hFv₀, hJv₀, sub_self, mul_zero, add_zero] at hle0
    have hF1 := hF_le v_star hv_star; have hlamJ := mul_nonneg hlam.le (hJ_nonneg v_star hv_star)
    exact ⟨by linarith, (mul_eq_zero.mp (by linarith : lam * J_rbst v_star = 0)).resolve_left
      hlam.ne'⟩
  · change singleStageObjective F_nom J_rbst lam v_star ≤ singleStageObjective F_nom J_rbst lam v
    simp only [singleStageObjective_apply, hFv, hJv, sub_self, mul_zero, add_zero]
    linarith [sub_nonneg.mpr (hF_le v hv), mul_nonneg hlam.le (hJ_nonneg v hv)]
/-- Unfolded optimality characterization of a two-stage feasible minimizer of `J_rbst`. -/
theorem isMinOn_stageTwoFeasibleSet_iff {V : Type*} {V_cal : Set V} {F_nom J_rbst : V → ℝ}
    {f_0 : ℝ} {v_star : V} :
    (v_star ∈ stageTwoFeasibleSet V_cal F_nom f_0 ∧
      IsMinOn J_rbst (stageTwoFeasibleSet V_cal F_nom f_0) v_star) ↔
      v_star ∈ V_cal ∧ f_0 ≤ F_nom v_star ∧
        ∀ v ∈ V_cal, f_0 ≤ F_nom v → J_rbst v_star ≤ J_rbst v := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_stageTwoFeasibleSet_iff,
    and_imp]; tauto
end RobustOptimizationFormulations

/-! ### 3. Single-qubit Pauli system, decoupling bounds, and Roth's lemma -/

section SingleQubitAndRothLemma
/-- Canonical four-element Pauli matrix basis `{I, σ_x, σ_y, σ_z}` on `Fin 2`. -/
def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0] | 3 => TauCeti.pauli ![0, 0, 1]
@[simp] theorem pauliBasis_zero : pauliBasis 0 = 1 := by rfl
@[simp] theorem pauliBasis_one : pauliBasis 1 = TauCeti.pauli ![1, 0, 0] := by rfl
@[simp] theorem pauliBasis_two : pauliBasis 2 = TauCeti.pauli ![0, 1, 0] := by rfl
@[simp] theorem pauliBasis_three : pauliBasis 3 = TauCeti.pauli ![0, 0, 1] := by rfl
/-- Every matrix in `pauliBasis` is Hermitian. -/
theorem isHermitian_pauliBasis (p : Fin 4) : (pauliBasis p).IsHermitian := by
  fin_cases p <;> first | exact Matrix.isHermitian_one | exact TauCeti.isHermitian_pauli _
@[simp] theorem pauliBasis_mul_self (p : Fin 4) : pauliBasis p * pauliBasis p = 1 := by
  fin_cases p <;> simp [TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
/-- Every matrix in `pauliBasis` is unitary. -/
theorem pauliBasis_mem_unitaryGroup (p : Fin 4) : pauliBasis p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (isHermitian_pauliBasis p).eq,
    pauliBasis_mul_self]
@[simp] theorem norm_pauliBasis (p : Fin 4) : ‖pauliBasis p‖ = 1 :=
  l2_opNorm_of_mem_unitaryGroup (pauliBasis_mem_unitaryGroup p)
/-- The Pauli `σ_z` matrix has induced `2`-norm equal to `1`. -/
@[scoped simp] theorem norm_pauliZ : ‖TauCeti.pauli ![0, 0, 1]‖ = 1 := norm_pauliBasis 3
/-- Single-qubit `σ_x, σ_y` control Hamiltonian `H_S(t) = v_x(t) σ_x + v_y(t) σ_y`. -/
def singleQubitControlHam (vx vy : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (vx t : ℂ) • TauCeti.pauli ![1, 0, 0] + (vy t : ℂ) • TauCeti.pauli ![0, 1, 0]
@[simp] theorem singleQubitControlHam_apply (vx vy : ℝ → ℝ) (t : ℝ) :
    singleQubitControlHam vx vy t =
      (vx t : ℂ) • TauCeti.pauli ![1, 0, 0] + (vy t : ℂ) • TauCeti.pauli ![0, 1, 0] := by rfl
/-- The single-qubit `σ_x, σ_y` control Hamiltonian is Hermitian at every time `t`. -/
theorem isHermitian_singleQubitControlHam (vx vy : ℝ → ℝ) (t : ℝ) :
    (singleQubitControlHam vx vy t).IsHermitian := by
  have heq : singleQubitControlHam vx vy t = TauCeti.pauli ![vx t, vy t, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [singleQubitControlHam_apply, TauCeti.pauli_apply, sub_eq_add_neg]
  exact heq ▸ TauCeti.isHermitian_pauli _
/-- Expresses `singleQubitControlHam` as a driftless two-channel `controlSystemHamiltonian`. -/
theorem singleQubitControlHam_eq_controlSystemHamiltonian (vx vy : ℝ → ℝ) (t : ℝ) :
    singleQubitControlHam vx vy t =
      controlSystemHamiltonian 0 ![TauCeti.pauli ![1, 0, 0], TauCeti.pauli ![0, 1, 0]]
        ![vx, vy] t := by simp [controlSystemHamiltonian_apply, Fin.sum_univ_two]
/-- Single-qubit `σ_z` system-bath coupling Hamiltonian `H_SB = σ_z ⊗ B`. -/
def singleQubitCoupling {nB : Type*} (B : Matrix nB nB ℂ) : Matrix (Fin 2 × nB) (Fin 2 × nB) ℂ :=
  TauCeti.pauli ![0, 0, 1] ⊗ₖ B
theorem singleQubitCoupling_def {nB : Type*} (B : Matrix nB nB ℂ) :
    singleQubitCoupling B = TauCeti.pauli ![0, 0, 1] ⊗ₖ B := by rfl
/-- Single-qubit Hadamard target gate `W_S = (σ_x + σ_z) / √2`. -/
def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (TauCeti.pauli ![1, 0, 0] + TauCeti.pauli ![0, 0, 1])
theorem hadamardGate_def : hadamardGate =
    ((Real.sqrt 2)⁻¹ : ℂ) • (TauCeti.pauli ![1, 0, 0] + TauCeti.pauli ![0, 0, 1]) := by rfl
private theorem hadamardGate_eq_pauli :
    hadamardGate = TauCeti.pauli ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardGate_def, TauCeti.pauli_apply]
/-- The single-qubit Hadamard gate is Hermitian. -/
theorem isHermitian_hadamardGate : hadamardGate.IsHermitian :=
  hadamardGate_eq_pauli ▸ TauCeti.isHermitian_pauli _
@[simp] theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  rw [hadamardGate_eq_pauli, TauCeti.pauli_mul_self]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hdot : (![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] ⬝ᵥ
      ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] : ℝ) = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith
  simp [hdot]
/-- The single-qubit Hadamard gate is unitary. -/
theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, isHermitian_hadamardGate.eq,
    hadamardGate_mul_self]
/-- Single-qubit bath-agnostic `σ_z` robustness measure `J_rbst = ‖⟨U_Sᴴ σ_z U_S⟩‖`. -/
def qubitZRobustness (T : ℝ) (U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖timeAvg T (interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]))‖
theorem qubitZRobustness_def (T : ℝ) (U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitZRobustness T U_S = ‖timeAvg T (interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]))‖ := by rfl
/-- The single-qubit `σ_z` robustness measure `qubitZRobustness` is nonnegative. -/
theorem qubitZRobustness_nonneg (T : ℝ) (U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ qubitZRobustness T U_S := norm_nonneg _
/-- `qubitZRobustness` vanishes if and only if the time-averaged interaction `σ_z` is zero. -/
@[simp] theorem qubitZRobustness_eq_zero_iff {T : ℝ} {U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ} :
    qubitZRobustness T U_S = 0 ↔
      timeAvg T (interactionSysOp U_S (TauCeti.pauli ![0, 0, 1])) = 0 := norm_eq_zero
/-- `qubitZRobustness` equals `bathAgnosticRobustnessMeasure` with `H_Scoh = 0` and `σ_z`. -/
theorem qubitZRobustness_eq_bathAgnostic (T : ℝ) (U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    bathAgnosticRobustnessMeasure T U_S 0 (fun _ : Unit ↦ TauCeti.pauli ![0, 0, 1]) =
      qubitZRobustness T U_S := by
  simp [bathAgnosticRobustnessMeasure_def, qubitZRobustness_def,
    show interactionCoherentHam U_S 0 = 0 by ext; simp, timeAvg_def]
/-- Amplitude-constrained two-channel control set `{ (v_x, v_y) | ∀ t ∈ [0, T], |v| ≤ v_max }`. -/
def singleQubitAmplitudeSet (T v_max : ℝ) : Set ((ℝ → ℝ) × (ℝ → ℝ)) :=
  {v | ∀ t ∈ Icc 0 T, |v.1 t| ≤ v_max ∧ |v.2 t| ≤ v_max}
/-- Membership characterization for `singleQubitAmplitudeSet T v_max` on `[0, T]`. -/
@[simp] theorem mem_singleQubitAmplitudeSet_iff {T v_max : ℝ} {v : (ℝ → ℝ) × (ℝ → ℝ)} :
    v ∈ singleQubitAmplitudeSet T v_max ↔ ∀ t ∈ Icc 0 T, |v.1 t| ≤ v_max ∧ |v.2 t| ≤ v_max := by
  rfl
/-- Both `‖σ_z‖ * ‖B‖` and the coupling operator norm `‖singleQubitCoupling B‖` equal `‖B‖`. -/
theorem norm_pauliZ_mul_bath {nB : Type*} [Fintype nB] [DecidableEq nB] (B : Matrix nB nB ℂ) :
    ‖TauCeti.pauli ![0, 0, 1]‖ * ‖B‖ = ‖B‖ ∧ ‖singleQubitCoupling B‖ = ‖B‖ :=
  ⟨by rw [norm_pauliZ, one_mul], singleQubitCoupling_def B ▸
    l2_opNorm_unitary_kronecker (pauliBasis_mem_unitaryGroup 3) B⟩
/-- When `qubitZRobustness T U_S = 0`, the time-averaged `σ_z` coupling subtracts static `B`. -/
theorem timeAvg_singleQubit_of_qubitZRobustness_eq_zero {nB : Type*} [Fintype nB] [DecidableEq nB]
    {T : ℝ} {U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    (hU_S : ContinuousOn U_S (uIcc 0 T)) (hU_B : ContinuousOn U_B (uIcc 0 T))
    (B : Matrix nB nB ℂ) (hJ : qubitZRobustness T U_S = 0) :
    timeAvg T (fun t ↦
        interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ interactionBathOp U_B B t) =
      timeAvg T (fun t ↦
        interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ (interactionBathOp U_B B t - B)) := by
  set S_tilde := interactionSysOp U_S (TauCeti.pauli ![0, 0, 1])
  have hS_cont : ContinuousOn S_tilde (uIcc 0 T) := continuousOn_interactionSysOp hU_S _
  have hSB0_avg : timeAvg T (fun t ↦ S_tilde t ⊗ₖ B) = 0 := by
    rw [timeAvg_kronecker_const T hS_cont B, qubitZRobustness_eq_zero_iff.mp hJ]
    ext ⟨i, k⟩ ⟨j, l⟩; simp
  symm; rw [show (fun t ↦ S_tilde t ⊗ₖ (interactionBathOp U_B B t - B)) =
      fun t ↦ S_tilde t ⊗ₖ interactionBathOp U_B B t - S_tilde t ⊗ₖ B by
        ext t ⟨i, k⟩ ⟨j, l⟩; simp [mul_sub],
    timeAvg_def, intervalIntegral.integral_sub
      (continuousOn_kronecker hS_cont (continuousOn_interactionBathOp hU_B B)).intervalIntegrable
      (continuousOn_kronecker hS_cont continuousOn_const).intervalIntegrable,
    smul_sub, ← timeAvg_def, ← timeAvg_def, hSB0_avg, sub_zero]
/-- Norm and fluctuation identities for `σ_z ⊗ B` in the interaction picture at zero `J_rbst`. -/
theorem omega_bounds_of_qubitZRobustness_eq_zero {nB : Type*} [Fintype nB] [DecidableEq nB]
    {T : ℝ} {U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    (hU_S : ContinuousOn U_S (uIcc 0 T)) (hU_B : ContinuousOn U_B (uIcc 0 T))
    (B : Matrix nB nB ℂ) (hJ : qubitZRobustness T U_S = 0) :
    ‖timeAvg T (fun t ↦
        interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ interactionBathOp U_B B t)‖ =
      ‖timeAvg T (fun t ↦
        interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ (interactionBathOp U_B B t - B))‖ ∧
    ∀ t : ℝ,
      ‖interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ interactionBathOp U_B B t -
          timeAvg T (fun s ↦
            interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) s ⊗ₖ interactionBathOp U_B B s)‖ =
        ‖interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ interactionBathOp U_B B t -
          timeAvg T (fun s ↦ interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) s ⊗ₖ
            (interactionBathOp U_B B s - B))‖ := by
  have havg := timeAvg_singleQubit_of_qubitZRobustness_eq_zero hU_S hU_B B hJ
  exact ⟨congr_arg norm havg, fun _ ↦ by rw [havg]⟩
/-- Roth's lemma average superoperator matrix `𝒜 = (1 / T) ∫_0^T U_S(t)ᵀ ⊗ U_S(t)ᴴ dt`. -/
def rothAvgMatrix {nS : Type*} [Fintype nS] [DecidableEq nS] (T : ℝ)
    (U_S : ℝ → Matrix nS nS ℂ) : Matrix (nS × nS) (nS × nS) ℂ :=
  timeAvg T (fun t ↦ (U_S t)ᵀ ⊗ₖ (U_S t)ᴴ)
theorem rothAvgMatrix_def {nS : Type*} [Fintype nS] [DecidableEq nS] (T : ℝ)
    (U_S : ℝ → Matrix nS nS ℂ) : rothAvgMatrix T U_S = timeAvg T (fun t ↦ (U_S t)ᵀ ⊗ₖ (U_S t)ᴴ) :=
  by rfl
/-- Roth's column-vectorization identity for the time-averaged interaction system operator. -/
theorem vec_timeAvg_interactionSysOp_eq_rothAvgMatrix_mulVec {nS : Type*} [Fintype nS]
    [DecidableEq nS] (T : ℝ) {U_S : ℝ → Matrix nS nS ℂ} (hU_S : ContinuousOn U_S (uIcc 0 T))
    (S_0 : Matrix nS nS ℂ) :
    (timeAvg T (interactionSysOp U_S S_0)).vec = rothAvgMatrix T U_S *ᵥ S_0.vec := by
  let K (t : ℝ) := (U_S t)ᵀ ⊗ₖ (U_S t)ᴴ
  have hKron : ContinuousOn K (uIcc 0 T) := continuousOn_kronecker
    (continuousOn_matrix_iff.mpr fun i j ↦ (continuousOn_matrix_iff.mp hU_S) j i)
    (continuousOn_matrix_iff.mpr fun i j ↦
      continuous_star.comp_continuousOn ((continuousOn_matrix_iff.mp hU_S) j i))
  ext ⟨j, i⟩
  change timeAvg T (interactionSysOp U_S S_0) i j = (rothAvgMatrix T U_S *ᵥ S_0.vec) (j, i)
  rw [timeAvg_matrix_apply T (continuousOn_interactionSysOp hU_S S_0) i j]
  have hpt : ∀ t : ℝ, interactionSysOp U_S S_0 t i j = ∑ q : nS × nS, K t (j, i) q * S_0.vec q :=
    fun t ↦ by
      simpa [K, Matrix.transpose_transpose, Matrix.vec_eq_uncurry, Matrix.mulVec, dotProduct] using
        congr_fun (Matrix.kronecker_mulVec_vec ((U_S t)ᴴ) S_0 ((U_S t)ᵀ)).symm (j, i)
  have hint : ∀ q : nS × nS, IntervalIntegrable (fun t ↦ K t (j, i) q * S_0.vec q) volume 0 T :=
    fun q ↦ (((continuousOn_matrix_iff.mp hKron) (j, i) q).mul
      continuousOn_const).intervalIntegrable
  simp_rw [hpt]; rw [intervalIntegral_sum_aux Finset.univ (fun q _ ↦ hint q), Finset.smul_sum]
  simp only [rothAvgMatrix_def, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [timeAvg_matrix_apply T hKron (j, i) q, intervalIntegral.integral_mul_const]
  simp [Complex.real_smul, mul_assoc]
/-- Vanishing of the time-averaged interaction operator via the kernel of `rothAvgMatrix`. -/
theorem timeAvg_interactionSysOp_eq_zero_iff_mulVec_vec_eq_zero {nS : Type*} [Fintype nS]
    [DecidableEq nS] (T : ℝ) {U_S : ℝ → Matrix nS nS ℂ} (hU_S : ContinuousOn U_S (uIcc 0 T))
    (S_0 : Matrix nS nS ℂ) :
    timeAvg T (interactionSysOp U_S S_0) = 0 ↔ rothAvgMatrix T U_S *ᵥ S_0.vec = 0 := by
  rw [← Matrix.vec_eq_zero_iff, vec_timeAvg_interactionSysOp_eq_rothAvgMatrix_mulVec T hU_S S_0]
/-- `qubitZRobustness T U_S = 0` iff `rothAvgMatrix T U_S` annihilates the vectorized `σ_z`. -/
theorem qubitZRobustness_eq_zero_iff_rothAvgMatrix_mulVec_eq_zero (T : ℝ)
    {U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hU_S : ContinuousOn U_S (uIcc 0 T)) :
    qubitZRobustness T U_S = 0 ↔
      rothAvgMatrix T U_S *ᵥ (TauCeti.pauli ![0, 0, 1]).vec = 0 := by
  rw [qubitZRobustness_eq_zero_iff, timeAvg_interactionSysOp_eq_zero_iff_mulVec_vec_eq_zero T hU_S]
end SingleQubitAndRothLemma

/-! ### 4. Discrete averaging, spin-bath models, commuting invariance, and decoupling witness -/

section SpinBathAndDecouplingWitness
/-- Discrete time-sample average `(1 / N_avg) ∑_{k < N_avg} A(t_k)` approximating `timeAvg`. -/
def discreteSampleAvg {n : Type*} (N_avg : ℕ) (t_sample : Fin N_avg → ℝ)
    (A : ℝ → Matrix n n ℂ) : Matrix n n ℂ := (N_avg : ℝ)⁻¹ • ∑ k : Fin N_avg, A (t_sample k)
theorem discreteSampleAvg_def {n : Type*} (N_avg : ℕ) (t_sample : Fin N_avg → ℝ)
    (A : ℝ → Matrix n n ℂ) :
    discreteSampleAvg N_avg t_sample A = (N_avg : ℝ)⁻¹ • ∑ k : Fin N_avg, A (t_sample k) := by rfl
@[simp] theorem discreteSampleAvg_const {n : Type*} {N_avg : ℕ} (hN : 0 < N_avg)
    (t_sample : Fin N_avg → ℝ) (M : Matrix n n ℂ) :
    discreteSampleAvg N_avg t_sample (fun _ ↦ M) = M := by
  rw [discreteSampleAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext i j; simp only [Matrix.smul_apply, nsmul_eq_mul, Complex.real_smul]
  have hN0 : (N_avg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; push_cast; field_simp [hN0]
/-- Uniform sample norm bound `‖A (t_sample k)‖ ≤ C` carries over to `discreteSampleAvg`. -/
theorem norm_discreteSampleAvg_le {n : Type*} [Fintype n] [DecidableEq n] {N_avg : ℕ}
    (hN : 0 < N_avg) (t_sample : Fin N_avg → ℝ) (A : ℝ → Matrix n n ℂ) {C : ℝ}
    (hC : ∀ k : Fin N_avg, ‖A (t_sample k)‖ ≤ C) : ‖discreteSampleAvg N_avg t_sample A‖ ≤ C := by
  rw [discreteSampleAvg_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ k : Fin N_avg, A (t_sample k)‖ ≤ (N_avg : ℝ) * C :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hC k).trans (by simp))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    (inv_mul_cancel_left₀ (Nat.cast_pos.mpr hN).ne' C).le
private def siteProdMatrix (qB : ℕ) (M : Fin qB → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin qB → Fin 2) (Fin qB → Fin 2) ℂ := Matrix.of fun f g ↦ ∏ c : Fin qB, M c (f c) (g c)
private theorem siteProdMatrix_one (qB : ℕ) : siteProdMatrix qB (fun _ ↦ 1) = 1 := by
  ext f g; simp only [siteProdMatrix, Matrix.of_apply, Matrix.one_apply]; split_ifs with hfg
  · subst hfg; simp
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp hfg
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
private theorem siteProdMatrix_conjTranspose (qB : ℕ) (M : Fin qB → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteProdMatrix qB M)ᴴ = siteProdMatrix qB (fun c ↦ (M c)ᴴ) := by
  ext f g; simp [siteProdMatrix, star_prod]
private theorem siteProdMatrix_mul (qB : ℕ) (M₁ M₂ : Fin qB → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProdMatrix qB M₁ * siteProdMatrix qB M₂ = siteProdMatrix qB (fun c ↦ M₁ c * M₂ c) := by
  ext f h; simp only [siteProdMatrix, Matrix.mul_apply, Matrix.of_apply]
  exact ((Fintype.prod_sum fun (c : Fin qB) (x : Fin 2) ↦ M₁ c (f c) x * M₂ c x (h c)).trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib)).symm
/-- Single-site Pauli operator `σ_p^(b)` acting on bath qubit `b : Fin qB`. -/
def bathSitePauli (qB : ℕ) (p : Fin 4) (b : Fin qB) :
    Matrix (Fin qB → Fin 2) (Fin qB → Fin 2) ℂ :=
  Matrix.of fun f g ↦
    pauliBasis p (f b) (g b) * ∏ c ∈ Finset.univ.erase b, if f c = g c then 1 else 0
@[simp] theorem bathSitePauli_apply (qB : ℕ) (p : Fin 4) (b : Fin qB) (f g : Fin qB → Fin 2) :
    bathSitePauli qB p b f g =
      pauliBasis p (f b) (g b) * ∏ c ∈ Finset.univ.erase b, if f c = g c then 1 else 0 := by rfl
private theorem bathSitePauli_eq_siteProdMatrix (qB : ℕ) (p : Fin 4) (b : Fin qB) :
    bathSitePauli qB p b = siteProdMatrix qB
      (Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) b (pauliBasis p)) := by
  ext f g; simp only [bathSitePauli_apply, siteProdMatrix, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
  exact congr_arg₂ _ (by simp)
    (Finset.prod_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc, Matrix.one_apply])
/-- Every single-site bath Pauli operator `bathSitePauli qB p b` is Hermitian. -/
theorem isHermitian_bathSitePauli (qB : ℕ) (p : Fin 4) (b : Fin qB) :
    (bathSitePauli qB p b).IsHermitian := by
  rw [Matrix.IsHermitian, bathSitePauli_eq_siteProdMatrix, siteProdMatrix_conjTranspose]
  congr 1; ext c i j; by_cases hcb : c = b
  · subst hcb; simpa using congr_fun₂ (isHermitian_pauliBasis p).eq i j
  · simpa [hcb] using congr_fun₂ (Matrix.isHermitian_one (n := Fin 2) (α := ℂ)).eq i j
@[simp] theorem bathSitePauli_mul_self (qB : ℕ) (p : Fin 4) (b : Fin qB) :
    bathSitePauli qB p b * bathSitePauli qB p b = 1 := by
  rw [bathSitePauli_eq_siteProdMatrix, siteProdMatrix_mul, ← siteProdMatrix_one qB]
  congr 1; ext c i j; by_cases hcb : c = b
  · subst hcb; simp [congr_fun₂ (pauliBasis_mul_self p) i j]
  · simp [hcb]
/-- Every single-site bath Pauli operator `bathSitePauli qB p b` is unitary. -/
theorem bathSitePauli_mem_unitaryGroup (qB : ℕ) (p : Fin 4) (b : Fin qB) :
    bathSitePauli qB p b ∈ Matrix.unitaryGroup (Fin qB → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (isHermitian_bathSitePauli qB p b).eq,
    bathSitePauli_mul_self]
/-- Single-site bath Pauli operators supported on distinct bath qubits commute. -/
theorem commute_bathSitePauli_of_ne (qB : ℕ) (p₁ p₂ : Fin 4) {b₁ b₂ : Fin qB} (hne : b₁ ≠ b₂) :
    Commute (bathSitePauli qB p₁ b₁) (bathSitePauli qB p₂ b₂) := by
  rw [Commute, SemiconjBy, bathSitePauli_eq_siteProdMatrix, bathSitePauli_eq_siteProdMatrix,
    siteProdMatrix_mul, siteProdMatrix_mul]
  congr 1; ext c i j; by_cases hc1 : c = b₁
  · subst hc1; simp [hne]
  · by_cases hc2 : c = b₂
    · subst hc2; simp [hc1]
    · simp [hc1, hc2]
/-- Isolated multi-qubit spin-bath linear combination `∑_{b=1}^{q_B} coeff_b σ_p^(b)`. -/
def spinBathSum (qB : ℕ) (p : Fin 4) (coeff : Fin qB → ℝ) :
    Matrix (Fin qB → Fin 2) (Fin qB → Fin 2) ℂ := ∑ b : Fin qB, (coeff b : ℂ) • bathSitePauli qB p b
theorem spinBathSum_def (qB : ℕ) (p : Fin 4) (coeff : Fin qB → ℝ) :
    spinBathSum qB p coeff = ∑ b : Fin qB, (coeff b : ℂ) • bathSitePauli qB p b := by rfl
/-- Any real-weighted spin-bath Pauli sum `spinBathSum qB p coeff` is Hermitian. -/
theorem isHermitian_spinBathSum (qB : ℕ) (p : Fin 4) (coeff : Fin qB → ℝ) :
    (spinBathSum qB p coeff).IsHermitian := by
  rw [Matrix.IsHermitian, spinBathSum_def, conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_bathSitePauli qB p b).eq]
/-- Aligned `σ_x` multi-qubit spin-bath sums commute for arbitrary real site weights. -/
theorem commute_spinBath_aligned (qB : ℕ) (hx gx : Fin qB → ℝ) :
    Commute (spinBathSum qB 1 hx) (spinBathSum qB 1 gx) := by
  rw [spinBathSum_def, spinBathSum_def]
  refine Commute.sum_left _ _ _ fun b₁ _ ↦ Commute.sum_right _ _ _ fun b₂ _ ↦ ?_
  apply Commute.smul_left; apply Commute.smul_right
  exact if h : b₁ = b₂ then h ▸ Commute.refl _ else commute_bathSitePauli_of_ne qB 1 1 h
/-- Unaligned `σ_x` and `σ_z` spin-bath sums fail to commute when a site has nonzero weights. -/
theorem not_commute_spinBath_unaligned {qB : ℕ} {hx gz : Fin qB → ℝ}
    (b₀ : Fin qB) (hhx : hx b₀ ≠ 0) (hgz : gz b₀ ≠ 0) :
    ¬ Commute (spinBathSum qB 1 hx) (spinBathSum qB 3 gz) := by
  intro hcomm; let f₀ : Fin qB → Fin 2 := fun _ ↦ 0
  let g₀ : Fin qB → Fin 2 := Function.update f₀ b₀ 1
  have hBz_off : ∀ {h k : Fin qB → Fin 2}, h ≠ k → spinBathSum qB 3 gz h k = 0 :=
    fun {h k} hne ↦ by
      obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
      simp only [spinBathSum_def, Matrix.sum_apply, Matrix.smul_apply, bathSitePauli_apply,
        smul_eq_mul]; refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
      by_cases hbc : b = c
      · subst hbc; have hp0 : pauliBasis 3 (h b) (k b) = 0 := by
          rcases Fin.exists_fin_two.mp ⟨h b, rfl⟩ with hh | hh <;>
            rcases Fin.exists_fin_two.mp ⟨k b, rfl⟩ with hk | hk <;> simp_all [TauCeti.pauli_apply]
        simp [hp0]
      · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr
          ⟨Ne.symm hbc, Finset.mem_univ c⟩) (by simp [hc]))
  have hHx : spinBathSum qB 1 hx f₀ g₀ = (hx b₀ : ℂ) := by
    simp only [spinBathSum_def, Matrix.sum_apply, Matrix.smul_apply, bathSitePauli_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ b₀⟩)
        (by simp [f₀, g₀])))) (by simp),
      Finset.prod_eq_one fun c hc ↦ by simp [Finset.ne_of_mem_erase hc, f₀, g₀]]
    simp [f₀, g₀, TauCeti.pauli_apply]
  have hBz_diff : spinBathSum qB 3 gz g₀ g₀ - spinBathSum qB 3 gz f₀ f₀ = -2 * (gz b₀ : ℂ) := by
    simp only [spinBathSum_def, Matrix.sum_apply, Matrix.smul_apply, bathSitePauli_apply,
      smul_eq_mul, ↓reduceIte, Finset.prod_const_one, mul_one, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [f₀, g₀, hb]) (by simp)]
    simp [f₀, g₀, TauCeti.pauli_apply]; ring
  have hcomm_entry : (spinBathSum qB 1 hx * spinBathSum qB 3 gz) f₀ g₀ -
      (spinBathSum qB 3 gz * spinBathSum qB 1 hx) f₀ g₀ = 0 :=
    sub_eq_zero.mpr (congr_fun₂ hcomm.eq f₀ g₀)
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single g₀ (fun h _ hh ↦ by simp [hBz_off hh]) (by simp),
    Finset.sum_eq_single f₀ (fun h _ hh ↦ by simp [hBz_off hh.symm]) (by simp),
    show spinBathSum qB 1 hx f₀ g₀ * spinBathSum qB 3 gz g₀ g₀ -
      spinBathSum qB 3 gz f₀ f₀ * spinBathSum qB 1 hx f₀ g₀ =
      spinBathSum qB 1 hx f₀ g₀ * (spinBathSum qB 3 gz g₀ g₀ - spinBathSum qB 3 gz f₀ f₀) by ring,
    hHx, hBz_diff] at hcomm_entry
  rcases mul_eq_zero.mp (by linear_combination -2⁻¹ * hcomm_entry : (hx b₀ : ℂ) * (gz b₀ : ℂ) = 0)
    with h1 | h2
  · exact hhx (Complex.ofReal_eq_zero.mp h1)
  · exact hgz (Complex.ofReal_eq_zero.mp h2)
/-- A bath operator commuting with a constant Hermitian `H_B` is time-invariant on `[0, T]`. -/
theorem interactionBathOp_eq_self_of_commute {nB : Type*} [Fintype nB] [DecidableEq nB]
    {H_B B : Matrix nB nB ℂ} (hHB : H_B.IsHermitian) (hcomm : Commute H_B B)
    {U_B : ℝ → Matrix nB nB ℂ} {T : ℝ} (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) :
    ∀ t ∈ Icc 0 T, interactionBathOp U_B B t = B := by
  rcases isSchrodingerPropagator_iff.mp hUB with ⟨hU_cont, hU0, hU_deriv⟩
  let ct := conjTransposeCLM nB
  set G : ℝ → Matrix nB nB ℂ := fun t ↦ ct (U_B t) * B * U_B t - B
  have hG_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt G 0 (Icc 0 T) t := fun t ht ↦ by
    have hdU := hU_deriv t ht
    have hdUB : HasDerivWithinAt (fun s ↦ ct (U_B s) * B)
        (ct (-Complex.I • (H_B * U_B t)) * B + ct (U_B t) * 0) (Icc 0 T) t :=
      (ct.hasFDerivAt.comp_hasDerivWithinAt t hdU).mul (hasDerivWithinAt_const t (Icc 0 T) B)
    have hmul : HasDerivWithinAt (fun s ↦ ct (U_B s) * B * U_B s)
        ((ct (-Complex.I • (H_B * U_B t)) * B + ct (U_B t) * 0) * U_B t +
          (ct (U_B t) * B) * (-Complex.I • (H_B * U_B t))) (Icc 0 T) t := hdUB.mul hdU
    have hzero : (ct (-Complex.I • (H_B * U_B t)) * B + ct (U_B t) * 0) * U_B t +
        (ct (U_B t) * B) * (-Complex.I • (H_B * U_B t)) = 0 := by
      simp only [ct, conjTransposeCLM_apply, mul_zero, add_zero, conjTranspose_smul, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg, conjTranspose_mul, hHB.eq,
        Matrix.smul_mul, Matrix.mul_smul]
      rw [show (U_B t)ᴴ * H_B * B * U_B t = (U_B t)ᴴ * (H_B * B) * U_B t by simp [Matrix.mul_assoc],
        show (U_B t)ᴴ * B * (H_B * U_B t) = (U_B t)ᴴ * (B * H_B) * U_B t by simp [Matrix.mul_assoc],
        hcomm.eq, neg_smul, add_neg_cancel]
    have hsub : HasDerivWithinAt G _ (Icc 0 T) t := hmul.sub_const B; rwa [hzero] at hsub
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (((ct.continuous.comp_continuousOn hU_cont).mul continuousOn_const).mul hU_cont).sub
      continuousOn_const
  have hG_eq : ∀ t ∈ Icc 0 T, G t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun _ ↦ 0) (K := 0) hG_cont
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hG_deriv t (Ico_subset_Icc_self ht)))
      (by simp [G, ct, hU0]) (fun _ _ ↦ by simp)
  exact fun t ht ↦ by simpa [G, ct] using sub_eq_zero.mp (hG_eq t ht)
/-- A commuting bath retains effective time-bandwidth `‖T • B‖` even at zero `qubitZRobustness`. -/
theorem commuting_bath_intrinsic_uncertainty {nB : Type*} [Fintype nB] [DecidableEq nB]
    {T : ℝ} (hT : 0 < T) {H_B B : Matrix nB nB ℂ} (hHB : H_B.IsHermitian) (hcomm : Commute H_B B)
    {U_B : ℝ → Matrix nB nB ℂ} (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T)
    {U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hU_S : ContinuousOn U_S (Icc 0 T))
    (hU_unit : ∀ t ∈ Icc 0 T, U_S t ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hJ : qubitZRobustness T U_S = 0) :
    timeAvg T (fun t ↦
        interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ interactionBathOp U_B B t) = 0 ∧
      (∀ t ∈ Icc 0 T,
        ‖interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ interactionBathOp U_B B t‖ = ‖B‖) ∧
      effectiveTimeBandwidth T ‖B‖ 0 ‖B‖ = ‖T • B‖ := by
  have huIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT.le
  have hUS_u : ContinuousOn U_S (uIcc 0 T) := by rwa [huIcc]
  have hUB_u : ContinuousOn U_B (uIcc 0 T) := huIcc ▸ (isSchrodingerPropagator_iff.mp hUB).1
  have hB_eq := interactionBathOp_eq_self_of_commute hHB hcomm hUB
  refine ⟨?_, fun t ht ↦ ?_, ?_⟩
  · rw [timeAvg_singleQubit_of_qubitZRobustness_eq_zero hUS_u hUB_u B hJ, timeAvg_def]
    have hzero_int : (∫ t in (0 : ℝ)..T, interactionSysOp U_S (TauCeti.pauli ![0, 0, 1]) t ⊗ₖ
        (interactionBathOp U_B B t - B)) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [huIcc] at ht; rw [hB_eq t ht, sub_self]; ext ⟨i, k⟩ ⟨j, l⟩; simp
    rw [hzero_int, smul_zero]
  · rw [hB_eq t ht]; refine l2_opNorm_unitary_kronecker ?_ B
    have hUstar : (U_S t)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      simpa [star_eq_conjTranspose] using Unitary.star_mem (hU_unit t ht)
    simpa using Submonoid.mul_mem _
      (Submonoid.mul_mem _ hUstar (pauliBasis_mem_unitaryGroup 3)) (hU_unit t ht)
  · rw [effectiveTimeBandwidth_def, mul_zero, add_zero, ← sq,
      Real.sqrt_sq (mul_nonneg hT.le (norm_nonneg B)), norm_smul, Real.norm_of_nonneg hT.le]
/-- Explicit constant-amplitude dynamical-decoupling propagator `exp(-i t (π / T) σ_x)`. -/
def decouplingXPropagator (T t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  constPropagator (((Real.pi / T : ℝ) : ℂ) • TauCeti.pauli ![1, 0, 0]) t
theorem decouplingXPropagator_def (T t : ℝ) : decouplingXPropagator T t =
    constPropagator (((Real.pi / T : ℝ) : ℂ) • TauCeti.pauli ![1, 0, 0]) t := by rfl
private def pauliXRot (ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (ω * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    Real.sin (ω * t) • (Complex.I • TauCeti.pauli ![1, 0, 0])
private theorem constPropagator_pauliX_eq_pauliXRot (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    constPropagator ((ω : ℂ) • TauCeti.pauli ![1, 0, 0]) t = pauliXRot ω t := by
  let X := TauCeti.pauli ![1, 0, 0]; set H₀ : Matrix (Fin 2) (Fin 2) ℂ := (ω : ℂ) • X
  have hXX : X * X = 1 := pauliBasis_mul_self 1
  have hderiv : ∀ s : ℝ, HasDerivAt (pauliXRot ω) (-Complex.I • (H₀ * pauliXRot ω s)) s :=
    fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by simpa using (hasDerivAt_id s).const_mul ω
      have hd := (((Real.hasDerivAt_cos (ω * s)).comp s hlin).smul_const
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub
        (((Real.hasDerivAt_sin (ω * s)).comp s hlin).smul_const (Complex.I • X))
      have hval : (-Real.sin (ω * s) * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Real.cos (ω * s) * ω) • (Complex.I • X) = -Complex.I • (H₀ * pauliXRot ω s) := by
        rw [pauliXRot, mul_sub]
        simp only [H₀, X, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_neg,
          Matrix.smul_mul, Matrix.mul_smul, mul_one, hXX, smul_sub, smul_smul]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -(ω : ℂ) * (Real.sin (ω * s) : ℂ) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * Complex.I_sq
      rwa [hval] at hd
  exact IsSchrodingerPropagator.unique_of_bounded
    (isSchrodingerPropagator_constPropagator H₀ t)
    (isSchrodingerPropagator_iff.mpr ⟨fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt,
      by simp [pauliXRot], fun s _ ↦ (hderiv s).hasDerivWithinAt⟩)
    (M := ‖H₀‖) (fun _ _ ↦ le_rfl) ⟨ht, le_rfl⟩
/-- Constant `π / T` `σ_x` control (`0 < T`) yields unit fidelity and `qubitZRobustness = 0`. -/
theorem decouplingXPropagator_achieves_ideal_decoupling {T : ℝ} (hT : 0 < T) :
    IsSchrodingerPropagator
      (singleQubitControlHam (fun _ ↦ Real.pi / T) (fun _ ↦ 0)) (decouplingXPropagator T) T ∧
    nominalFidelity 1 (decouplingXPropagator T T) = 1 ∧
    nominalFidelity (-Complex.I • 1) (decouplingXPropagator T T) = 1 ∧
    qubitZRobustness T (decouplingXPropagator T) = 0 := by
  let X := TauCeti.pauli ![1, 0, 0]; let Y := TauCeti.pauli ![0, 1, 0]
  let Z := TauCeti.pauli ![0, 0, 1]
  have hHam : singleQubitControlHam (fun _ ↦ Real.pi / T) (fun _ ↦ 0) =
      fun _ ↦ ((Real.pi / T : ℝ) : ℂ) • X := by ext; simp [X]
  have hend : decouplingXPropagator T T = -1 := by
    rw [decouplingXPropagator_def, constPropagator_pauliX_eq_pauliXRot (Real.pi / T) hT.le]
    simp [pauliXRot, div_mul_cancel₀ Real.pi hT.ne']
  refine ⟨hHam ▸ isSchrodingerPropagator_constPropagator _ T,
    by rw [hend, nominalFidelity_def]; simp, by rw [hend, nominalFidelity_def]; simp,
    qubitZRobustness_eq_zero_iff.mpr ?_⟩
  set c : ℝ := 2 * (Real.pi / T); have hc : c ≠ 0 := by positivity
  have hcT : c * T = 2 * Real.pi := by simp only [c]; field_simp [hT.ne']
  have hcont_c : Continuous fun s : ℝ ↦ c * s := continuous_const.mul continuous_id
  have hint_cos : (∫ t in (0 : ℝ)..T, Real.cos (c * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, mul_zero, hcT, integral_cos]; simp
  have hint_sin : (∫ t in (0 : ℝ)..T, Real.sin (c * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.sin hc, mul_zero, hcT, integral_sin]; simp
  have hXh : Xᴴ = X := (isHermitian_pauliBasis 1).eq
  have hXZ : X * Z = (-Complex.I) • Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, TauCeti.pauli_apply, Matrix.mul_apply]
  have hZX : Z * X = Complex.I • Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, TauCeti.pauli_apply, Matrix.mul_apply]
  have hYX : Y * X = (-Complex.I) • Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, TauCeti.pauli_apply, Matrix.mul_apply]
  have hpoint : ∀ t ∈ uIcc 0 T, interactionSysOp (decouplingXPropagator T) Z t =
      Real.cos (c * t) • Z + Real.sin (c * t) • Y := fun t ht ↦ by
    rw [uIcc_of_le hT.le] at ht; rw [interactionSysOp_apply, decouplingXPropagator_def,
      constPropagator_pauliX_eq_pauliXRot (Real.pi / T) ht.1]
    set θ : ℝ := Real.pi / T * t; have h2 : c * t = 2 * θ := by simp [c, θ]; ring
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    change (pauliXRot (Real.pi / T) t)ᴴ * Z * pauliXRot (Real.pi / T) t =
      Real.cos (c * t) • Z + Real.sin (c * t) • Y
    rw [pauliXRot, h2, Real.cos_two_mul, Real.sin_two_mul]
    simp only [← Complex.coe_smul, show Real.pi / T * t = θ from rfl, show TauCeti.pauli ![1, 0, 0]
      = X from rfl, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hXh,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
      sub_neg_eq_add, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, one_mul,
      mul_one, hXZ, hZX, hYX, smul_neg, smul_smul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((1 - Complex.I ^ 2) * (Real.sin θ : ℂ) ^ 2 * Z i j -
      2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * Y i j) * Complex.I_sq - Z i j * hsc
  have hcos_int : IntervalIntegrable (fun x ↦ Real.cos (c * x) • Z) volume 0 T :=
    ((Real.continuous_cos.comp hcont_c).smul continuous_const).intervalIntegrable 0 T
  have hsin_int : IntervalIntegrable (fun x ↦ Real.sin (c * x) • Y) volume 0 T :=
    ((Real.continuous_sin.comp hcont_c).smul continuous_const).intervalIntegrable 0 T
  rw [timeAvg_def, intervalIntegral.integral_congr hpoint,
    intervalIntegral.integral_add hcos_int hsin_int,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    hint_cos, hint_sin, zero_smul, zero_smul, add_zero, smul_zero]
end SpinBathAndDecouplingWitness

end Papers.arxiv_2507_01215
