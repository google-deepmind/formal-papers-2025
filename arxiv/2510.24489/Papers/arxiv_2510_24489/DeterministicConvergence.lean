module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_24489.WarpedResolvent

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Deterministic Weak and R-Linear Convergence of Algorithm 3.1

Formalizes Sections 3.1 and 3.2 of Qin, Tang, and Peng (`arXiv:2510.24489v2`, L387–644):

- Lyapunov function `Φ_k(x)` (`detLyapunov`, eq. `\label{Phik}`, L390) and nonnegativity bound
  (`detLyapunov_lower_bound`, eq. `\label{12}`, L495–499).
- Descent Lemma 3.1 (`detLyapunov_succ_le`, L394–478) and its sharp `C = 0`
  specialization (`detLyapunov_succ_le_zero_C`).
- Weak convergence Theorem 3.1 (`detY_sub_detX_tendsto_zero`, `detX_weak_convergence`, L480–526)
  via the residual `Δ_k` (`detResidual`, eq. `\label{delta}`).
- Remark 3.1(i)–(iv) (`\label{4operator}`, L528–554): reductions to `B = 0`, FBHF, Tseng's FBF,
  and a four-operator splitting scheme.
- Section 3.2 `R`-linear convergence (`\label{linear1}`, L556–643): genuine-carrier counterexample
  to un-repaired Theorem 3.2 (`counterexample_unrepaired_thm_3_2`), repaired Theorem 3.2
  (`detX_rLinear_convergence_of_stronglyMonotone_A`), and the metric-shifted corollary for strongly
  monotone `B` (`detX_rLinear_convergence_of_stronglyMonotone_B`).
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Set Topology MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace NNReal

/-- Rewriting `threeOpSum A (fun _ ↦ 0) C` as `opAdd A (ofFun C)`. -/
@[simp] theorem threeOpSum_zero_B {H' : Type*} [AddCommGroup H'] (A : H' → Set H') (C : H' → H') :
    threeOpSum A (fun _ ↦ 0) C = opAdd A (ofFun C) := by
  rw [threeOpSum_eq_opAdd]; simp [zero_add]

/-- Rewriting `threeOpSum A B (fun _ ↦ 0)` as `opAdd A (ofFun B)`. -/
@[simp] theorem threeOpSum_zero_C {H' : Type*} [AddCommGroup H'] (A : H' → Set H') (B : H' → H') :
    threeOpSum A B (fun _ ↦ 0) = opAdd A (ofFun B) := by
  rw [threeOpSum_eq_opAdd]; simp [add_zero]

/-- Operator-sum invariance under shifting by `ρ • S` (repairing Section 3.2, L561–562, where
shifting by `ρ • Id` fails for `S ≠ Id`): `A + B + C = (A + ρ S) + (B - ρ S) + C`. -/
theorem threeOpSum_shift_metric {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (S : H' →L[ℝ] H') (A : H' → Set H') (B C : H' → H') (ρ : ℝ) :
    threeOpSum A B C =
      threeOpSum (opAdd A (ofFun fun x ↦ ρ • S x)) (fun x ↦ B x - ρ • S x) C := by
  rw [threeOpSum_eq_opAdd, threeOpSum_eq_opAdd, opAdd_assoc, opAdd_ofFun]
  congr 2; funext x; abel

section DeterministicConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Section 3.1: Lyapunov Function `Φ_k` and Descent Lemma 3.1 -/

/-- Lyapunov function `Φ_k(x)` for Algorithm 3.1 (eq. `\label{Phik}`, L390):
`Φ_k(x) := ‖x_k - x‖_S^2 + 2 ⟨u_k, x_k - x⟩ + L_{k-1} ‖y_{k-1} - x_{k-1}‖_S^2` for `k ≥ 1`. -/
noncomputable def detLyapunov (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq LSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) (x : H) : ℝ :=
  metricNorm S (detX S A B C M γSeq x₀ u₀ k - x) ^ 2 +
    2 * ⟪detU S A B C M γSeq x₀ u₀ k, detX S A B C M γSeq x₀ u₀ k - x⟫_ℝ +
    LSeq (k - 1) * metricNorm S
      (detY S A B C M γSeq x₀ u₀ (k - 1) - detX S A B C M γSeq x₀ u₀ (k - 1)) ^ 2

/-- Definitional unfolding of `detLyapunov`. -/
theorem detLyapunov_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq LSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) (x : H) :
    detLyapunov S A B C M γSeq LSeq x₀ u₀ k x =
      metricNorm S (detX S A B C M γSeq x₀ u₀ k - x) ^ 2 +
        2 * ⟪detU S A B C M γSeq x₀ u₀ k, detX S A B C M γSeq x₀ u₀ k - x⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (detY S A B C M γSeq x₀ u₀ (k - 1) - detX S A B C M γSeq x₀ u₀ (k - 1)) ^ 2 := by rfl

/-- Evaluation of `detLyapunov` at index `k + 1`. -/
@[simp] theorem detLyapunov_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq LSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) (x : H) :
    detLyapunov S A B C M γSeq LSeq x₀ u₀ (k + 1) x =
      metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - x) ^ 2 +
        2 * ⟪detU S A B C M γSeq x₀ u₀ (k + 1), detX S A B C M γSeq x₀ u₀ (k + 1) - x⟫_ℝ +
        LSeq k * metricNorm S
          (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) ^ 2 := by rfl

private theorem detLyapunov_lower_bound_core {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ}
    (hLipK : ∀ j : ℕ, IsMetricLipschitz S (LSeq j) (fun x ↦ γSeq j • M j x - S x))
    (hL_nonneg : ∀ j : ℕ, 0 ≤ LSeq j) (hL_lt_one : ∀ j : ℕ, LSeq j < 1)
    (x₀ u₀ x : H) {k : ℕ} (hk : 1 ≤ k) :
    (1 - LSeq (k - 1)) * metricNorm S (detX S A B C M γSeq x₀ u₀ k - x) ^ 2 ≤
        detLyapunov S A B C M γSeq LSeq x₀ u₀ k x ∧
      0 ≤ detLyapunov S A B C M γSeq LSeq x₀ u₀ k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, detLyapunov_succ]
  set dx := metricNorm S (detX S A B C M γSeq x₀ u₀ (m + 1) - x)
  set dy := metricNorm S (detY S A B C M γSeq x₀ u₀ m - detX S A B C M γSeq x₀ u₀ m)
  have hu_le : metricNorm (metricInv S) (detU S A B C M γSeq x₀ u₀ (m + 1)) ≤ LSeq m * dy := by
    rw [detU_succ]; exact (hLipK m).bound _ _
  have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS
    (detU S A B C M γSeq x₀ u₀ (m + 1)) (detX S A B C M γSeq x₀ u₀ (m + 1) - x)
  have hmul := mul_le_mul_of_nonneg_right hu_le
    (metricNorm_nonneg S (detX S A B C M γSeq x₀ u₀ (m + 1) - x))
  have hyoung : 0 ≤ LSeq m * (dy - dx) ^ 2 := mul_nonneg (hL_nonneg m) (sq_nonneg _)
  have hlow : (1 - LSeq m) * dx ^ 2 ≤ dx ^ 2 + 2 * ⟪detU S A B C M γSeq x₀ u₀ (m + 1),
      detX S A B C M γSeq x₀ u₀ (m + 1) - x⟫_ℝ + LSeq m * dy ^ 2 := by linarith [abs_le.mp habs]
  exact ⟨hlow, (mul_nonneg (sub_nonneg.mpr (hL_lt_one m).le) (sq_nonneg dx)).trans hlow⟩

/-- Lower bound and nonnegativity of `Φ_k(x)` (eq. `\label{12}`, L495–499): for all `x ∈ H` and
`k ≥ 1`, `(1 - L_{k-1}) ‖x_k - x‖_S^2 ≤ Φ_k(x)` and `0 ≤ Φ_k(x)`. -/
theorem detLyapunov_lower_bound {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ) (x₀ u₀ x : H) {k : ℕ} (hk : 1 ≤ k) :
    (1 - LSeq (k - 1)) * metricNorm S (detX S A B C M γSeq x₀ u₀ k - x) ^ 2 ≤
        detLyapunov S A B C M γSeq LSeq x₀ u₀ k x ∧
      0 ≤ detLyapunov S A B C M γSeq LSeq x₀ u₀ k x :=
  detLyapunov_lower_bound_core hAssump.mem_P hAssump.lipschitz_kernel
    hAssump.L_nonneg hAssump.L_lt_one x₀ u₀ x hk

private theorem metricNorm_detY_sub_sq {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    (A : H → Set H) (B C : H → H) (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ x : H) (k : ℕ) :
    metricNorm S (detY S A B C M γSeq x₀ u₀ k - x) ^ 2 =
      metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - x) ^ 2 +
        2 * γSeq k * ⟪detX S A B C M γSeq x₀ u₀ (k + 1) - x,
          B (detY S A B C M γSeq x₀ u₀ k) - B (detX S A B C M γSeq x₀ u₀ k)⟫_ℝ +
        (γSeq k) ^ 2 * metricNorm (metricInv S)
          (B (detY S A B C M γSeq x₀ u₀ k) - B (detX S A B C M γSeq x₀ u₀ k)) ^ 2 := by
  set dB := B (detY S A B C M γSeq x₀ u₀ k) - B (detX S A B C M γSeq x₀ u₀ k)
  have hy : detY S A B C M γSeq x₀ u₀ k - x =
      (detX S A B C M γSeq x₀ u₀ (k + 1) - x) + γSeq k • metricInv S dB := by
    simp only [detX_succ, dB, map_sub, smul_sub]; abel
  rw [hy, hS.metricNorm_add_sq, map_smul, apply_metricInv_self hS, real_inner_smul_right,
    metricNorm_smul, mul_pow, sq_abs, metricNorm_apply_metricInv hS]; ring

private theorem detLyapunov_step_core {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {B C : H → H} {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β₀ ρ₀ : ℝ}
    (hA_max : IsMaximalMonotone A)
    (hA_mono : ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y →
      ρ₀ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ)
    (hB_mono : IsMonotoneOperator B) (hB_lip : IsMetricLipschitz S μ B)
    (hC_three : ∀ x y z : H, -(β₀ / 4) * metricNorm S (z - x) ^ 2 ≤ ⟪C x - C y, z - y⟫_ℝ)
    (hLipK : ∀ j : ℕ, IsMetricLipschitz S (LSeq j) (fun x ↦ γSeq j • M j x - S x))
    (hL_nonneg : ∀ j : ℕ, 0 ≤ LSeq j) (hL_lt_one : ∀ j : ℕ, LSeq j < 1)
    (hγ_pos : ∀ j : ℕ, 0 < γSeq j)
    (x₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    {k : ℕ} (hk : 1 ≤ k) :
    detLyapunov S A B C M γSeq LSeq x₀ u₀ (k + 1) xStar +
        2 * γSeq k * ρ₀ * metricNorm S (detY S A B C M γSeq x₀ u₀ k - xStar) ^ 2 ≤
      detLyapunov S A B C M γSeq LSeq x₀ u₀ k xStar -
        (1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
          (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β₀ / 2) *
          metricNorm S (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) ^ 2 := by
  set xk := detX S A B C M γSeq x₀ u₀ k; set yk := detY S A B C M γSeq x₀ u₀ k
  set uk := detU S A B C M γSeq x₀ u₀ k; set xk1 := detX S A B C M γSeq x₀ u₀ (k + 1)
  set uk1 := detU S A B C M γSeq x₀ u₀ (k + 1); set γk := γSeq k
  have hγk : 0 < γk := hγ_pos k
  have hy_mem : M k xk - M k yk - (B xk + C xk) + γk⁻¹ • uk ∈ A yk := by
    have hmem := warpedResolvent_mem hS hA_max hγk (hL_lt_one k) (hLipK k)
      (M k xk - (B xk + C xk) + γk⁻¹ • uk)
    rw [← detY_def] at hmem; convert hmem using 1; abel
  have hmonoA := hA_mono hy_mem (mem_zeroSet_threeOpSum_iff.mp hxStar)
  have hvec_id : γk • ((M k xk - M k yk - (B xk + C xk) + γk⁻¹ • uk) - (-(B xStar + C xStar))) =
      (S xk - S yk) + (uk - uk1) - γk • (B xk - B xStar) - γk • (C xk - C xStar) := by
    rw [show uk1 = _ from detU_succ ..]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hγk.ne', one_smul]; abel
  have heq5 : 2 * γk * ρ₀ * metricNorm S (yk - xStar) ^ 2 ≤
      2 * ⟪S xk - S yk, yk - xStar⟫_ℝ + 2 * ⟪uk - uk1, yk - xStar⟫_ℝ -
        2 * γk * ⟪B xk - B xStar, yk - xStar⟫_ℝ -
        2 * γk * ⟪C xk - C xStar, yk - xStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hmonoA (by positivity : 0 ≤ 2 * γk)
    have hrhs : 2 * γk * ⟪(M k xk - M k yk - (B xk + C xk) + γk⁻¹ • uk) -
        (-(B xStar + C xStar)), yk - xStar⟫_ℝ =
        2 * ⟪γk • ((M k xk - M k yk - (B xk + C xk) + γk⁻¹ • uk) -
          (-(B xStar + C xStar))), yk - xStar⟫_ℝ := by rw [real_inner_smul_left]; ring
    rw [hrhs, hvec_id, inner_sub_left, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left] at hmul; linarith
  have heq7 : 2 * ⟪S xk - S yk, yk - xStar⟫_ℝ =
      metricNorm S (xk - xStar) ^ 2 - metricNorm S (xk1 - xStar) ^ 2 -
        2 * γk * ⟪xk1 - xStar, B yk - B xk⟫_ℝ -
        γk ^ 2 * metricNorm (metricInv S) (B yk - B xk) ^ 2 - metricNorm S (yk - xk) ^ 2 := by
    have hpol := hS.two_mul_metricInner_sub xk yk xStar
    rw [metricInner_def, map_sub, metricNorm_sub_comm S xk yk,
      metricNorm_detY_sub_sq hS A B C M γSeq x₀ u₀ xStar k] at hpol; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have hu_prev : metricNorm (metricInv S) uk ≤ LSeq (k - 1) * metricNorm S
      (detY S A B C M γSeq x₀ u₀ (k - 1) - detX S A B C M γSeq x₀ u₀ (k - 1)) := by
    have hkm : k - 1 = m := by omega
    rw [show uk = detU S A B C M γSeq x₀ u₀ (m + 1) by rw [← hm], hkm, detU_succ]
    exact (hLipK m).bound _ _
  have hu_curr : metricNorm (metricInv S) uk1 ≤ LSeq k * metricNorm S (yk - xk) := by
    rw [show uk1 = _ from detU_succ ..]; exact (hLipK k).bound _ _
  have heq8 : 2 * ⟪uk - uk1, yk - xStar⟫_ℝ ≤
      2 * ⟪uk, xk - xStar⟫_ℝ - 2 * ⟪uk1, xk1 - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S (detY S A B C M γSeq x₀ u₀ (k - 1) -
          detX S A B C M γSeq x₀ u₀ (k - 1)) ^ 2 +
        LSeq (k - 1) * metricNorm S (yk - xk) ^ 2 +
        2 * γk * LSeq k * μ * metricNorm S (yk - xk) ^ 2 := by
    have hsplit_u : ⟪uk - uk1, yk - xStar⟫_ℝ = ⟪uk, xk - xStar⟫_ℝ + ⟪uk, yk - xk⟫_ℝ -
        ⟪uk1, xk1 - xStar⟫_ℝ - γk * ⟪uk1, metricInv S (B yk - B xk)⟫_ℝ := by
      have hy1 : yk - xStar = (xk - xStar) + (yk - xk) := by abel
      have hy2 : yk - xStar = (xk1 - xStar) + γk • metricInv S (B yk - B xk) := by
        simp only [xk1, detX_succ, map_sub, smul_sub]; abel
      rw [inner_sub_left]
      conv_lhs => enter [1]; rw [hy1, inner_add_right]
      conv_lhs => enter [2]; rw [hy2, inner_add_right, real_inner_smul_right]
      ring
    have hterm1 : 2 * ⟪uk, yk - xk⟫_ℝ ≤ LSeq (k - 1) * metricNorm S
        (detY S A B C M γSeq x₀ u₀ (k - 1) - detX S A B C M γSeq x₀ u₀ (k - 1)) ^ 2 +
        LSeq (k - 1) * metricNorm S (yk - xk) ^ 2 := by
      have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS uk (yk - xk)
      have hmul := mul_le_mul_of_nonneg_right hu_prev (metricNorm_nonneg S (yk - xk))
      have hsq := mul_nonneg (hL_nonneg (k - 1)) (sq_nonneg (metricNorm S
        (detY S A B C M γSeq x₀ u₀ (k - 1) - detX S A B C M γSeq x₀ u₀ (k - 1)) -
        metricNorm S (yk - xk)))
      linarith [abs_le.mp habs]
    have hterm2 : -2 * γk * ⟪uk1, metricInv S (B yk - B xk)⟫_ℝ ≤
        2 * γk * LSeq k * μ * metricNorm S (yk - xk) ^ 2 := by
      have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS uk1
        (metricInv S (B yk - B xk))
      rw [metricNorm_apply_metricInv hS] at habs
      have hprod := mul_le_mul hu_curr (hB_lip.bound yk xk) (metricNorm_nonneg _ _)
        (mul_nonneg (hL_nonneg k) (metricNorm_nonneg _ _))
      have hmul := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (habs.trans hprod)) (by positivity : 0 ≤ 2 * γk)
      linarith
    linarith
  have heq6 : -2 * γk * ⟪C xk - C xStar, yk - xStar⟫_ℝ ≤
      (γk * β₀ / 2) * metricNorm S (yk - xk) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg (hC_three xk xStar yk))
      (by positivity : 0 ≤ 2 * γk)
    linarith
  have hB_comb : -2 * γk * ⟪B xk - B xStar, yk - xStar⟫_ℝ -
      2 * γk * ⟪xk1 - xStar, B yk - B xk⟫_ℝ -
      γk ^ 2 * metricNorm (metricInv S) (B yk - B xk) ^ 2 ≤
      γk ^ 2 * μ ^ 2 * metricNorm S (yk - xk) ^ 2 := by
    have hxk1_sub : xk1 - xStar = (yk - xStar) - γk • metricInv S (B yk - B xk) := by
      simp only [xk1, detX_succ, map_sub, smul_sub]; abel
    have hinv_sq : ⟪metricInv S (B yk - B xk), B yk - B xk⟫_ℝ =
        metricNorm (metricInv S) (B yk - B xk) ^ 2 := by
      rw [real_inner_comm, hS.metricInv.metricNorm_sq]
    have hsub_in : ⟪xk1 - xStar, B yk - B xk⟫_ℝ =
        ⟪yk - xStar, B yk - B xk⟫_ℝ - γk * metricNorm (metricInv S) (B yk - B xk) ^ 2 := by
      rw [hxk1_sub, inner_sub_left, real_inner_smul_left, hinv_sq]
    have hadd : ⟪B xk - B xStar, yk - xStar⟫_ℝ + ⟪yk - xStar, B yk - B xk⟫_ℝ =
        ⟪B yk - B xStar, yk - xStar⟫_ℝ := by
      have hc : ⟪yk - xStar, B yk - B xk⟫_ℝ = ⟪B yk - B xk, yk - xStar⟫_ℝ := real_inner_comm _ _
      rw [hc, ← inner_add_left]; congr 1; abel
    have hadd_γ := congrArg (2 * γk * ·) hadd
    simp only [mul_add] at hadd_γ
    have hB_mon : 0 ≤ 2 * γk * ⟪B yk - B xStar, yk - xStar⟫_ℝ :=
      mul_nonneg (by positivity) (hB_mono yk xStar)
    have hB_sq : metricNorm (metricInv S) (B yk - B xk) ^ 2 ≤
        μ ^ 2 * metricNorm S (yk - xk) ^ 2 := by
      nlinarith [hB_lip.bound yk xk, metricNorm_nonneg (metricInv S) (B yk - B xk),
        hB_lip.nonneg, metricNorm_nonneg S (yk - xk)]
    have hγB_sq := mul_le_mul_of_nonneg_left hB_sq (sq_nonneg γk)
    rw [hsub_in]; linarith
  rw [detLyapunov_succ, detLyapunov_def]; linarith

/-- Lemma 3.1 (`\label{lemma}`, eq. `\label{1}`, L394–400): under Assumption 3.1, for every
`xStar ∈ zer(A + B + C)` and every `k ≥ 1`, `Φ_{k+1}(xStar)` satisfies the one-step Lyapunov
descent inequality. -/
theorem detLyapunov_succ_le {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ) (x₀ u₀ : H)
    {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C)) {k : ℕ} (hk : 1 ≤ k) :
    detLyapunov S A B C M γSeq LSeq x₀ u₀ (k + 1) xStar ≤
      detLyapunov S A B C M γSeq LSeq x₀ u₀ k xStar -
        (1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
          (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β / 2) *
          metricNorm S (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) ^ 2 := by
  have hstep := detLyapunov_step_core hAssump.mem_P hAssump.maximalMonotone_A (ρ₀ := 0)
    (fun _ _ _ _ hu hv ↦ by
      simpa [real_inner_comm] using hAssump.maximalMonotone_A.isSetMonotone hu hv)
    hAssump.monotone_B hAssump.lipschitz_B
    (cocoercive_three_point_ineq hAssump.mem_P hAssump.cocoercive_C)
    hAssump.lipschitz_kernel hAssump.L_nonneg hAssump.L_lt_one hAssump.γSeq_pos x₀ u₀ hxStar hk
  linarith

/-- Sharp `C = 0` specialization of Lemma 3.1 (used in Remark 3.1(iii), L535, eq. `\eqref{11}`
L486): when `C = 0`, the cocoercivity penalty `γ_k β / 2` vanishes identically. -/
theorem detLyapunov_succ_le_zero_C {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {B : H → H} {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ : ℝ}
    (hA : IsMaximalMonotone A) (hB_mono : IsMonotoneOperator B)
    (hB_lip : IsMetricLipschitz S μ B)
    (hLipK : ∀ j : ℕ, IsMetricLipschitz S (LSeq j) (fun x ↦ γSeq j • M j x - S x))
    (hL_nonneg : ∀ j : ℕ, 0 ≤ LSeq j) (hL_lt_one : ∀ j : ℕ, LSeq j < 1)
    (hγ_pos : ∀ j : ℕ, 0 < γSeq j)
    (x₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B)))
    {k : ℕ} (hk : 1 ≤ k) :
    detLyapunov S A B (fun _ ↦ 0) M γSeq LSeq x₀ u₀ (k + 1) xStar ≤
      detLyapunov S A B (fun _ ↦ 0) M γSeq LSeq x₀ u₀ k xStar -
        (1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ - (γSeq k) ^ 2 * μ ^ 2) *
          metricNorm S (detY S A B (fun _ ↦ 0) M γSeq x₀ u₀ k -
            detX S A B (fun _ ↦ 0) M γSeq x₀ u₀ k) ^ 2 := by
  have hxStar' : xStar ∈ zeroSet (threeOpSum A B (fun _ ↦ 0)) := by rwa [threeOpSum_zero_C]
  have hstep := detLyapunov_step_core hS hA (ρ₀ := 0) (β₀ := 0)
    (fun _ _ _ _ hu hv ↦ by simpa [real_inner_comm] using hA.isSetMonotone hu hv)
    hB_mono hB_lip (fun _ _ _ ↦ by simp) hLipK hL_nonneg hL_lt_one hγ_pos x₀ u₀ hxStar' hk
  linarith

/-! ### Section 3.1: Residual `Δ_k` and Weak Convergence Theorem 3.1 -/

/-- Residual vector `Δ_k` in the proof of Theorem 3.1 (eq. `\label{delta}`, L516):
`Δ_k := M_k x_k - M_k y_k - ((B x_k + C x_k) - (B y_k + C y_k)) + γ_k⁻¹ u_k`. -/
noncomputable def detResidual (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) : H :=
  M k (detX S A B C M γSeq x₀ u₀ k) - M k (detY S A B C M γSeq x₀ u₀ k) -
    ((B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) -
      (B (detY S A B C M γSeq x₀ u₀ k) + C (detY S A B C M γSeq x₀ u₀ k))) +
    (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k

/-- Definitional unfolding of `detResidual`. -/
theorem detResidual_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) :
    detResidual S A B C M γSeq x₀ u₀ k =
      M k (detX S A B C M γSeq x₀ u₀ k) - M k (detY S A B C M γSeq x₀ u₀ k) -
        ((B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) -
          (B (detY S A B C M γSeq x₀ u₀ k) + C (detY S A B C M γSeq x₀ u₀ k))) +
        (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k := by rfl

/-- Graph inclusion `(y_k, Δ_k) ∈ gra(A + B + C)` (L518) under Assumption 3.1. -/
theorem detResidual_mem_threeOpSum {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ) (x₀ u₀ : H) (k : ℕ) :
    detResidual S A B C M γSeq x₀ u₀ k ∈
      threeOpSum A B C (detY S A B C M γSeq x₀ u₀ k) := by
  rw [mem_threeOpSum_iff, detResidual_def]
  convert detY_inclusion hAssump x₀ u₀ k using 1; abel

private theorem weak_convergence_core {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {B C : H → H} {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β₀ γ : ℝ}
    (hA : IsMaximalMonotone A) (hB_mono : IsMonotoneOperator B)
    (hB_lip : IsMetricLipschitz S μ B) (hC_lip : IsMetricLipschitz S β₀ C)
    (hC_three : ∀ x y z : H, -(β₀ / 4) * metricNorm S (z - x) ^ 2 ≤ ⟪C x - C y, z - y⟫_ℝ)
    (hMaxSum : IsMaximalMonotone (threeOpSum A B C))
    (hSol : (zeroSet (threeOpSum A B C)).Nonempty)
    (hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γSeq k • M k x - S x))
    (hL_nonneg : ∀ k : ℕ, 0 ≤ LSeq k) (hL_lt_one : ∀ k : ℕ, LSeq k < 1)
    (hγ_pos : 0 < γ) (hγ_ge : ∀ k : ℕ, γ ≤ γSeq k)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k →
      ε ≤ 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
        (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β₀ / 2)
    (x₀ u₀ : H) :
    Tendsto (fun k ↦ detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k)
        atTop (𝓝 0) ∧
      ∃ xBar ∈ zeroSet (threeOpSum A B C),
        Tendsto (fun k ↦ toWeakSpace ℝ H (detX S A B C M γSeq x₀ u₀ k))
          atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  obtain ⟨ε, hε, hε_le⟩ := hStep
  have hγSeq_pos : ∀ k, 0 < γSeq k := fun k ↦ hγ_pos.trans_le (hγ_ge k)
  have hPhi_step : ∀ {z : H}, z ∈ zeroSet (threeOpSum A B C) → ∀ k : ℕ, 1 ≤ k →
      detLyapunov S A B C M γSeq LSeq x₀ u₀ (k + 1) z +
        ε * metricNorm S (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) ^ 2 ≤
      detLyapunov S A B C M γSeq LSeq x₀ u₀ k z := fun hz k hk ↦ by
    have hd := detLyapunov_step_core hS hA (ρ₀ := 0)
      (fun _ _ _ _ hu hv ↦ by simpa [real_inner_comm] using hA.isSetMonotone hu hv)
      hB_mono hB_lip hC_three hLipK hL_nonneg hL_lt_one hγSeq_pos x₀ u₀ hz hk
    have hcoef := mul_le_mul_of_nonneg_right (hε_le k hk)
      (sq_nonneg (metricNorm S (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k)))
    linarith
  have hPhi_anti : ∀ {z : H}, z ∈ zeroSet (threeOpSum A B C) →
      Antitone (fun n ↦ detLyapunov S A B C M γSeq LSeq x₀ u₀ (n + 1) z) := fun hz ↦
    antitone_nat_of_succ_le fun n ↦ by
      have hs := hPhi_step hz (n + 1) (Nat.le_add_left 1 n)
      linarith [mul_nonneg hε.le (sq_nonneg (metricNorm S
        (detY S A B C M γSeq x₀ u₀ (n + 1) - detX S A B C M γSeq x₀ u₀ (n + 1))))]
  have hPhi_conv : ∀ {z : H}, z ∈ zeroSet (threeOpSum A B C) → ∃ l : ℝ, 0 ≤ l ∧
      Tendsto (fun n ↦ detLyapunov S A B C M γSeq LSeq x₀ u₀ (n + 1) z) atTop (𝓝 l) :=
    fun {z} hz ↦ by
    have hnn : ∀ n, 0 ≤ detLyapunov S A B C M γSeq LSeq x₀ u₀ (n + 1) z := fun n ↦
      (detLyapunov_lower_bound_core hS hLipK hL_nonneg hL_lt_one x₀ u₀ _ (Nat.le_add_left 1 n)).2
    exact ⟨_, le_ciInf hnn, tendsto_atTop_ciInf (hPhi_anti hz)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩⟩
  rcases hSol with ⟨xStar, hxStar⟩
  obtain ⟨l₀, -, hl₀⟩ := hPhi_conv hxStar
  have hdiff_S_tendsto : Tendsto
      (fun k ↦ metricNorm S (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k))
      atTop (𝓝 0) := by
    have hsq_succ : Tendsto (fun n ↦ metricNorm S
        (detY S A B C M γSeq x₀ u₀ (n + 1) - detX S A B C M γSeq x₀ u₀ (n + 1)) ^ 2)
        atTop (𝓝 0) := by
      have hsub := (hl₀.sub (hl₀.comp (tendsto_add_atTop_nat 1))).div_const ε
      rw [sub_self, zero_div] at hsub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
        (fun _ ↦ sq_nonneg _) fun n ↦ ?_
      dsimp only [Function.comp_apply]; rw [le_div_iff₀ hε]
      linarith [hPhi_step hxStar (n + 1) (Nat.le_add_left 1 n)]
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_succ
    rw [Real.sqrt_zero] at hrt
    exact (tendsto_add_atTop_iff_nat 1).mp
      (hrt.congr fun _ ↦ Real.sqrt_sq (metricNorm_nonneg _ _))
  obtain ⟨_, C₂, _, hC₂, hEqS⟩ := hS.norm_equiv
  have hdiff_tendsto : Tendsto
      (fun k ↦ detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdiv := hdiff_S_tendsto.div_const C₂; rw [zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ norm_nonneg _) fun k ↦ (le_div_iff₀ hC₂).mpr ?_
    linarith [(hEqS (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k)).1]
  refine ⟨hdiff_tendsto, ?_⟩
  have hlim_z : ∀ z ∈ zeroSet (threeOpSum A B C),
      ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (detX S A B C M γSeq x₀ u₀ k - z))
        atTop (𝓝 l) := fun z hz ↦ by
    obtain ⟨lz, -, hlz⟩ := hPhi_conv hz
    have hε_one_minus : ∀ n : ℕ, ε ≤ 1 - LSeq n := fun n ↦ by
      have hs := hε_le (n + 1) (Nat.le_add_left 1 n)
      have hγn := hγSeq_pos (n + 1); have hLn := hL_nonneg (n + 1)
      have hμn := hB_lip.nonneg; have hβn := hC_lip.nonneg
      have h2 : 0 ≤ 2 * γSeq (n + 1) * LSeq (n + 1) * μ := by positivity
      have h3 : 0 ≤ (γSeq (n + 1)) ^ 2 * μ ^ 2 := by positivity
      have h4 : 0 ≤ γSeq (n + 1) * β₀ / 2 := by positivity
      rw [Nat.add_sub_cancel] at hs; linarith
    set Φ₁ := detLyapunov S A B C M γSeq LSeq x₀ u₀ 1 z
    set R := Real.sqrt (Φ₁ / ε)
    have hbdd_z : ∀ n : ℕ,
        metricNorm S (detX S A B C M γSeq x₀ u₀ (n + 1) - z) ≤ R := fun n ↦ by
      have hle_Φ₁ : detLyapunov S A B C M γSeq LSeq x₀ u₀ (n + 1) z ≤ Φ₁ :=
        (hPhi_anti hz) (Nat.zero_le n)
      have hlow := (detLyapunov_lower_bound_core hS (A := A) (B := B) (C := C)
        hLipK hL_nonneg hL_lt_one x₀ u₀ z (Nat.le_add_left 1 n)).1
      rw [Nat.add_sub_cancel] at hlow
      have hsq_le : ε * metricNorm S (detX S A B C M γSeq x₀ u₀ (n + 1) - z) ^ 2 ≤ Φ₁ :=
        (mul_le_mul_of_nonneg_right (hε_one_minus n) (sq_nonneg _)).trans (hlow.trans hle_Φ₁)
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hε).mpr (by linarith))
    have hinner_zero : Tendsto (fun n ↦ 2 * ⟪detU S A B C M γSeq x₀ u₀ (n + 1),
        detX S A B C M γSeq x₀ u₀ (n + 1) - z⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmaj := hdiff_S_tendsto.const_mul (2 * R); rw [mul_zero] at hmaj
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS
        (detU S A B C M γSeq x₀ u₀ (n + 1)) (detX S A B C M γSeq x₀ u₀ (n + 1) - z)
      have hu_le : metricNorm (metricInv S) (detU S A B C M γSeq x₀ u₀ (n + 1)) ≤
          metricNorm S (detY S A B C M γSeq x₀ u₀ n - detX S A B C M γSeq x₀ u₀ n) := by
        rw [detU_succ]
        exact ((hLipK n).bound _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right (hL_lt_one n).le (metricNorm_nonneg _ _))
      have hprod := mul_le_mul hu_le (hbdd_z n) (metricNorm_nonneg _ _) (metricNorm_nonneg _ _)
      linarith
    have hL_term_zero : Tendsto (fun n ↦ LSeq n * metricNorm S
        (detY S A B C M γSeq x₀ u₀ n - detX S A B C M γSeq x₀ u₀ n) ^ 2) atTop (𝓝 0) := by
      have hsq0 := hdiff_S_tendsto.pow 2; rw [zero_pow (by decide)] at hsq0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq0
        (fun n ↦ mul_nonneg (hL_nonneg n) (sq_nonneg _)) fun n ↦ ?_
      simpa using mul_le_mul_of_nonneg_right (hL_lt_one n).le (sq_nonneg _)
    have hsub := (hlz.sub hinner_zero).sub hL_term_zero; simp only [sub_zero] at hsub
    have hsq_lim : Tendsto (fun n ↦ metricNorm S (detX S A B C M γSeq x₀ u₀ (n + 1) - z) ^ 2)
        atTop (𝓝 lz) := hsub.congr fun n ↦ by rw [detLyapunov_succ]; ring
    have hrt := (Real.continuous_sqrt.tendsto lz).comp hsq_lim
    exact ⟨Real.sqrt lz, (tendsto_add_atTop_iff_nat 1).mp
      (hrt.congr fun _ ↦ Real.sqrt_sq (metricNorm_nonneg _ _))⟩
  have hΔ_mem : ∀ k : ℕ, (detY S A B C M γSeq x₀ u₀ k, detResidual S A B C M γSeq x₀ u₀ k) ∈
      graph (threeOpSum A B C) := fun k ↦ by
    change detResidual S A B C M γSeq x₀ u₀ k ∈ threeOpSum A B C (detY S A B C M γSeq x₀ u₀ k)
    rw [mem_threeOpSum_iff, detResidual_def]
    have hmem := warpedResolvent_mem hS hA (hγSeq_pos k) (hL_lt_one k) (hLipK k)
      (M k (detX S A B C M γSeq x₀ u₀ k) -
        (B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) +
        (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k)
    rw [← detY_def] at hmem; convert hmem using 1; abel
  have hΔ_tendsto : Tendsto (detResidual S A B C M γSeq x₀ u₀) atTop (𝓝 0) := by
    have hΔ_Sinv : Tendsto (fun n ↦
        metricNorm (metricInv S) (detResidual S A B C M γSeq x₀ u₀ (n + 1))) atTop (𝓝 0) := by
      have hmaj := ((hdiff_S_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul
        (2 * γ⁻¹ + (μ + β₀))).add (hdiff_S_tendsto.const_mul γ⁻¹)
      simp only [mul_zero, add_zero] at hmaj
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
        (fun _ ↦ metricNorm_nonneg _ _) fun n ↦ ?_
      dsimp only [Function.comp_apply]
      set xk := detX S A B C M γSeq x₀ u₀ (n + 1); set yk := detY S A B C M γSeq x₀ u₀ (n + 1)
      have hLipM := warpedKernel_isMetricLipschitz hS hγ_pos (hγ_ge (n + 1))
        (hL_lt_one (n + 1)) (hLipK (n + 1))
      have h1 : metricNorm (metricInv S) (M (n + 1) xk - M (n + 1) yk) ≤
          2 * γ⁻¹ * metricNorm S (yk - xk) := by
        rw [metricNorm_sub_comm S yk xk]; exact hLipM.bound xk yk
      have h2 : metricNorm (metricInv S) (-((B xk + C xk) - (B yk + C yk))) ≤
          (μ + β₀) * metricNorm S (yk - xk) := by
        rw [metricNorm_neg, metricNorm_sub_comm S yk xk]
        exact (hB_lip.add hS hC_lip).bound xk yk
      have h3 : metricNorm (metricInv S)
          ((γSeq (n + 1))⁻¹ • detU S A B C M γSeq x₀ u₀ (n + 1)) ≤
          γ⁻¹ * metricNorm S (detY S A B C M γSeq x₀ u₀ n - detX S A B C M γSeq x₀ u₀ n) := by
        rw [metricNorm_smul, abs_of_pos (inv_pos.mpr (hγSeq_pos (n + 1))), detU_succ]
        refine mul_le_mul (inv_anti₀ hγ_pos (hγ_ge (n + 1))) ?_
          (metricNorm_nonneg _ _) (inv_pos.mpr hγ_pos).le
        exact ((hLipK n).bound _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right (hL_lt_one n).le (metricNorm_nonneg _ _))
      have hrew : detResidual S A B C M γSeq x₀ u₀ (n + 1) =
          ((M (n + 1) xk - M (n + 1) yk) + (-((B xk + C xk) - (B yk + C yk)))) +
            (γSeq (n + 1))⁻¹ • detU S A B C M γSeq x₀ u₀ (n + 1) := by rw [detResidual_def]; abel
      have htri : metricNorm (metricInv S) (detResidual S A B C M γSeq x₀ u₀ (n + 1)) ≤
          metricNorm (metricInv S) (M (n + 1) xk - M (n + 1) yk) +
            metricNorm (metricInv S) (-((B xk + C xk) - (B yk + C yk))) +
            metricNorm (metricInv S) ((γSeq (n + 1))⁻¹ • detU S A B C M γSeq x₀ u₀ (n + 1)) := by
        rw [hrew]
        exact (hS.metricInv.metricNorm_add_le _ _).trans
          (add_le_add_left (hS.metricInv.metricNorm_add_le _ _) _)
      linarith
    obtain ⟨_, C_inv, _, hC_inv, hEqInv⟩ := hS.metricInv.norm_equiv
    have hdiv := hΔ_Sinv.div_const C_inv; rw [zero_div] at hdiv
    have hnorm_succ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ norm_nonneg _) fun n ↦ (le_div_iff₀ hC_inv).mpr (by
        linarith [(hEqInv (detResidual S A B C M γSeq x₀ u₀ (n + 1))).1])
    exact tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_add_atTop_iff_nat 1).mp hnorm_succ)
  refine opial_weak_convergence_metricNorm hS ⟨xStar, hxStar⟩ hlim_z fun φ hφ z hweak_x ↦ ?_
  have hweak_y : Tendsto (fun n ↦ toWeakSpace ℝ H (detY S A B C M γSeq x₀ u₀ (φ n)))
      atTop (𝓝 (toWeakSpace ℝ H z)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    have hx_f := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_x) f
    have hd_f := (f.continuous.tendsto 0).comp (hdiff_tendsto.comp hφ.tendsto_atTop)
    rw [map_zero] at hd_f
    have hsum := hx_f.add hd_f; rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by
      change f (detX S A B C M γSeq x₀ u₀ (φ n)) +
        f (detY S A B C M γSeq x₀ u₀ (φ n) - detX S A B C M γSeq x₀ u₀ (φ n)) =
        f (detY S A B C M γSeq x₀ u₀ (φ n))
      rw [← map_add, add_sub_cancel]
  exact graph_weak_strong_seq_closed hMaxSum
    (fun n ↦ hΔ_mem (φ n)) hweak_y (hΔ_tendsto.comp hφ.tendsto_atTop)

/-- Asymptotic regularity `y_k - x_k → 0` in Theorem 3.1 (L508): under Assumption 3.1 and uniform
step-size margin `ε > 0` in eq. `\label{11}`, `detY_k - detX_k → 0` strongly in `H`. -/
theorem detY_sub_detX_tendsto_zero {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k →
      ε ≤ 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
        (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β / 2)
    (x₀ u₀ : H) :
    Tendsto (fun k ↦ detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) atTop (𝓝 0) :=
  (weak_convergence_core hAssump.mem_P hAssump.maximalMonotone_A hAssump.monotone_B
    hAssump.lipschitz_B (hAssump.cocoercive_C.isMetricLipschitz hAssump.mem_P)
    (cocoercive_three_point_ineq hAssump.mem_P hAssump.cocoercive_C)
    (isMaximalMonotone_threeOpSum hAssump.mem_P hAssump.maximalMonotone_A hAssump.monotone_B
      hAssump.lipschitz_B hAssump.cocoercive_C)
    hAssump.nonempty_sol hAssump.lipschitz_kernel hAssump.L_nonneg hAssump.L_lt_one
    hAssump.γ_pos hAssump.γ_ge hStep x₀ u₀).1

/-- Theorem 3.1 (`\label{theorem1}`, L480–490): under Assumption 3.1 and uniform step-size
condition eq. `\label{11}`, `{x_k}` generated by Algorithm 3.1 converges weakly to a point in
`zer(A + B + C)`. -/
theorem detX_weak_convergence {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k →
      ε ≤ 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
        (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β / 2)
    (x₀ u₀ : H) :
    ∃ xBar ∈ zeroSet (threeOpSum A B C),
      Tendsto (fun k ↦ toWeakSpace ℝ H (detX S A B C M γSeq x₀ u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) :=
  (weak_convergence_core hAssump.mem_P hAssump.maximalMonotone_A hAssump.monotone_B
    hAssump.lipschitz_B (hAssump.cocoercive_C.isMetricLipschitz hAssump.mem_P)
    (cocoercive_three_point_ineq hAssump.mem_P hAssump.cocoercive_C)
    (isMaximalMonotone_threeOpSum hAssump.mem_P hAssump.maximalMonotone_A hAssump.monotone_B
      hAssump.lipschitz_B hAssump.cocoercive_C)
    hAssump.nonempty_sol hAssump.lipschitz_kernel hAssump.L_nonneg hAssump.L_lt_one
    hAssump.γ_pos hAssump.γ_ge hStep x₀ u₀).2

/-! ### Remark 3.1(i)–(iv): Algorithmic Reductions and Four-Operator Splitting -/

private theorem isMetricLipschitz_zero_op (S : H →L[ℝ] H) :
    IsMetricLipschitz S 0 (fun _ : H ↦ 0) :=
  isMetricLipschitz_iff.mpr ⟨le_rfl, fun _ _ ↦ by simp⟩

private theorem isMetricLipschitz_smul_inv_id {γk : ℝ} (hγk : 0 < γk) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ H) 0
      (fun x : H ↦ γk • (γk⁻¹ • x) - ContinuousLinearMap.id ℝ H x) :=
  isMetricLipschitz_iff.mpr ⟨le_rfl, fun _ _ ↦ by simp [smul_smul, mul_inv_cancel₀ hγk.ne']⟩

/-- Remark 3.1(i) step reduction (L531, eq. `\eqref{maincite}`): when `B = 0`, `x_{k+1} = y_k`. -/
theorem detX_succ_zero_B (S : H →L[ℝ] H) (A : H → Set H) (C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) :
    detX S A (fun _ ↦ 0) C M γSeq x₀ u₀ (k + 1) = detY S A (fun _ ↦ 0) C M γSeq x₀ u₀ k := by
  simp [detX_succ]

/-- Remark 3.1(i) weak convergence (L531): when `B = 0` (`μ = 0`), Algorithm 3.1 converges weakly
to a zero of `A + C` under `1 - L_{k-1} - L_k - γ_k β / 2 ≥ ε`. -/
theorem detX_weak_convergence_zero_B {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {C : H → H} {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {β γ : ℝ}
    (hA : IsMaximalMonotone A) (hC : IsMetricCocoercive S β C)
    (hSol : (zeroSet (opAdd A (ofFun C))).Nonempty)
    (hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γSeq k • M k x - S x))
    (hL_nonneg : ∀ k : ℕ, 0 ≤ LSeq k) (hL_lt_one : ∀ k : ℕ, LSeq k < 1)
    (hγ_pos : 0 < γ) (hγ_ge : ∀ k : ℕ, γ ≤ γSeq k)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k → ε ≤ 1 - LSeq (k - 1) - LSeq k - γSeq k * β / 2)
    (x₀ u₀ : H) :
    ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (detX S A (fun _ ↦ 0) C M γSeq x₀ u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hAssump : Assumption3_1 S A (fun _ ↦ 0) C M γSeq LSeq 0 β γ :=
    ⟨hS, hA, fun _ _ ↦ by simp, isMetricLipschitz_zero_op S, hC,
      by rwa [threeOpSum_zero_B], hLipK, hL_nonneg, hL_lt_one, hγ_pos, hγ_ge⟩
  obtain ⟨ε, hε, hε_le⟩ := hStep
  have hconv := detX_weak_convergence hAssump
    ⟨ε, hε, fun k hk ↦ by have := hε_le k hk; linarith⟩ x₀ u₀
  rwa [threeOpSum_zero_B] at hconv

/-- Remark 3.1(ii) momentum vanishing (L533): when `S = Id` and `M_k = γ_k⁻¹ Id`, `u_k = 0` for
all `k ≥ 1`. -/
theorem detU_eq_zero_of_smul_id (A : H → Set H) (B C : H → H)
    {γSeq : ℕ → ℝ} (hγ : ∀ j : ℕ, 0 < γSeq j) (x₀ u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    detU (ContinuousLinearMap.id ℝ H) A B C (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [detU_succ]; simp [smul_smul, mul_inv_cancel₀ (hγ m).ne']

/-- Remark 3.1(ii) FBHF resolvent reduction (L533, eq. `\eqref{FBHF}`): when `S = Id` and
`M_k = γ_k⁻¹ Id`, `y_k = J_{γ_k A}(x_k - γ_k (B x_k + C x_k))` for all `k ≥ 1`. -/
theorem detY_eq_resolvent_of_smul_id {A : H → Set H} (hA : IsMaximalMonotone A)
    (B C : H → H) {γSeq : ℕ → ℝ} (hγ : ∀ j : ℕ, 0 < γSeq j) (x₀ u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    let xk := detX (ContinuousLinearMap.id ℝ H) A B C (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀ k
    detY (ContinuousLinearMap.id ℝ H) A B C (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀ k =
      resolvent A (γSeq k) (xk - γSeq k • (B xk + C xk)) := by
  dsimp only
  rw [detY_def, detU_eq_zero_of_smul_id A B C hγ x₀ u₀ hk, smul_zero, add_zero,
    warpedResolvent_smul_id_eq_resolvent hA (hγ k), smul_sub, smul_smul,
    mul_inv_cancel₀ (hγ k).ne', one_smul]

/-- Remark 3.1(ii) FBHF weak convergence (L533–534): when `S = Id` and `M_k = γ_k⁻¹ Id`,
Algorithm 3.1 converges weakly to a zero of `A + B + C` under `2 γ_k^2 μ^2 + γ_k β ≤ 2 - ε`. -/
theorem detX_weak_convergence_fbhf {A : H → Set H} {B C : H → H} {γSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hA : IsMaximalMonotone A) (hB_mono : IsMonotoneOperator B)
    (hB_lip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) μ B)
    (hC : IsMetricCocoercive (ContinuousLinearMap.id ℝ H) β C)
    (hSol : (zeroSet (threeOpSum A B C)).Nonempty)
    (hγ_pos : 0 < γ) (hγ_ge : ∀ k : ℕ, γ ≤ γSeq k)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k → 2 * (γSeq k) ^ 2 * μ ^ 2 + γSeq k * β ≤ 2 - ε)
    (x₀ u₀ : H) :
    ∃ xBar ∈ zeroSet (threeOpSum A B C),
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (detX (ContinuousLinearMap.id ℝ H) A B C (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hAssump : Assumption3_1 (ContinuousLinearMap.id ℝ H) A B C
      (fun j x ↦ (γSeq j)⁻¹ • x) γSeq (fun _ ↦ 0) μ β γ :=
    ⟨isStronglyPositiveSelfAdjoint_id, hA, hB_mono, hB_lip, hC, hSol,
      fun k ↦ isMetricLipschitz_smul_inv_id (hγ_pos.trans_le (hγ_ge k)),
      fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, hγ_pos, hγ_ge⟩
  obtain ⟨ε, hε, hε_le⟩ := hStep
  exact detX_weak_convergence hAssump
    ⟨ε / 2, half_pos hε, fun k hk ↦ by have := hε_le k hk; linarith⟩ x₀ u₀

/-- Remark 3.1(iii) Tseng FBF step reduction (L535): when `C = 0`, `S = Id`, and `M_k = γ_k⁻¹ Id`,
`(y_k, x_{k+1})` reduces for `k ≥ 1` to Tseng's forward-backward-forward iteration. -/
theorem detY_and_detX_tseng_fbf {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {γSeq : ℕ → ℝ} (hγ : ∀ j : ℕ, 0 < γSeq j) (x₀ u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    let xSeq := detX (ContinuousLinearMap.id ℝ H) A B (fun _ ↦ 0)
      (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀
    let ySeq := detY (ContinuousLinearMap.id ℝ H) A B (fun _ ↦ 0)
      (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀
    ySeq k = resolvent A (γSeq k) (xSeq k - γSeq k • B (xSeq k)) ∧
      xSeq (k + 1) = ySeq k - γSeq k • B (ySeq k) + γSeq k • B (xSeq k) := by
  refine ⟨?_, by simp [detX_succ]⟩
  simpa [add_zero] using detY_eq_resolvent_of_smul_id hA B (fun _ ↦ 0) hγ x₀ u₀ hk

/-- Remark 3.1(iii) Tseng FBF weak convergence (L535, eq. `\eqref{11}` L486): when `C = 0`,
`S = Id`, and `M_k = γ_k⁻¹ Id`, `{x_k}` converges weakly to a zero of `A + B` under
`γ_k^2 μ^2 ≤ 1 - ε`. -/
theorem detX_weak_convergence_tseng_fbf {A : H → Set H} {B : H → H} {γSeq : ℕ → ℝ} {μ γ : ℝ}
    (hA : IsMaximalMonotone A) (hB_mono : IsMonotoneOperator B)
    (hB_lip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) μ B)
    (hSol : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ_pos : 0 < γ) (hγ_ge : ∀ k : ℕ, γ ≤ γSeq k)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k → (γSeq k) ^ 2 * μ ^ 2 ≤ 1 - ε)
    (x₀ u₀ : H) :
    ∃ xBar ∈ zeroSet (opAdd A (ofFun B)),
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (detX (ContinuousLinearMap.id ℝ H) A B (fun _ ↦ 0)
          (fun j x ↦ (γSeq j)⁻¹ • x) γSeq x₀ u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hC1 : IsMetricCocoercive (ContinuousLinearMap.id ℝ H) 1 (fun _ : H ↦ 0) :=
    isMetricCocoercive_iff.mpr ⟨zero_lt_one, fun _ _ ↦ by simp⟩
  have hMaxSum := isMaximalMonotone_threeOpSum isStronglyPositiveSelfAdjoint_id hA hB_mono
    hB_lip hC1
  have hSol' : (zeroSet (threeOpSum A B (fun _ ↦ 0))).Nonempty := by rwa [threeOpSum_zero_C]
  obtain ⟨ε, hε, hε_le⟩ := hStep
  have hconv := (weak_convergence_core isStronglyPositiveSelfAdjoint_id hA hB_mono hB_lip
    (isMetricLipschitz_zero_op _) (fun _ _ _ ↦ by simp) hMaxSum hSol'
    (fun k ↦ isMetricLipschitz_smul_inv_id (hγ_pos.trans_le (hγ_ge k)))
    (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) hγ_pos hγ_ge
    ⟨ε, hε, fun k hk ↦ by have := hε_le k hk; linarith⟩ x₀ u₀).2
  rwa [threeOpSum_zero_C] at hconv

/-- Remark 3.1(iv) kernel Lipschitzness (L548): for `M_k(x) = γ⁻¹ x - A₂ x` with `γ > 0` and
`A₂` `L`-Lipschitz, `γ M_k - Id` is `(γ L)`-Lipschitz. -/
theorem fourOp_kernel_isMetricLipschitz {A₂ : H → H} {γ L : ℝ} (hγ : 0 < γ)
    (hA₂_lip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) L A₂) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ H) (γ * L)
      (fun x ↦ γ • (γ⁻¹ • x - A₂ x) - x) := by
  refine isMetricLipschitz_iff.mpr ⟨mul_nonneg hγ.le hA₂_lip.nonneg, fun x y ↦ ?_⟩
  have hid : ∀ z : H, γ • (γ⁻¹ • z - A₂ z) - z = -(γ • A₂ z) := fun z ↦ by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]; abel
  have hsub : -(γ • A₂ x) - -(γ • A₂ y) = -(γ • (A₂ x - A₂ y)) := by rw [smul_sub]; abel
  rw [hid x, hid y, hsub, metricNorm_neg, metricNorm_smul, abs_of_pos hγ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA₂_lip.bound x y) hγ.le

/-- Remark 3.1(iv) resolvent reduction (eq. `\label{4operator}`, L543): when `A = A₁ + A₂`,
`S = Id`, `γ_k ≡ γ`, `M_k = γ⁻¹ Id - A₂`, and `γ L < 1`, for every `k ≥ 1`,
`y_k = J_{γ A₁}(x_k - γ A₂ x_k - γ B x_k - γ C x_k - γ (A₂ y_{k-1} - A₂ x_{k-1}))`. -/
theorem fourOp_detY_succ_eq_resolvent {A₁ : H → Set H} {A₂ B C : H → H} {γ L : ℝ}
    (hA₁ : IsMaximalMonotone A₁)
    (hA₂_lip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) L A₂)
    (hA_max : IsMaximalMonotone (opAdd A₁ (ofFun A₂)))
    (hγ : 0 < γ) (hγL : γ * L < 1) (x₀ u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    let xSeq := detX (ContinuousLinearMap.id ℝ H) (opAdd A₁ (ofFun A₂)) B C
      (fun _ x ↦ γ⁻¹ • x - A₂ x) (fun _ ↦ γ) x₀ u₀
    let ySeq := detY (ContinuousLinearMap.id ℝ H) (opAdd A₁ (ofFun A₂)) B C
      (fun _ x ↦ γ⁻¹ • x - A₂ x) (fun _ ↦ γ) x₀ u₀
    ySeq k = resolvent A₁ γ (xSeq k - γ • A₂ (xSeq k) - γ • B (xSeq k) - γ • C (xSeq k) -
      γ • (A₂ (ySeq (k - 1)) - A₂ (xSeq (k - 1)))) := by
  intro xSeq ySeq
  set uSeq := detU (ContinuousLinearMap.id ℝ H) (opAdd A₁ (ofFun A₂)) B C
    (fun _ x ↦ γ⁻¹ • x - A₂ x) (fun _ ↦ γ) x₀ u₀
  set w := xSeq k - γ • A₂ (xSeq k) - γ • B (xSeq k) - γ • C (xSeq k) -
    γ • (A₂ (ySeq (k - 1)) - A₂ (xSeq (k - 1)))
  have huk : γ⁻¹ • uSeq k = -(A₂ (ySeq (k - 1)) - A₂ (xSeq (k - 1))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, show uSeq (m + 1) = detU _ _ _ _ _ _ _ _ (m + 1) from rfl, detU_succ]
    simp only [ContinuousLinearMap.id_apply, smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne',
      inv_mul_cancel₀ hγ.ne', one_smul]; abel
  rw [show ySeq k = _ from detY_def .., eq_comm, eq_warpedResolvent_iff
    isStronglyPositiveSelfAdjoint_id hA_max hγ hγL (fourOp_kernel_isMetricLipschitz hγ hA₂_lip)]
  have hz : (γ⁻¹ • xSeq k - A₂ (xSeq k)) - (B (xSeq k) + C (xSeq k)) + γ⁻¹ • uSeq k -
      (γ⁻¹ • resolvent A₁ γ w - A₂ (resolvent A₁ γ w)) =
      γ⁻¹ • (w - resolvent A₁ γ w) + A₂ (resolvent A₁ γ w) := by
    rw [huk]; simp only [w, smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]; abel
  rw [hz, mem_opAdd_iff]
  exact ⟨_, hA₁.sub_resolvent_mem hγ w, _, mem_ofFun_iff.mpr rfl, rfl⟩

/-- Remark 3.1(iv) four-operator weak convergence (L548–553): weak convergence of the four-operator
splitting scheme to a zero of `(A₁ + A₂) + B + C`. -/
theorem fourOp_weak_convergence {A₁ : H → Set H} {A₂ B C : H → H} {γ L μ β : ℝ}
    (hA₂_lip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) L A₂)
    (hA_max : IsMaximalMonotone (opAdd A₁ (ofFun A₂)))
    (hB_mono : IsMonotoneOperator B)
    (hB_lip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) μ B)
    (hC : IsMetricCocoercive (ContinuousLinearMap.id ℝ H) β C)
    (hSol : (zeroSet (threeOpSum (opAdd A₁ (ofFun A₂)) B C)).Nonempty)
    (hγ : 0 < γ) (hγL : γ * L < 1)
    (hStep : ∃ ε > 0, ε ≤ 1 - 2 * γ * L - 2 * γ ^ 2 * L * μ - γ ^ 2 * μ ^ 2 - γ * β / 2)
    (x₀ u₀ : H) :
    ∃ xBar ∈ zeroSet (threeOpSum (opAdd A₁ (ofFun A₂)) B C),
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (detX (ContinuousLinearMap.id ℝ H) (opAdd A₁ (ofFun A₂)) B C
          (fun _ x ↦ γ⁻¹ • x - A₂ x) (fun _ ↦ γ) x₀ u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hAssump : Assumption3_1 (ContinuousLinearMap.id ℝ H) (opAdd A₁ (ofFun A₂)) B C
      (fun _ x ↦ γ⁻¹ • x - A₂ x) (fun _ ↦ γ) (fun _ ↦ γ * L) μ β γ :=
    ⟨isStronglyPositiveSelfAdjoint_id, hA_max, hB_mono, hB_lip, hC, hSol,
      fun _ ↦ fourOp_kernel_isMetricLipschitz hγ hA₂_lip,
      fun _ ↦ mul_nonneg hγ.le hA₂_lip.nonneg, fun _ ↦ hγL, hγ, fun _ ↦ le_rfl⟩
  obtain ⟨ε, hε, hε_le⟩ := hStep
  exact detX_weak_convergence hAssump ⟨ε, hε, fun _ _ ↦ by linarith⟩ x₀ u₀

/-! ### Section 3.2: Counterexample to Un-Repaired Theorem 3.2 and Linear Convergence -/

/-- Genuine-carrier counterexample on `H = ℝ` showing that un-repaired Theorem 3.2 (L564–571,
without requiring `0 < t` / `0 ≤ κ + ν`) fails: all hypotheses of Assumption 3.1, strong
monotonicity of `A`, and `γ_k < ε₁⁻¹` hold with `L_k (ε₂ + 1) = 1 > 0`, `0` is the unique zero of
`A + B + C`, yet `x_k = (-90 / 11)^k` diverges exponentially. -/
theorem counterexample_unrepaired_thm_3_2 :
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := fun x ↦ {(1 / 10 : ℝ) * x}
    let B : ℝ → ℝ := fun _ ↦ 0
    let C : ℝ → ℝ := fun x ↦ 10 * x
    let M : ℕ → ℝ → ℝ := fun _ x ↦ x
    let γSeq : ℕ → ℝ := fun _ ↦ 1
    let LSeq : ℕ → ℝ := fun _ ↦ 1 / 2
    Assumption3_1 S A B C M γSeq LSeq 1 10 1 ∧
      IsStronglyMonotoneWrt S (1 / 10) A ∧
      (0 < (1 / 2 : ℝ) ∧ 0 < (1 : ℝ) ∧ ∀ k : ℕ, γSeq k < (1 / 2 : ℝ)⁻¹) ∧
      zeroSet (threeOpSum A B C) = {0} ∧
      (∀ k : ℕ, detX S A B C M γSeq 1 0 k = (-90 / 11 : ℝ) ^ k) ∧
      ¬ Tendsto (detX S A B C M γSeq 1 0) atTop (𝓝 0) := by
  intro S A B C M γSeq LSeq
  have hA_ofFun : A = ofFun (fun x : ℝ ↦ (1 / 10 : ℝ) * x) :=
    funext fun x ↦ (ofFun_def _ x).symm
  have hStrA : IsStronglyMonotoneWrt S (1 / 10) A := by
    refine isStronglyMonotoneWrt_iff.mpr ⟨by norm_num, fun x y u v hu hv ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, metricNorm_id,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x - y)]
  have hMaxA : IsMaximalMonotone A := by
    rw [hA_ofFun]
    exact isMaximalMonotone_ofFun_of_continuous
      (isSetMonotone_ofFun_iff.mp (hA_ofFun ▸ hStrA.isSetMonotone)) (by fun_prop)
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γSeq k • M k x - S x) := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [LSeq], fun x y ↦ by
      simp only [γSeq, M, S, LSeq, ContinuousLinearMap.id_apply, one_smul, sub_self,
        metricInv_id, metricNorm_id, norm_zero]; positivity⟩
  have hAssump : Assumption3_1 S A B C M γSeq LSeq 1 10 1 :=
    ⟨isStronglyPositiveSelfAdjoint_id, hMaxA, fun _ _ ↦ by simp [B],
      isMetricLipschitz_iff.mpr ⟨zero_le_one, fun x y ↦ by
        simp only [B, sub_self, metricNorm_zero, one_mul]
        exact metricNorm_nonneg S (x - y)⟩,
      isMetricCocoercive_iff.mpr ⟨by norm_num, fun x y ↦ by
        simp only [C, S, metricInv_id, metricNorm_id, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x - y)]⟩,
      ⟨0, by rw [mem_zeroSet_threeOpSum_iff]; simp [A, B, C]⟩,
      hLipK, fun _ ↦ by norm_num [LSeq], fun _ ↦ by norm_num [LSeq],
      zero_lt_one, fun _ ↦ by norm_num [γSeq]⟩
  have hZero : zeroSet (threeOpSum A B C) = {0} := by
    ext x; rw [Set.mem_singleton_iff, mem_zeroSet_threeOpSum_iff]
    simp only [A, B, C, Set.mem_singleton_iff]; constructor <;> intro hx <;> linarith
  have hState : ∀ k : ℕ, detX S A B C M γSeq 1 0 k = (-90 / 11 : ℝ) ^ k ∧
      detU S A B C M γSeq 1 0 k = 0 := fun k ↦ by
    induction k with
    | zero => simp [detX_zero, detU_zero]
    | succ k ih =>
      have hyk : detY S A B C M γSeq 1 0 k = (-90 / 11 : ℝ) ^ (k + 1) := by
        rw [detY_def, ih.1, ih.2, eq_comm, eq_warpedResolvent_iff isStronglyPositiveSelfAdjoint_id
          hMaxA (by norm_num [γSeq]) (by norm_num [LSeq]) (hLipK k)]
        simp only [A, B, C, M, γSeq, Set.mem_singleton_iff, smul_zero, add_zero]; ring
      exact ⟨by simp [detX_succ, B, hyk], by simp [detU_succ, γSeq, M, S]⟩
  have hNotTendsto : ¬ Tendsto (detX S A B C M γSeq 1 0) atTop (𝓝 0) := fun hlim ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    have hlt := hN N le_rfl
    rw [dist_zero_right, (hState N).1, Real.norm_eq_abs, abs_pow,
      show |(-90 / 11 : ℝ)| = 90 / 11 by norm_num] at hlt
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 90 / 11) (n := N)]
  exact ⟨hAssump, hStrA, ⟨by norm_num, zero_lt_one, fun _ ↦ by norm_num [γSeq]⟩,
    hZero, fun k ↦ (hState k).1, hNotTendsto⟩

omit [CompleteSpace H] in
private theorem isStronglyMonotoneWrt_threeOpSum_of_left {S : H →L[ℝ] H}
    {A : H → Set H} {B C : H → H} {ρ : ℝ}
    (hStrA : IsStronglyMonotoneWrt S ρ A) (hB : IsMonotoneOperator B)
    (hC : IsMonotoneOperator C) : IsStronglyMonotoneWrt S ρ (threeOpSum A B C) := by
  refine isStronglyMonotoneWrt_iff.mpr ⟨hStrA.pos, fun x y u v hu hv ↦ ?_⟩
  have hA_in := hStrA.le_inner (mem_threeOpSum_iff.mp hu) (mem_threeOpSum_iff.mp hv)
  have hB_in := hB x y; have hC_in := hC x y
  have hsplit : u - v = ((u - (B x + C x)) - (v - (B y + C y))) + (B x - B y) + (C x - C y) := by
    abel
  rw [hsplit, inner_add_left, inner_add_left]; linarith

/-- Repaired Theorem 3.2 (`\label{linear1}`, eqs. `\label{100}`–`\label{107}`, L564–643): under
Assumption 3.1, `ρ`-strong monotonicity of `A` w.r.t. `S`, and uniform positivity `t > 0` with
`0 ≤ κ + ν`, `zer(A + B + C)` is a singleton `{xStar}` and `{x_k}` converges `R`-linearly to
`xStar` with contraction factor `1 / √(1 + t)`. -/
theorem detX_rLinear_convergence_of_stronglyMonotone_A {S : H →L[ℝ] H}
    {A : H → Set H} {B C : H → H} {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ}
    {μ β γ ρ ε₁ ε₂ t : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ)
    (hStrA : IsStronglyMonotoneWrt S ρ A)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (ht : 0 < t)
    (hStep : ∀ k : ℕ, 1 ≤ k →
      γSeq k < ε₁⁻¹ ∧
      let κ := 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
        (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β / 2
      let ν := 2 * (γSeq k) ^ 2 * ρ * μ ^ 2 * (γSeq k - ε₁⁻¹)
      0 ≤ κ + ν ∧
        t * (1 + LSeq k / ε₂) ≤ 2 * γSeq k * ρ * (1 - γSeq k * ε₁) ∧
        t * (LSeq k * (ε₂ + 1)) ≤ κ + ν)
    (x₀ u₀ : H) :
    (∃! xStar : H, xStar ∈ zeroSet (threeOpSum A B C)) ∧
      ∀ xStar ∈ zeroSet (threeOpSum A B C),
        (∀ k : ℕ, 1 ≤ k →
          γ * β / 2 ≤ 1 - LSeq k ∧
          (γ * β / 2) * metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - xStar) ^ 2 ≤
            (1 - LSeq k) * metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - xStar) ^ 2 ∧
          (1 - LSeq k) * metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - xStar) ^ 2 ≤
            detLyapunov S A B C M γSeq LSeq x₀ u₀ 1 xStar / (1 + t) ^ k) ∧
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, q = 1 / Real.sqrt (1 + t) ∧
          ∀ k : ℕ, ‖detX S A B C M γSeq x₀ u₀ k - xStar‖ ≤ C₀ * q ^ k) ∧
        Tendsto (detX S A B C M γSeq x₀ u₀) atTop (𝓝 xStar) := by
  have hStrSum := isStronglyMonotoneWrt_threeOpSum_of_left hStrA
    hAssump.monotone_B hAssump.cocoercive_C.isMonotoneOperator
  have hSub := hStrSum.subsingleton_zeroSet hAssump.mem_P
  obtain ⟨z₀, hz₀⟩ := hAssump.nonempty_sol
  refine ⟨⟨z₀, hz₀, fun y hy ↦ hSub hy hz₀⟩, fun xStar hxStar ↦ ?_⟩
  have hρ := hStrA.pos; have hβ := hAssump.cocoercive_C.pos; have hγ := hAssump.γ_pos
  have h1t : 0 < 1 + t := by linarith
  have hcontract_step : ∀ k : ℕ, 1 ≤ k →
      (1 + t) * detLyapunov S A B C M γSeq LSeq x₀ u₀ (k + 1) xStar ≤
        detLyapunov S A B C M γSeq LSeq x₀ u₀ k xStar := fun k hk ↦ by
    rcases hStep k hk with ⟨hγ_lt, -, ht₁, ht₂⟩
    set xk := detX S A B C M γSeq x₀ u₀ k; set yk := detY S A B C M γSeq x₀ u₀ k
    set xk1 := detX S A B C M γSeq x₀ u₀ (k + 1); set uk1 := detU S A B C M γSeq x₀ u₀ (k + 1)
    set γk := γSeq k; have hγk := hAssump.γSeq_pos k
    have heq100 := detLyapunov_step_core hAssump.mem_P hAssump.maximalMonotone_A
      (fun _ _ _ _ hu hv ↦ hStrA.le_inner hu hv) hAssump.monotone_B hAssump.lipschitz_B
      (cocoercive_three_point_ineq hAssump.mem_P hAssump.cocoercive_C)
      hAssump.lipschitz_kernel hAssump.L_nonneg hAssump.L_lt_one hAssump.γSeq_pos x₀ u₀ hxStar hk
    have heq101 : 2 * γk * ρ * (1 - γk * ε₁) * metricNorm S (xk1 - xStar) ^ 2 +
        (2 * γk ^ 2 * ρ * μ ^ 2 * (γk - ε₁⁻¹)) * metricNorm S (yk - xk) ^ 2 ≤
        2 * γk * ρ * metricNorm S (yk - xStar) ^ 2 := by
      have hy_sq := metricNorm_detY_sub_sq hAssump.mem_P A B C M γSeq x₀ u₀ xStar k
      set a := metricNorm S (xk1 - xStar); set b := metricNorm (metricInv S) (B yk - B xk)
      have habs : -⟪xk1 - xStar, B yk - B xk⟫_ℝ ≤ a * b := by
        rw [real_inner_comm, mul_comm a b]
        exact (neg_le_abs _).trans
          (abs_inner_le_metricNorm_metricInv_mul_metricNorm hAssump.mem_P _ _)
      have hyoung : 2 * (a * b) ≤ ε₁ * a ^ 2 + ε₁⁻¹ * b ^ 2 := by
        have hsq := mul_nonneg hε₁.le (sq_nonneg (a - ε₁⁻¹ * b))
        have hid : ε₁ * (a - ε₁⁻¹ * b) ^ 2 = ε₁ * a ^ 2 - 2 * (a * b) + ε₁⁻¹ * b ^ 2 := by
          field_simp [hε₁.ne']; ring
        linarith
      have hb_sq : b ^ 2 ≤ μ ^ 2 * metricNorm S (yk - xk) ^ 2 := by
        nlinarith [hAssump.lipschitz_B.bound yk xk, metricNorm_nonneg (metricInv S) (B yk - B xk),
          hAssump.lipschitz_B.nonneg, metricNorm_nonneg S (yk - xk)]
      have hrev : γk * (γk - ε₁⁻¹) * (μ ^ 2 * metricNorm S (yk - xk) ^ 2) ≤
          γk * (γk - ε₁⁻¹) * b ^ 2 :=
        mul_le_mul_of_nonpos_left hb_sq (mul_nonpos_of_nonneg_of_nonpos hγk.le (by linarith))
      have hlow_y : (1 - γk * ε₁) * a ^ 2 +
          γk * (γk - ε₁⁻¹) * (μ ^ 2 * metricNorm S (yk - xk) ^ 2) ≤
          metricNorm S (yk - xStar) ^ 2 := by
        rw [hy_sq]
        have hmul_in := mul_le_mul_of_nonneg_left (show -(ε₁ * a ^ 2 + ε₁⁻¹ * b ^ 2) ≤
          2 * ⟪xk1 - xStar, B yk - B xk⟫_ℝ by linarith) hγk.le
        linarith
      have hmul_ρ := mul_le_mul_of_nonneg_left hlow_y (by positivity : 0 ≤ 2 * γk * ρ)
      linarith
    set ak1 := 2 * ⟪uk1, xk1 - xStar⟫_ℝ + LSeq k * metricNorm S (yk - xk) ^ 2
    have heq103 : ak1 ≤ (LSeq k / ε₂) * metricNorm S (xk1 - xStar) ^ 2 +
        LSeq k * (ε₂ + 1) * metricNorm S (yk - xk) ^ 2 := by
      set p := metricNorm S (yk - xk); set r := metricNorm S (xk1 - xStar)
      have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hAssump.mem_P uk1 (xk1 - xStar)
      have hprod := mul_le_mul_of_nonneg_right (metricNorm_detU_succ_le hAssump x₀ u₀ k)
        (metricNorm_nonneg S (xk1 - xStar))
      have hyoung : 2 * (p * r) ≤ ε₂ * p ^ 2 + ε₂⁻¹ * r ^ 2 := by
        have hsq := mul_nonneg hε₂.le (sq_nonneg (p - ε₂⁻¹ * r))
        have hid : ε₂ * (p - ε₂⁻¹ * r) ^ 2 = ε₂ * p ^ 2 - 2 * (p * r) + ε₂⁻¹ * r ^ 2 := by
          field_simp [hε₂.ne']; ring
        linarith
      have hmulL := mul_le_mul_of_nonneg_left hyoung (hAssump.L_nonneg k)
      have hdiv_eq : LSeq k * (ε₂⁻¹ * r ^ 2) = (LSeq k / ε₂) * r ^ 2 := by ring
      linarith [abs_le.mp habs]
    have hmul_t := mul_le_mul_of_nonneg_left heq103 ht.le
    have hm1 := mul_le_mul_of_nonneg_right
      (show t * (LSeq k / ε₂) ≤ 2 * γk * ρ * (1 - γk * ε₁) - t by linarith)
      (sq_nonneg (metricNorm S (xk1 - xStar)))
    have hm2 := mul_le_mul_of_nonneg_right ht₂ (sq_nonneg (metricNorm S (yk - xk)))
    have hPhi_k1 : detLyapunov S A B C M γSeq LSeq x₀ u₀ (k + 1) xStar =
        metricNorm S (xk1 - xStar) ^ 2 + ak1 := by rw [detLyapunov_succ]; ring
    rw [hPhi_k1]; linarith
  have hPhi_pow_nat : ∀ m : ℕ,
      detLyapunov S A B C M γSeq LSeq x₀ u₀ (m + 2) xStar ≤
        detLyapunov S A B C M γSeq LSeq x₀ u₀ 1 xStar / (1 + t) ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => rw [pow_one, le_div_iff₀ h1t, mul_comm]; exact hcontract_step 1 le_rfl
    | succ m ih =>
      have hle : detLyapunov S A B C M γSeq LSeq x₀ u₀ (m + 3) xStar ≤
          detLyapunov S A B C M γSeq LSeq x₀ u₀ (m + 2) xStar / (1 + t) :=
        (le_div_iff₀ h1t).mpr (by linarith [hcontract_step (m + 2) (by omega)])
      exact hle.trans ((div_le_div_of_nonneg_right ih h1t.le).trans_eq
        (by rw [div_div, ← pow_succ]))
  have heq106_107 : ∀ k : ℕ, 1 ≤ k →
      γ * β / 2 ≤ 1 - LSeq k ∧
        (γ * β / 2) * metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - xStar) ^ 2 ≤
          (1 - LSeq k) * metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - xStar) ^ 2 ∧
        (1 - LSeq k) * metricNorm S (detX S A B C M γSeq x₀ u₀ (k + 1) - xStar) ^ 2 ≤
          detLyapunov S A B C M γSeq LSeq x₀ u₀ 1 xStar / (1 + t) ^ k := fun k hk ↦ by
    rcases hStep k hk with ⟨hγ_lt, hκν, -, -⟩
    have hγk := hAssump.γSeq_pos k
    have hν_nonpos : 2 * (γSeq k) ^ 2 * ρ * μ ^ 2 * (γSeq k - ε₁⁻¹) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hLk1_nn := hAssump.L_nonneg (k - 1); have hLk_nn := hAssump.L_nonneg k
    have hμ_nn := hAssump.lipschitz_B.nonneg
    have h2_nn : 0 ≤ 2 * γSeq k * LSeq k * μ := by positivity
    have h3_nn : 0 ≤ (γSeq k) ^ 2 * μ ^ 2 := by positivity
    have hγβ_le : γ * β / 2 ≤ 1 - LSeq k := by
      have hle_γk := mul_le_mul_of_nonneg_right (hAssump.γ_ge k) hβ.le; linarith
    have hlow := (detLyapunov_lower_bound hAssump x₀ u₀ xStar (Nat.le_add_left 1 k)).1
    rw [Nat.add_sub_cancel] at hlow
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨hγβ_le, mul_le_mul_of_nonneg_right hγβ_le (sq_nonneg _),
      hlow.trans (hPhi_pow_nat m)⟩
  let q : ℝ := 1 / Real.sqrt (1 + t)
  have hsqrt_gt1 : 1 < Real.sqrt (1 + t) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hq_pos : 0 < q := div_pos zero_lt_one (zero_lt_one.trans hsqrt_gt1)
  have hq_lt1 : q < 1 := (div_lt_one (zero_lt_one.trans hsqrt_gt1)).mpr hsqrt_gt1
  obtain ⟨_, C₂, _, hC₂, hEqS⟩ := hAssump.mem_P.norm_equiv
  let Φ₁ := detLyapunov S A B C M γSeq LSeq x₀ u₀ 1 xStar
  have hΦ₁_nn : 0 ≤ Φ₁ := (detLyapunov_lower_bound hAssump x₀ u₀ xStar le_rfl).2
  have hk₁_pos : 0 < γ * β / 2 := by positivity
  let K₂ := Real.sqrt (Φ₁ * (1 + t) / ((γ * β / 2) * C₂ ^ 2))
  let C₀ := max ‖x₀ - xStar‖ (max (‖detX S A B C M γSeq x₀ u₀ 1 - xStar‖ / q) K₂)
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (le_max_left _ _)
  have hrate : ∀ k : ℕ, ‖detX S A B C M γSeq x₀ u₀ k - xStar‖ ≤ C₀ * q ^ k := fun k ↦ by
    rcases k with _ | _ | m
    · simp only [detX_zero, pow_zero, mul_one]; exact le_max_left _ _
    · rw [pow_one]
      exact (div_le_iff₀ hq_pos).mp ((le_max_left _ _).trans (le_max_right _ _))
    · rcases heq106_107 (m + 1) (Nat.le_add_left 1 m) with ⟨-, h1, h2⟩
      have hnorm_le := (hEqS (detX S A B C M γSeq x₀ u₀ (m + 2) - xStar)).1
      have hsq_le : C₂ ^ 2 * ‖detX S A B C M γSeq x₀ u₀ (m + 2) - xStar‖ ^ 2 ≤
          metricNorm S (detX S A B C M γSeq x₀ u₀ (m + 2) - xStar) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hnorm_le 2
      have hcomb : ((γ * β / 2) * C₂ ^ 2) *
          ‖detX S A B C M γSeq x₀ u₀ (m + 2) - xStar‖ ^ 2 ≤ Φ₁ / (1 + t) ^ (m + 1) := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hsq_le hk₁_pos.le).trans (h1.trans h2)
      have hq_sq : (q ^ (m + 2)) ^ 2 = 1 / (1 + t) ^ (m + 2) := by
        rw [← pow_mul, mul_comm (m + 2) 2, pow_mul,
          show q ^ 2 = 1 / (1 + t) by dsimp [q]; rw [div_pow, one_pow, Real.sq_sqrt h1t.le],
          one_div_pow]
      have hK_sq : K₂ ^ 2 * (q ^ (m + 2)) ^ 2 =
          (Φ₁ / (1 + t) ^ (m + 1)) / ((γ * β / 2) * C₂ ^ 2) := by
        rw [show K₂ ^ 2 = Φ₁ * (1 + t) / ((γ * β / 2) * C₂ ^ 2) from Real.sq_sqrt (by positivity),
          hq_sq, pow_succ (1 + t) (m + 1)]
        field_simp [h1t.ne', hk₁_pos.ne', hC₂.ne']
      have hsq_bound : ‖detX S A B C M γSeq x₀ u₀ (m + 2) - xStar‖ ^ 2 ≤
          (K₂ * q ^ (m + 2)) ^ 2 := by
        rw [mul_pow, hK_sq, le_div_iff₀ (by positivity)]; linarith
      have hle_K : ‖detX S A B C M γSeq x₀ u₀ (m + 2) - xStar‖ ≤ K₂ * q ^ (m + 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq_bound).trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq_pos.le _)))
      exact hle_K.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg hq_pos.le _))
  have htend : Tendsto (detX S A B C M γSeq x₀ u₀) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmaj := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul C₀
    rw [mul_zero] at hmaj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ ↦ norm_nonneg _) hrate
  exact ⟨heq106_107, ⟨C₀, hC₀_nn, q, ⟨hq_pos, hq_lt1⟩, rfl, hrate⟩, htend⟩

/-! ### Section 3.2 Remark (L561–562): Metric Shift Erratum (`ρ Id` vs `ρ S`) -/

/-- Counterexample on `H = ℝ` with `S = (1 / 2) • Id ≠ Id` showing that the Section 3.2 metric
shift `A + B = (A + ρ Id) + (B - ρ Id)` claimed at L561–562 fails when `S ≠ Id`: `B x = x / 2`
is `1`-strongly monotone w.r.t. `S`, yet `B - 1 • Id = -(1 / 2) Id` is not monotone. -/
theorem counterexample_unrepaired_sec_3_2_shift :
    let S : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let B : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    S ≠ ContinuousLinearMap.id ℝ ℝ ∧
      IsStronglyPositiveSelfAdjoint S ∧
      IsStronglyMonotoneWrt S 1 (ofFun B) ∧
      ¬ IsMonotoneOperator (fun x ↦ B x - (1 : ℝ) • x) := by
  intro S B
  have hS_ne : S ≠ ContinuousLinearMap.id ℝ ℝ := fun h ↦ by
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h
    norm_num [S] at h1
  have h_in : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]; ring
  have hS : IsStronglyPositiveSelfAdjoint S := by
    refine isStronglyPositiveSelfAdjoint_iff.mpr ⟨fun x y ↦ ?_, 1 / 2, by norm_num, fun x ↦ ?_⟩
    · simp only [S, h_in]; change ((1 / 2 : ℝ) * x) * y = x * ((1 / 2 : ℝ) * y); ring
    · simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, h_in, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x]
  have hStrB : IsStronglyMonotoneWrt S 1 (ofFun B) := by
    refine isStronglyMonotoneWrt_iff.mpr ⟨one_pos, ?_⟩
    rintro x y _ _ rfl rfl
    rw [hS.metricNorm_sq]
    simp only [S, B, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, h_in]
    nlinarith
  have hNotMono : ¬ IsMonotoneOperator (fun x ↦ B x - (1 : ℝ) • x) := fun hm ↦ by
    have h1 := hm 1 0
    simp only [B, smul_eq_mul, one_mul, mul_zero, sub_zero, h_in] at h1
    norm_num at h1
  exact ⟨hS_ne, hS, hStrB, hNotMono⟩

/-- Maximal monotonicity of `A + ρ S` for maximally monotone `A`, `S ∈ 𝒫(ℋ)`, and `ρ ≥ 0`
(repairing Section 3.2, L561–562). -/
theorem isMaximalMonotone_opAdd_smul_metric {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {A : H → Set H} (hA : IsMaximalMonotone A)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsMaximalMonotone (opAdd A (ofFun fun x ↦ ρ • S x)) := by
  have hLip : IsMetricLipschitz S ρ (fun x ↦ ρ • S x) :=
    isMetricLipschitz_iff.mpr ⟨hρ, fun x y ↦ by
      rw [← smul_sub, ← map_sub, metricNorm_smul, abs_of_nonneg hρ, metricNorm_metricInv_apply hS]⟩
  obtain ⟨K, hK⟩ := hLip.exists_lipschitzWith hS
  have hMono : IsMonotoneOperator (fun x ↦ ρ • S x) := fun x y ↦ by
    change 0 ≤ ⟪ρ • S x - ρ • S y, x - y⟫_ℝ
    rw [← smul_sub, ← map_sub, real_inner_smul_left, real_inner_comm, ← hS.metricNorm_sq]
    exact mul_nonneg hρ (sq_nonneg _)
  exact hA.add_ofFun_of_lipschitzWith hMono hK

omit [CompleteSpace H] in
/-- `ρ`-strong monotonicity w.r.t. `S` of `A + ρ S` for monotone `A`, `S ∈ 𝒫(ℋ)`, and `ρ > 0`. -/
theorem isStronglyMonotoneWrt_opAdd_smul_metric {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {A : H → Set H} (hA : IsSetMonotone A)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsStronglyMonotoneWrt S ρ (opAdd A (ofFun fun x ↦ ρ • S x)) := by
  refine isStronglyMonotoneWrt_iff.mpr ⟨hρ, ?_⟩
  rintro x y _ _ ⟨u₁, hu₁, _, rfl, rfl⟩ ⟨u₂, hu₂, _, rfl, rfl⟩
  have hsub : (u₁ + ρ • S x) - (u₂ + ρ • S y) = (u₁ - u₂) + ρ • S (x - y) := by
    rw [map_sub, smul_sub]; abel
  have hS_sq : ⟪S (x - y), x - y⟫_ℝ = metricNorm S (x - y) ^ 2 := by
    rw [real_inner_comm, hS.metricNorm_sq]
  rw [hsub, inner_add_left, real_inner_smul_left, hS_sq]
  have h1 : 0 ≤ ⟪u₁ - u₂, x - y⟫_ℝ := by simpa [real_inner_comm] using hA hu₁ hu₂
  linarith

omit [CompleteSpace H] in
/-- Monotonicity of `B - ρ S` when `B` is `ρ`-strongly monotone w.r.t. `S ∈ 𝒫(ℋ)`. -/
theorem isMonotoneOperator_sub_smul_metric {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {B : H → H} {ρ : ℝ}
    (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B)) :
    IsMonotoneOperator (fun x ↦ B x - ρ • S x) := fun x y ↦ by
  change 0 ≤ ⟪(B x - ρ • S x) - (B y - ρ • S y), x - y⟫_ℝ
  have hsub : (B x - ρ • S x) - (B y - ρ • S y) = (B x - B y) - ρ • S (x - y) := by
    rw [map_sub, smul_sub]; abel
  have hS_sq : ⟪S (x - y), x - y⟫_ℝ = metricNorm S (x - y) ^ 2 := by
    rw [real_inner_comm, hS.metricNorm_sq]
  rw [hsub, inner_sub_left, real_inner_smul_left, hS_sq]
  linarith [hStrB.le_inner (x := x) (y := y) (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)]

/-- `(μ + ρ)`-Lipschitzness w.r.t. `S` of `B - ρ S` when `B` is `μ`-Lipschitz w.r.t. `S ∈ 𝒫(ℋ)`
and `ρ ≥ 0`. -/
theorem isMetricLipschitz_sub_smul_metric {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {B : H → H} {μ ρ : ℝ}
    (hB_lip : IsMetricLipschitz S μ B) (hρ : 0 ≤ ρ) :
    IsMetricLipschitz S (μ + ρ) (fun x ↦ B x - ρ • S x) := by
  have hNeg : IsMetricLipschitz S ρ (fun x ↦ -(ρ • S x)) :=
    isMetricLipschitz_iff.mpr ⟨hρ, fun x y ↦ by
      have hs : -(ρ • S x) - -(ρ • S y) = -(ρ • S (x - y)) := by rw [map_sub, smul_sub]; abel
      rw [hs, metricNorm_neg, metricNorm_smul, abs_of_nonneg hρ, metricNorm_metricInv_apply hS]⟩
  simpa [sub_eq_add_neg] using hB_lip.add hS hNeg

/-- `R`-linear convergence for strongly monotone `B` via the repaired metric shift
`(A + ρ S, B - ρ S, C)` (repairing Section 3.2 Remark, L561–562). -/
theorem detX_rLinear_convergence_of_stronglyMonotone_B {S : H →L[ℝ] H}
    {A : H → Set H} {B C : H → H} {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ}
    {μ β γ ρ ε₁ ε₂ t : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ)
    (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B))
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (ht : 0 < t)
    (hStep : ∀ k : ℕ, 1 ≤ k →
      γSeq k < ε₁⁻¹ ∧
      let κ := 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * (μ + ρ) -
        (γSeq k) ^ 2 * (μ + ρ) ^ 2 - γSeq k * β / 2
      let ν := 2 * (γSeq k) ^ 2 * ρ * (μ + ρ) ^ 2 * (γSeq k - ε₁⁻¹)
      0 ≤ κ + ν ∧
        t * (1 + LSeq k / ε₂) ≤ 2 * γSeq k * ρ * (1 - γSeq k * ε₁) ∧
        t * (LSeq k * (ε₂ + 1)) ≤ κ + ν)
    (x₀ u₀ : H) :
    (∃! xStar : H, xStar ∈ zeroSet (threeOpSum A B C)) ∧
      ∀ xStar ∈ zeroSet (threeOpSum A B C),
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, q = 1 / Real.sqrt (1 + t) ∧
          ∀ k : ℕ, ‖detX S (opAdd A (ofFun fun x ↦ ρ • S x)) (fun x ↦ B x - ρ • S x) C
            M γSeq x₀ u₀ k - xStar‖ ≤ C₀ * q ^ k) ∧
        Tendsto (detX S (opAdd A (ofFun fun x ↦ ρ • S x)) (fun x ↦ B x - ρ • S x) C
          M γSeq x₀ u₀) atTop (𝓝 xStar) := by
  have hShiftEq := threeOpSum_shift_metric S A B C ρ
  have hAssump' : Assumption3_1 S (opAdd A (ofFun fun x ↦ ρ • S x))
      (fun x ↦ B x - ρ • S x) C M γSeq LSeq (μ + ρ) β γ :=
    ⟨hAssump.mem_P,
      isMaximalMonotone_opAdd_smul_metric hAssump.mem_P hAssump.maximalMonotone_A hStrB.pos.le,
      isMonotoneOperator_sub_smul_metric hAssump.mem_P hStrB,
      isMetricLipschitz_sub_smul_metric hAssump.mem_P hAssump.lipschitz_B hStrB.pos.le,
      hAssump.cocoercive_C, hShiftEq ▸ hAssump.nonempty_sol, hAssump.lipschitz_kernel,
      hAssump.L_nonneg, hAssump.L_lt_one, hAssump.γ_pos, hAssump.γ_ge⟩
  have hStrA' := isStronglyMonotoneWrt_opAdd_smul_metric hAssump.mem_P
    hAssump.maximalMonotone_A.isSetMonotone hStrB.pos
  obtain ⟨hUniq, hConv⟩ := detX_rLinear_convergence_of_stronglyMonotone_A
    hAssump' hStrA' hε₁ hε₂ ht hStep x₀ u₀
  rw [← hShiftEq] at hUniq hConv
  exact ⟨hUniq, fun xStar hxStar ↦ ⟨(hConv xStar hxStar).2.1, (hConv xStar hxStar).2.2⟩⟩

end DeterministicConvergence

end Papers.arxiv_2510_24489
