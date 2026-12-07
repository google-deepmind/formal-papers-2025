module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence analysis of linearized $\ell_q$ penalty methods for nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.08522v2, https://arxiv.org/abs/2503.08522.
   Original paper copyright (c) 2025 Lahcen El Bourkhissi, Ion Necoara, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Problem Formulation and Preliminaries for Linearized $\ell_q$ Penalty Methods

Problem setup, $\ell_q$ vector norms and signed coordinatewise power operators, Gauss–Newton
linearizations, Jacobian and Karush–Kuhn–Tucker bridges, standing assumptions, penalty-function
infima, and exact/approximate first-order optimality notions for smooth nonconvex equality-
constrained optimization $\min_{x \in \mathbb{R}^n} \{f(x) \mid F(x) = 0\}$:

1. **Vector $\ell_q$ powers, norms, and coordinatewise signed powers**: `lqNormPow`, `lqNorm`,
   bridge to `PiLp (ENNReal.ofReal q)`, sharp Euclidean/$\ell_q$ norm comparisons for
   $q \in (1, 2]$, `absVecPow`, `signedPowScalar`, `signedPowVec`, inner-product duality, and
   feasibility-recovery estimates for scaled signed-power multipliers.
2. **Problem setup, linearizations, Jacobian matrix, and `NonlinearProgram` bridge**:
   `feasibleSet`, `IsWellPosedProblem`, `IsCriticalPoint`, `linObj`, `linCon`, `jacobianMatrix`
   (with Euclidean linear map, transpose-adjoint, and spectral norm identities), and
   `toNonlinearProgram` (with feasible-set and LICQ characterizations).
3. **Standing assumptions, remarks, and segment Taylor bounds**: `sublevelSet`,
   `HasCompactSublevels`, `HasLocalSmoothLICQOn`, `HasLocalSmoothLICQ`, uniform singular-value
   lower bound equivalence on compact sets, segment Taylor remainders, `BoundedOnUnitViolation`,
   and `HasBoundedOnUnitViolation`.
4. **$\ell_q$ penalty function, lower-boundedness, and derivatives**: `penaltyFun`, `objInf`,
   `penaltyInf`, lower-boundedness from compact sublevel sets via Cantor's intersection theorem,
   monotonicity in $\rho$, and gradient formulas for `lqNormPow` and `penaltyFun` when $q > 1$.
5. **Exact and $(\epsilon_1, \epsilon_2)$-first-order solutions**: `IsFirstOrderSol` (with
   `IsKKTPoint` equivalence), `IsApproxFirstOrderSolWith`, `IsEpsFirstOrderSolWith`, and a
   nonlinear circle-constrained witness in $\mathbb{R}^2$ jointly satisfying all assumptions.

## Main declarations

- `Papers.arxiv_2503_08522.lqNormPow`, `Papers.arxiv_2503_08522.lqNorm`,
  `Papers.arxiv_2503_08522.norm_le_lqNorm`, `Papers.arxiv_2503_08522.lqNorm_le_mul_norm`,
  `Papers.arxiv_2503_08522.absVecPow`, `Papers.arxiv_2503_08522.signedPowScalar`,
  `Papers.arxiv_2503_08522.signedPowVec`, `Papers.arxiv_2503_08522.inner_signedPowVec_self`,
  `Papers.arxiv_2503_08522.norm_signedPowVec_le_mul_norm_rpow`,
  `Papers.arxiv_2503_08522.norm_signedPowVec_le_mul_lqNorm_rpow`,
  `Papers.arxiv_2503_08522.norm_eq_norm_absVecPow_div_of_eq_smul_signedPowVec`.
- `Papers.arxiv_2503_08522.feasibleSet`, `Papers.arxiv_2503_08522.IsWellPosedProblem`,
  `Papers.arxiv_2503_08522.IsCriticalPoint`, `Papers.arxiv_2503_08522.linObj`,
  `Papers.arxiv_2503_08522.linCon`, `Papers.arxiv_2503_08522.jacobianMatrix`,
  `Papers.arxiv_2503_08522.toEuclideanLin_jacobianMatrix`,
  `Papers.arxiv_2503_08522.toEuclideanLin_transpose_jacobianMatrix`,
  `Papers.arxiv_2503_08522.l2_opNorm_jacobianMatrix`,
  `Papers.arxiv_2503_08522.toNonlinearProgram`,
  `Papers.arxiv_2503_08522.hasLICQ_toNonlinearProgram_iff_injective_adjoint`.
- `Papers.arxiv_2503_08522.sublevelSet`, `Papers.arxiv_2503_08522.HasCompactSublevels`,
  `Papers.arxiv_2503_08522.HasLocalSmoothLICQOn`, `Papers.arxiv_2503_08522.HasLocalSmoothLICQ`,
  `Papers.arxiv_2503_08522.exists_pos_adjoint_lower_bound_of_hasLICQ`,
  `Papers.arxiv_2503_08522.hasLICQ_of_pos_adjoint_lower_bound`,
  `Papers.arxiv_2503_08522.sub_linObj_le_of_segment_subset`,
  `Papers.arxiv_2503_08522.norm_sub_linCon_le_of_segment_subset`,
  `Papers.arxiv_2503_08522.BoundedOnUnitViolation`,
  `Papers.arxiv_2503_08522.HasBoundedOnUnitViolation`.
- `Papers.arxiv_2503_08522.penaltyFun`, `Papers.arxiv_2503_08522.objInf`,
  `Papers.arxiv_2503_08522.penaltyInf`,
  `Papers.arxiv_2503_08522.bddBelow_range_of_hasCompactSublevels`,
  `Papers.arxiv_2503_08522.bddBelow_penaltyFun_of_hasCompactSublevels`,
  `Papers.arxiv_2503_08522.penaltyInf_mono_rho`, `Papers.arxiv_2503_08522.gradient_penaltyFun`,
  `Papers.arxiv_2503_08522.IsFirstOrderSol`,
  `Papers.arxiv_2503_08522.isFirstOrderSol_iff_exists_isKKTPoint`,
  `Papers.arxiv_2503_08522.IsApproxFirstOrderSolWith`,
  `Papers.arxiv_2503_08522.IsEpsFirstOrderSolWith`,
  `Papers.arxiv_2503_08522.exists_joint_assumptions_witness_fin2`.

## Source correspondence

Anchored to `TemplBULL.tex` (`arXiv:2503.08522v2`, Section 2,
lines 145–233):
- Problem (1) and Section 2 notations (lines 148–161): `feasibleSet`, `IsWellPosedProblem`,
  `IsCriticalPoint`, `lqNormPow`, `lqNorm`, `absVecPow`, `signedPowScalar`, `signedPowVec`,
  `linObj`, `linCon`, `jacobianMatrix`, `toNonlinearProgram`.
- Assumption 1 (`\label{assump1}`, lines 162–167) and Remark 2.1 (lines 183–185):
  `sublevelSet`, `HasCompactSublevels`, `hasCompactSublevels_of_continuous_tendsto_cobounded`.
- Assumption 2 (`\label{assump2}`, lines 168–176) and Remark 2.2 (lines 187–189):
  `HasLocalSmoothLICQOn`, `HasLocalSmoothLICQ`, `exists_pos_adjoint_lower_bound_of_hasLICQ`,
  `hasLICQ_of_pos_adjoint_lower_bound`, `sub_linObj_le_of_segment_subset`,
  `norm_sub_linCon_le_of_segment_subset`.
- Assumption 3 (`\label{assump3}`, lines 178–180) and Remark 2.3 (lines 191–193):
  `BoundedOnUnitViolation`, `HasBoundedOnUnitViolation`, `hasBoundedOnUnitViolation_of_isCompact`.
- Lemma 2.1 (`\label{lem1}`, lines 197–201) and penalty function (5) (`\label{penalty_function}`,
  lines 228–232): `penaltyFun`, `objInf`, `penaltyInf`, `bddBelow_range_of_hasCompactSublevels`,
  `bddBelow_penaltyFun_of_hasCompactSublevels`, `objInf_le`, `penaltyInf_le`,
  `objInf_le_penaltyInf`, `penaltyInf_mono_rho`, `hasGradientAt_penaltyFun`, `gradient_penaltyFun`.
- Definition 2.1 (`\label{firstorder}`, lines 210–220): `IsFirstOrderSol`,
  `isFirstOrderSol_iff_exists_isKKTPoint`, `IsApproxFirstOrderSolWith`, `IsEpsFirstOrderSolWith`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2503_08522

/-! ### 1. Vector $\ell_q$ Powers, Norms, and Coordinatewise Signed Powers -/

private lemma rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, g i) ^ p ≤ ∑ i ∈ s, g i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp₀.ne']
  | insert a s ha ih =>
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow hga (Finset.sum_nonneg hgs) hp₀.le hp₁).trans
      (add_le_add le_rfl (ih hgs))

private lemma sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, g i ^ p ≤ (∑ i ∈ s, g i) ^ p := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp₀.ne']
  | insert a s ha ih =>
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl (ih hgs)).trans
      (Real.add_rpow_le_rpow_add hga (Finset.sum_nonneg hgs) hp)

private lemma norm_sq_eq_sum_abs_sq {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ i : Fin m, |y.ofLp i| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs]

private lemma norm_sq_eq_sum_abs_rpow_two {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ i : Fin m, |y.ofLp i| ^ (2 : ℝ) := by
  rw [norm_sq_eq_sum_abs_sq]; exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_two _).symm

private lemma sum_abs_rpow_le_card_mul_norm_rpow {s : ℝ} (hs₀ : 0 < s) (hs₂ : s ≤ 2) {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, |y.ofLp i| ^ s ≤ (m : ℝ) ^ ((2 - s) / 2) * ‖y‖ ^ s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim y 0, Real.zero_rpow hs₀.ne']
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (fun i : Fin m ↦ |y.ofLp i| ^ s) (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) (by simp [hm_pos.ne'])
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) s) ((one_le_div hs₀).mpr hs₂)
    have hsum_nn : 0 ≤ ∑ i : Fin m, |y.ofLp i| ^ s :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) s
    have hLHS : (∑ i : Fin m, (m : ℝ)⁻¹ * |y.ofLp i| ^ s) ^ (2 / s) =
        ((m : ℝ)⁻¹) ^ (2 / s) * (∑ i : Fin m, |y.ofLp i| ^ s) ^ (2 / s) := by
      rw [← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hm_pos.le) hsum_nn]
    have hRHS : ∑ i : Fin m, (m : ℝ)⁻¹ * (|y.ofLp i| ^ s) ^ (2 / s) = (m : ℝ)⁻¹ * ‖y‖ ^ 2 := by
      rw [← Finset.mul_sum, norm_sq_eq_sum_abs_rpow_two]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs₀.ne']
    rw [hLHS, hRHS] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hm_pos.le (2 / s))
    have hcancel : (m : ℝ) ^ (2 / s) *
        (((m : ℝ)⁻¹) ^ (2 / s) * (∑ i : Fin m, |y.ofLp i| ^ s) ^ (2 / s)) =
        (∑ i : Fin m, |y.ofLp i| ^ s) ^ (2 / s) := by
      rw [← mul_assoc, ← Real.mul_rpow hm_pos.le (inv_nonneg.mpr hm_pos.le),
        mul_inv_cancel₀ hm_pos.ne', Real.one_rpow, one_mul]
    have hrexp : (m : ℝ) ^ (2 / s) * ((m : ℝ)⁻¹ * ‖y‖ ^ 2) =
        (m : ℝ) ^ (2 / s - 1) * ‖y‖ ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hm_pos, ← sub_eq_add_neg]
    rw [hcancel, hrexp] at hmul
    have hrpow :=
      Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hmul (div_nonneg hs₀.le zero_le_two)
    have h1 :
        ((∑ i : Fin m, |y.ofLp i| ^ s) ^ (2 / s)) ^ (s / 2) = ∑ i : Fin m, |y.ofLp i| ^ s := by
      rw [← Real.rpow_mul hsum_nn, show (2 / s) * (s / 2) = 1 by field_simp, Real.rpow_one]
    have h2 : ((m : ℝ) ^ (2 / s - 1) * ‖y‖ ^ 2) ^ (s / 2) =
        (m : ℝ) ^ ((2 - s) / 2) * ‖y‖ ^ s := by
      rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (sq_nonneg ‖y‖),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
      congr 2 <;> field_simp
    rwa [h1, h2] at hrpow

/-- Coordinatewise $q$-th power sum $\|y\|_q^q = \sum_{i=1}^m |y_i|^q$. -/
noncomputable def lqNormPow (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, |y.ofLp i| ^ q

theorem lqNormPow_def (q : ℝ) {m : ℕ} :
    lqNormPow q (m := m) = fun y ↦ ∑ i : Fin m, |y.ofLp i| ^ q := rfl

@[simp, grind =] theorem lqNormPow_apply (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNormPow q y = ∑ i : Fin m, |y.ofLp i| ^ q := rfl

theorem lqNormPow_nonneg (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : 0 ≤ lqNormPow q y :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

theorem lqNormPow_zero {q : ℝ} (hq : 0 < q) {m : ℕ} :
    lqNormPow q (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [lqNormPow_apply, Real.zero_rpow hq.ne']

theorem lqNormPow_neg (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNormPow q (-y) = lqNormPow q y := by simp [lqNormPow_apply]

theorem lqNormPow_smul (q : ℝ) {m : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lqNormPow q (c • y) = |c| ^ q * lqNormPow q y := by
  rw [lqNormPow_apply, lqNormPow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact Real.mul_rpow (abs_nonneg c) (abs_nonneg (y.ofLp i))

theorem lqNormPow_eq_zero_iff {q : ℝ} (hq : 0 < q) {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    lqNormPow q y = 0 ↔ y = 0 := by
  rw [lqNormPow_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q]
  refine ⟨fun h ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_), fun h ↦ ?_⟩
  · exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (y.ofLp i)) hq.ne').mp (h i (by simp)))
  · subst h; intro i _; simp [Real.zero_rpow hq.ne']

/-- The $\ell_q$ vector norm $\|y\|_q = (\sum_{i=1}^m |y_i|^q)^{1/q}$. -/
noncomputable def lqNorm (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (lqNormPow q y) ^ (1 / q)

theorem lqNorm_def (q : ℝ) {m : ℕ} : lqNorm q (m := m) = fun y ↦ (lqNormPow q y) ^ (1 / q) := rfl

@[simp, grind =] theorem lqNorm_apply (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q y = (lqNormPow q y) ^ (1 / q) := rfl

theorem lqNorm_nonneg (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : 0 ≤ lqNorm q y :=
  Real.rpow_nonneg (lqNormPow_nonneg q y) (1 / q)

theorem lqNorm_zero {q : ℝ} (hq : 0 < q) {m : ℕ} :
    lqNorm q (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  rw [lqNorm_apply, lqNormPow_zero hq, Real.zero_rpow (one_div_ne_zero hq.ne')]

theorem lqNorm_rpow_eq_lqNormPow {q : ℝ} (hq : 0 < q) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q y ^ q = lqNormPow q y := by
  rw [lqNorm_apply, ← Real.rpow_mul (lqNormPow_nonneg q y), one_div_mul_cancel hq.ne',
    Real.rpow_one]

theorem lqNorm_eq_zero_iff {q : ℝ} (hq : 0 < q) {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    lqNorm q y = 0 ↔ y = 0 := by
  rw [lqNorm_apply, Real.rpow_eq_zero (lqNormPow_nonneg q y) (one_div_ne_zero hq.ne'),
    lqNormPow_eq_zero_iff hq]

theorem lqNorm_neg (q : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q (-y) = lqNorm q y := by rw [lqNorm_apply, lqNorm_apply, lqNormPow_neg]

theorem lqNorm_smul {q : ℝ} (hq : 0 < q) {m : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q (c • y) = |c| * lqNorm q y := by
  rw [lqNorm_apply, lqNormPow_smul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) q) (lqNormPow_nonneg q y),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one, ← lqNorm_apply]

/-- Bridge to Mathlib's `PiLp` norm when `1 ≤ q`. -/
theorem lqNorm_eq_norm_toLp {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q y =
      ‖(WithLp.toLp (ENNReal.ofReal q) y.ofLp : PiLp (ENNReal.ofReal q) fun _ : Fin m ↦ ℝ)‖ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by rw [htoReal]; exact hq_pos
  rw [PiLp.norm_eq_sum hp_pos, htoReal, lqNorm_apply, lqNormPow_apply]
  simp only [Real.norm_eq_abs]

theorem lqNormPow_eq_norm_toLp_rpow {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNormPow q y =
      ‖(WithLp.toLp (ENNReal.ofReal q) y.ofLp :
        PiLp (ENNReal.ofReal q) fun _ : Fin m ↦ ℝ)‖ ^ q := by
  rw [← lqNorm_eq_norm_toLp hq, lqNorm_rpow_eq_lqNormPow (zero_lt_one.trans_le hq)]

theorem lqNorm_add_le {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q (x + y) ≤ lqNorm q x + lqNorm q y := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  calc lqNorm q (x + y)
      ≤ (∑ i : Fin m, (|x.ofLp i| + |y.ofLp i|) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
          (Finset.sum_le_sum fun _ _ ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hq_pos.le)
          (one_div_nonneg.mpr hq_pos.le)
    _ ≤ lqNorm q x + lqNorm q y :=
        Real.Lp_add_le_of_nonneg Finset.univ hq (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

/-- For `q ∈ (1, 2]`, `‖y‖ ^ q ≤ lqNormPow q y`. -/
theorem norm_rpow_le_lqNormPow {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) : ‖y‖ ^ q ≤ lqNormPow q y := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  calc ‖y‖ ^ q = (∑ i : Fin m, |y.ofLp i| ^ (2 : ℝ)) ^ (q / 2) := by
        rw [← norm_sq_eq_sum_abs_rpow_two, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
        ring_nf
    _ ≤ ∑ i : Fin m, (|y.ofLp i| ^ (2 : ℝ)) ^ (q / 2) :=
        rpow_sum_le_sum_rpow_of_le_one Finset.univ _
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (div_pos hq_pos two_pos) ((div_le_one two_pos).mpr hq.2)
    _ = lqNormPow q y :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.rpow_mul (abs_nonneg _)]; ring_nf

/-- For `q ∈ (1, 2]`, `‖y‖ ≤ lqNorm q y`. -/
theorem norm_le_lqNorm {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ≤ lqNorm q y := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  calc ‖y‖ = (‖y‖ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ lqNorm q y :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg y) q) (norm_rpow_le_lqNormPow hq y)
          (one_div_nonneg.mpr hq_pos.le)

/-- For `q ∈ (1, 2]`, `lqNormPow q y ≤ (m : ℝ) ^ ((2 - q) / 2) * ‖y‖ ^ q` for all `m : ℕ`. -/
theorem lqNormPow_le_mul_norm_rpow {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) : lqNormPow q y ≤ (m : ℝ) ^ ((2 - q) / 2) * ‖y‖ ^ q :=
  sum_abs_rpow_le_card_mul_norm_rpow (zero_lt_one.trans hq.1) hq.2 y

/-- For `q ∈ (1, 2]`, `lqNorm q y ≤ (m : ℝ) ^ ((2 - q) / (2 * q)) * ‖y‖` for all `m : ℕ`. -/
theorem lqNorm_le_mul_norm {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lqNorm q y ≤ (m : ℝ) ^ ((2 - q) / (2 * q)) * ‖y‖ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  rcases Nat.eq_zero_or_pos m with rfl | _
  · rw [Subsingleton.elim y 0, lqNorm_zero hq_pos, norm_zero, mul_zero]
  · calc lqNorm q y ≤ ((m : ℝ) ^ ((2 - q) / 2) * ‖y‖ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (lqNormPow_nonneg q y) (lqNormPow_le_mul_norm_rpow hq y)
            (one_div_nonneg.mpr hq_pos.le)
      _ = (m : ℝ) ^ ((2 - q) / (2 * q)) * ‖y‖ := by
          rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg m) _)
            (Real.rpow_nonneg (norm_nonneg y) q), ← Real.rpow_mul (Nat.cast_nonneg m),
            ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          congr 2; ring

/-- Coordinatewise absolute power $|y|^a = (|y_1|^a, \ldots, |y_m|^a)^\top$. -/
noncomputable def absVecPow (a : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ |y.ofLp i| ^ a)

theorem absVecPow_def (a : ℝ) {m : ℕ} :
    absVecPow a (m := m) = fun y ↦ WithLp.toLp 2 (fun i ↦ |y.ofLp i| ^ a) := rfl

@[simp, grind =] theorem absVecPow_ofLp_apply (a : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : (absVecPow a y).ofLp i = |y.ofLp i| ^ a := rfl

theorem absVecPow_zero {a : ℝ} (ha : 0 < a) {m : ℕ} :
    absVecPow a (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  WithLp.ofLp_injective 2 (funext fun _ ↦ by simp [Real.zero_rpow ha.ne'])

/-- Scalar signed power $\mathrm{sign}(x) |x|^a$. -/
noncomputable def signedPowScalar (a x : ℝ) : ℝ := Real.sign x * |x| ^ a

theorem signedPowScalar_def (a x : ℝ) : signedPowScalar a x = Real.sign x * |x| ^ a := rfl

@[simp, grind =] theorem signedPowScalar_apply (a x : ℝ) :
    signedPowScalar a x = Real.sign x * |x| ^ a := rfl

theorem signedPowScalar_zero (a : ℝ) : signedPowScalar a 0 = 0 := by simp [signedPowScalar_apply]

theorem signedPowScalar_neg (a x : ℝ) : signedPowScalar a (-x) = -signedPowScalar a x := by
  simp [signedPowScalar_apply, Real.sign_neg, neg_mul]

theorem abs_signedPowScalar {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |signedPowScalar a x| = |x| ^ a := by
  rw [signedPowScalar_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_neg, abs_one, one_mul]
  · simp [Real.zero_rpow ha.ne']
  · rw [Real.sign_of_pos hx, abs_one, one_mul]

theorem mul_signedPowScalar {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x * signedPowScalar a x = |x| ^ (a + 1) := by
  rw [signedPowScalar_apply, ← mul_assoc]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, mul_neg_one, abs_of_neg hx, Real.rpow_add (neg_pos.mpr hx),
      Real.rpow_one, mul_comm]
  · simp [Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  · rw [Real.sign_of_pos hx, mul_one, abs_of_pos hx, Real.rpow_add hx, Real.rpow_one, mul_comm]

/-- Coordinatewise signed power $\mathrm{sign}(y) \circ |y|^a$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def signedPowVec (a : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ signedPowScalar a (y.ofLp i))

theorem signedPowVec_def (a : ℝ) {m : ℕ} :
    signedPowVec a (m := m) = fun y ↦ WithLp.toLp 2 (fun i ↦ signedPowScalar a (y.ofLp i)) := rfl

@[simp, grind =] theorem signedPowVec_ofLp_apply (a : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : (signedPowVec a y).ofLp i = signedPowScalar a (y.ofLp i) := rfl

theorem signedPowVec_zero (a : ℝ) {m : ℕ} : signedPowVec a (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  WithLp.ofLp_injective 2 (funext fun _ ↦ by simp [signedPowScalar_apply])

theorem signedPowVec_neg (a : ℝ) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    signedPowVec a (-y) = -signedPowVec a y :=
  WithLp.ofLp_injective 2 (funext fun i ↦ signedPowScalar_neg a (y.ofLp i))

theorem norm_signedPowVec_eq_norm_absVecPow {a : ℝ} (ha : 0 < a) {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) : ‖signedPowVec a y‖ = ‖absVecPow a y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_abs_sq, norm_sq_eq_sum_abs_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signedPowVec_ofLp_apply, absVecPow_ofLp_apply, abs_signedPowScalar ha,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)]

/-- Duality identity `⟪signedPowVec (q - 1) y, y⟫_ℝ = lqNormPow q y` for `1 < q`. -/
theorem inner_signedPowVec_self {q : ℝ} (hq : 1 < q) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ⟪signedPowVec (q - 1) y, y⟫_ℝ = lqNormPow q y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, lqNormPow_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signedPowVec_ofLp_apply, mul_signedPowScalar (sub_pos.mpr hq), sub_add_cancel]

theorem inner_self_signedPowVec {q : ℝ} (hq : 1 < q) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, signedPowVec (q - 1) y⟫_ℝ = lqNormPow q y := by
  rw [real_inner_comm, inner_signedPowVec_self hq]

/-- For `q ∈ (1, 2]`, `‖signedPowVec (q - 1) y‖ ≤ (m : ℝ) ^ ((2 - q) / 2) * ‖y‖ ^ (q - 1)`. -/
theorem norm_signedPowVec_le_mul_norm_rpow {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖signedPowVec (q - 1) y‖ ≤ (m : ℝ) ^ ((2 - q) / 2) * ‖y‖ ^ (q - 1) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq.1
  rcases Nat.eq_zero_or_pos m with rfl | _
  · rw [Subsingleton.elim y 0, signedPowVec_zero, norm_zero, Real.zero_rpow hq1.ne', mul_zero]
  · refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        (Real.rpow_nonneg (norm_nonneg y) _))).mp ?_
    calc ‖signedPowVec (q - 1) y‖ ^ 2
        = ∑ i : Fin m, |y.ofLp i| ^ (2 * (q - 1)) := by
          rw [norm_signedPowVec_eq_norm_absVecPow hq1, norm_sq_eq_sum_abs_sq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [absVecPow_ofLp_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), mul_comm]
      _ ≤ (m : ℝ) ^ ((2 - 2 * (q - 1)) / 2) * ‖y‖ ^ (2 * (q - 1)) :=
          sum_abs_rpow_le_card_mul_norm_rpow (by linarith) (by linarith [hq.2]) y
      _ = ((m : ℝ) ^ ((2 - q) / 2) * ‖y‖ ^ (q - 1)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_two ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m),
            ← Real.rpow_two (‖y‖ ^ _), ← Real.rpow_mul (norm_nonneg y)]
          congr 2 <;> ring

theorem norm_signedPowVec_le_mul_lqNorm_rpow {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖signedPowVec (q - 1) y‖ ≤ (m : ℝ) ^ ((2 - q) / 2) * lqNorm q y ^ (q - 1) :=
  (norm_signedPowVec_le_mul_norm_rpow hq y).trans <|
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg y) (norm_le_lqNorm hq y) (sub_nonneg.mpr hq.1.le))
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- Feasibility-recovery identity when `lam = ρ • signedPowVec (q - 1) y` (`0 < ρ`, `1 < q`). -/
theorem norm_eq_norm_absVecPow_div_of_eq_smul_signedPowVec {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ)
    {m : ℕ} {y lam : EuclideanSpace ℝ (Fin m)} (hlam : lam = ρ • signedPowVec (q - 1) y) :
    ‖y‖ = ‖absVecPow (1 / (q - 1)) lam‖ / ρ ^ (1 / (q - 1)) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hρp : 0 < ρ ^ (1 / (q - 1)) := Real.rpow_pos_of_pos hρ _
  have hcoord : ∀ i : Fin m,
      (absVecPow (1 / (q - 1)) lam).ofLp i = ρ ^ (1 / (q - 1)) * |y.ofLp i| := fun i ↦ by
    rw [absVecPow_ofLp_apply, hlam, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      signedPowVec_ofLp_apply, abs_mul, abs_of_pos hρ, abs_signedPowScalar hq1,
      Real.mul_rpow hρ.le (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hq1.ne', Real.rpow_one]
  have hnorm : ‖absVecPow (1 / (q - 1)) lam‖ = ρ ^ (1 / (q - 1)) * ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hρp.le (norm_nonneg y))).mp ?_
    rw [norm_sq_eq_sum_abs_sq, mul_pow, norm_sq_eq_sum_abs_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, abs_mul, abs_of_pos hρp, abs_abs, mul_pow]
  rw [hnorm, mul_div_cancel_left₀ _ hρp.ne']

theorem norm_absVecPow_inv_sub_one_le_norm_rpow {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ}
    (lam : EuclideanSpace ℝ (Fin m)) :
    ‖absVecPow (1 / (q - 1)) lam‖ ≤ ‖lam‖ ^ (1 / (q - 1)) := by
  have hp : 1 ≤ 1 / (q - 1) := (one_le_div (sub_pos.mpr hq.1)).mpr (by linarith [hq.2])
  refine (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg lam) _)).mp ?_
  calc ‖absVecPow (1 / (q - 1)) lam‖ ^ 2
      = ∑ i : Fin m, (|lam.ofLp i| ^ 2) ^ (1 / (q - 1)) := by
        rw [norm_sq_eq_sum_abs_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [absVecPow_ofLp_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_two (|lam.ofLp i| ^ _), ← Real.rpow_mul (abs_nonneg _), mul_comm,
          Real.rpow_mul (abs_nonneg _), Real.rpow_two]
    _ ≤ (∑ i : Fin m, |lam.ofLp i| ^ 2) ^ (1 / (q - 1)) :=
        sum_rpow_le_rpow_sum_of_one_le Finset.univ _ (fun _ _ ↦ sq_nonneg _) hp
    _ = (‖lam‖ ^ (1 / (q - 1))) ^ 2 := by
        rw [← norm_sq_eq_sum_abs_sq, ← Real.rpow_two ‖lam‖, ← Real.rpow_mul (norm_nonneg lam),
          mul_comm, Real.rpow_mul (norm_nonneg lam), Real.rpow_two]

theorem norm_absVecPow_inv_sub_one_le_lqNorm_rpow {q : ℝ} (hq : q ∈ Ioc 1 2) {m : ℕ}
    (lam : EuclideanSpace ℝ (Fin m)) :
    ‖absVecPow (1 / (q - 1)) lam‖ ≤ lqNorm q lam ^ (1 / (q - 1)) :=
  (norm_absVecPow_inv_sub_one_le_norm_rpow hq lam).trans <|
    Real.rpow_le_rpow (norm_nonneg lam) (norm_le_lqNorm hq lam)
      (one_div_nonneg.mpr (sub_nonneg.mpr hq.1.le))

theorem norm_le_div_rpow_of_eq_smul_signedPowVec {q ρ : ℝ} (hq : q ∈ Ioc 1 2) (hρ : 0 < ρ)
    {m : ℕ} {y lam : EuclideanSpace ℝ (Fin m)} (hlam : lam = ρ • signedPowVec (q - 1) y) :
    ‖y‖ ≤ (‖lam‖ / ρ) ^ (1 / (q - 1)) ∧ ‖y‖ ≤ (lqNorm q lam / ρ) ^ (1 / (q - 1)) := by
  have hρp : 0 < ρ ^ (1 / (q - 1)) := Real.rpow_pos_of_pos hρ _
  have heq := norm_eq_norm_absVecPow_div_of_eq_smul_signedPowVec hq.1 hρ hlam
  refine ⟨?_, ?_⟩
  · rw [heq, Real.div_rpow (norm_nonneg lam) hρ.le]
    exact div_le_div_of_nonneg_right (norm_absVecPow_inv_sub_one_le_norm_rpow hq lam) hρp.le
  · rw [heq, Real.div_rpow (lqNorm_nonneg q lam) hρ.le]
    exact div_le_div_of_nonneg_right (norm_absVecPow_inv_sub_one_le_lqNorm_rpow hq lam) hρp.le

/-! ### 2. Problem Setup, Linearizations, Jacobian Matrix, and `NonlinearProgram` Bridge -/

section SetupAndAssumptions

variable {n m : ℕ}

/-- Feasible set $\{x \in \mathbb{R}^n \mid F(x) = 0\}$ of the equality-constrained problem. -/
def feasibleSet (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | F x = 0}

theorem feasibleSet_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    feasibleSet F = {x | F x = 0} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet F ↔ F x = 0 := Iff.rfl

/-- Well-posedness: `feasibleSet F` is nonempty and `f` is bounded below on `feasibleSet F`. -/
def IsWellPosedProblem (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (feasibleSet F).Nonempty ∧ BddBelow (f '' feasibleSet F)

theorem isWellPosedProblem_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsWellPosedProblem f F = ((feasibleSet F).Nonempty ∧ BddBelow (f '' feasibleSet F)) := rfl

@[simp, grind =] theorem isWellPosedProblem_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsWellPosedProblem f F ↔ (feasibleSet F).Nonempty ∧ BddBelow (f '' feasibleSet F) := Iff.rfl

/-- Unconstrained first-order criticality predicate `∇ g x = 0`. -/
def IsCriticalPoint (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  gradient g x = 0

theorem isCriticalPoint_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint g x = (gradient g x = 0) := rfl

@[simp, grind =] theorem isCriticalPoint_iff (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsCriticalPoint g x ↔ gradient g x = 0 := Iff.rfl

/-- Linearized objective model $l_f(x; \bar{x}) = f(\bar{x}) + \langle \nabla f(\bar{x}),
x - \bar{x} \rangle$. -/
noncomputable def linObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) : ℝ := f xBar + ⟪gradient f xBar, x - xBar⟫_ℝ

theorem linObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    linObj f = fun x xBar ↦ f xBar + ⟪gradient f xBar, x - xBar⟫_ℝ := rfl

@[simp, grind =] theorem linObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    linObj f x xBar = f xBar + ⟪gradient f xBar, x - xBar⟫_ℝ := rfl

theorem linObj_self (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linObj f x x = f x := by simp [linObj_apply]

/-- Linearized constraint mapping $l_F(x; \bar{x}) = F(\bar{x}) + D F(\bar{x})(x - \bar{x})$. -/
noncomputable def linCon (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x xBar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  F xBar + fderiv ℝ F xBar (x - xBar)

theorem linCon_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    linCon F = fun x xBar ↦ F xBar + fderiv ℝ F xBar (x - xBar) := rfl

@[simp, grind =] theorem linCon_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    linCon F x xBar = F xBar + fderiv ℝ F xBar (x - xBar) := rfl

theorem linCon_self (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : linCon F x x = F x := by simp [linCon_apply]

/-- The $m \times n$ Jacobian matrix $J_F(x)$ of `F` at `x` in standard Euclidean coordinates. -/
noncomputable def jacobianMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i

theorem jacobianMatrix_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x = fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp, grind =] theorem jacobianMatrix_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobianMatrix F x i j = (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- The Euclidean linear map induced by `jacobianMatrix F x` coincides with `fderiv ℝ F x`. -/
@[simp] theorem toEuclideanLin_jacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x).toEuclideanLin = (fderiv ℝ F x).toLinearMap := by
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext; intro j
  apply WithLp.ofLp_injective 2; ext i
  change ((jacobianMatrix F x) *ᵥ (EuclideanSpace.basisFun (Fin n) ℝ j).ofLp) i =
    (fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i
  rw [EuclideanSpace.basisFun_apply]; simp [mulVec, dotProduct, jacobianMatrix_apply]

theorem jacobianMatrix_mulVec (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) : jacobianMatrix F x *ᵥ v.ofLp = (fderiv ℝ F x v).ofLp := by
  change ((jacobianMatrix F x).toEuclideanLin v).ofLp = (fderiv ℝ F x v).ofLp
  rw [toEuclideanLin_jacobianMatrix]; rfl

/-- The Euclidean linear map induced by `(jacobianMatrix F x)ᵀ` coincides with
`(fderiv ℝ F x).adjoint`. -/
@[simp] theorem toEuclideanLin_transpose_jacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x)ᵀ.toEuclideanLin = (fderiv ℝ F x).adjoint.toLinearMap := by
  ext u : 1; apply ext_inner_right ℝ; intro v
  calc ⟪(jacobianMatrix F x)ᵀ.toEuclideanLin u, v⟫_ℝ
      = v.ofLp ⬝ᵥ ((jacobianMatrix F x)ᵀ *ᵥ u.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
    _ = u.ofLp ⬝ᵥ (jacobianMatrix F x *ᵥ v.ofLp) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    _ = ⟪u, (jacobianMatrix F x).toEuclideanLin v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    _ = ⟪u, fderiv ℝ F x v⟫_ℝ := by rw [toEuclideanLin_jacobianMatrix]; rfl
    _ = ⟪(fderiv ℝ F x).adjoint u, v⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left _ v u).symm

/-- Spectral ($\ell_2$-operator) norm identity `‖jacobianMatrix F x‖ = ‖fderiv ℝ F x‖`. -/
theorem l2_opNorm_jacobianMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ‖jacobianMatrix F x‖ = ‖fderiv ℝ F x‖ := by
  rw [Matrix.l2_opNorm_def]; congr 1; ext1 v
  change (jacobianMatrix F x).toEuclideanLin v = fderiv ℝ F x v
  rw [toEuclideanLin_jacobianMatrix]; rfl

theorem l2_opNorm_jacobianMatrix_sub (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖jacobianMatrix F x - jacobianMatrix F y‖ = ‖fderiv ℝ F x - fderiv ℝ F y‖ := by
  rw [Matrix.l2_opNorm_def]; congr 1; ext1 v
  change (jacobianMatrix F x - jacobianMatrix F y).toEuclideanLin v =
    (fderiv ℝ F x - fderiv ℝ F y) v
  rw [map_sub, toEuclideanLin_jacobianMatrix, toEuclideanLin_jacobianMatrix]; rfl

/-- Canonical embedding of $\min \{f(x) \mid F(x) = 0\}$ into `Optimization.NonlinearProgram`. -/
def toNonlinearProgram (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) Empty where
  obj := f
  eqCon i x := (F x).ofLp i
  ineqCon := Empty.elim

theorem toNonlinearProgram_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    toNonlinearProgram f F =
      { obj := f, eqCon := fun i x ↦ (F x).ofLp i, ineqCon := Empty.elim } := rfl

@[simp, grind =] theorem toNonlinearProgram_obj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (toNonlinearProgram f F).obj = f := rfl

@[simp, grind =] theorem toNonlinearProgram_eqCon (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (toNonlinearProgram f F).eqCon i = fun x ↦ (F x).ofLp i := rfl

@[simp] theorem feasibleSet_toNonlinearProgram (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (toNonlinearProgram f F).feasibleSet = feasibleSet F := by
  ext x
  simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, toNonlinearProgram_eqCon, IsEmpty.forall_iff,
    and_true, mem_feasibleSet_iff]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (funext h), fun h i ↦ by rw [h]; rfl⟩

/-- Feasibility in `toNonlinearProgram f F` is equivalent to `F x = 0`. -/
theorem isFeasible_toNonlinearProgram_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (toNonlinearProgram f F).IsFeasible x ↔ F x = 0 := by
  rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff, feasibleSet_toNonlinearProgram,
    mem_feasibleSet_iff]

private lemma hasGradientAt_inner_comp
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (u : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y ↦ ⟪u, F y⟫_ℝ) ((fderiv ℝ F x).adjoint u) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun y ↦ ⟪u, F y⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).comp (fderiv ℝ F x)) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).hasFDerivAt.comp x hF.hasFDerivAt
  exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦
    (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ F x) v u).symm)

private lemma hasGradientAt_coord_of_differentiableAt
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (i : Fin m) :
    HasGradientAt (fun y ↦ (F y).ofLp i)
      ((fderiv ℝ F x).adjoint (EuclideanSpace.single i 1)) x := by
  have heq : (fun y ↦ (F y).ofLp i) = fun y ↦ ⟪EuclideanSpace.single i (1 : ℝ), F y⟫_ℝ := by
    ext y; rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
  exact heq ▸ hasGradientAt_inner_comp hF (EuclideanSpace.single i 1)

private lemma sum_smul_single_eq_toLp (μ : Fin m → ℝ) :
    ∑ i : Fin m, μ i • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin m)) =
      WithLp.toLp 2 μ :=
  WithLp.ofLp_injective 2 (funext fun j ↦ by simp [Pi.single_apply])

private lemma sum_smul_gradient_coord_eq_adjoint
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (μ : Fin m → ℝ) :
    ∑ i : Fin m, μ i • gradient (fun y ↦ (F y).ofLp i) x =
      (fderiv ℝ F x).adjoint (WithLp.toLp 2 μ) := by
  calc ∑ i : Fin m, μ i • gradient (fun y ↦ (F y).ofLp i) x
      = ∑ i : Fin m, μ i • (fderiv ℝ F x).adjoint (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [(hasGradientAt_coord_of_differentiableAt hF i).gradient]
    _ = (fderiv ℝ F x).adjoint (∑ i : Fin m, μ i • EuclideanSpace.single i 1) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
    _ = (fderiv ℝ F x).adjoint (WithLp.toLp 2 μ) := by rw [sum_smul_single_eq_toLp]

private lemma injective_adjoint_iff_surjective
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Function.Injective L.adjoint ↔ Function.Surjective L := by
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range L.toLinearMap
  refine ⟨fun hinj ↦ ?_, fun hsurj u₁ u₂ heq ↦ ?_⟩
  · change Function.Surjective L.toLinearMap
    rw [← LinearMap.range_eq_top, ← R.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    have hadj : L.adjoint u = 0 := ext_inner_right ℝ fun v ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact (Submodule.mem_orthogonal' R u).mp hu (L v) ⟨v, rfl⟩
    exact hinj (hadj.trans (map_zero _).symm)
  · refine ext_inner_right ℝ fun w ↦ ?_
    obtain ⟨v, rfl⟩ := hsurj w
    rw [← ContinuousLinearMap.adjoint_inner_left, heq, ContinuousLinearMap.adjoint_inner_left]

/-- For `F` differentiable at `x`, `(toNonlinearProgram f F).HasLICQ x` holds iff
`(fderiv ℝ F x).adjoint` is injective. -/
theorem hasLICQ_toNonlinearProgram_iff_injective_adjoint (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    (toNonlinearProgram f F).HasLICQ x ↔ Function.Injective (fderiv ℝ F x).adjoint := by
  rw [(toNonlinearProgram f F).hasLICQ_iff_gradient, Fintype.linearIndependent_iff]
  refine ⟨fun hlin u₁ u₂ heq ↦ ?_, fun hinj c hc k ↦ ?_⟩
  · have hdiff : (fderiv ℝ F x).adjoint (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
    have hsum : ∑ k : Fin m ⊕ {j : Empty // (toNonlinearProgram f F).ineqCon j x = 0},
        Sum.elim (u₁ - u₂).ofLp (fun j ↦ Empty.elim j.1) k •
          Sum.elim (fun i : Fin m ↦ gradient ((toNonlinearProgram f F).eqCon i) x)
            (fun j ↦ gradient ((toNonlinearProgram f F).ineqCon j.1) x) k = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, toNonlinearProgram_eqCon, Fintype.sum_empty, add_zero]
      rwa [sum_smul_gradient_coord_eq_adjoint hF]
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (funext fun i ↦ hlin _ hsum (Sum.inl i)))
  · cases k with
    | inr j => exact Empty.elim j.1
    | inl i =>
      rw [Fintype.sum_sum_type] at hc
      simp only [Sum.elim_inl, toNonlinearProgram_eqCon, Fintype.sum_empty, add_zero] at hc
      rw [sum_smul_gradient_coord_eq_adjoint hF] at hc
      exact congr_fun (congrArg WithLp.ofLp (hinj (hc.trans (map_zero _).symm))) i

theorem hasLICQ_toNonlinearProgram_iff_surjective_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    (toNonlinearProgram f F).HasLICQ x ↔ Function.Surjective (fderiv ℝ F x) :=
  (hasLICQ_toNonlinearProgram_iff_injective_adjoint f hF).trans
    (injective_adjoint_iff_surjective (fderiv ℝ F x))

/-! ### 3. Standing Assumptions, Remarks, and Segment Taylor Bounds -/

/-- Objective sublevel set $\mathcal{S}_\alpha^0 = \{x \in \mathbb{R}^n \mid f(x) \le \alpha\}$. -/
def sublevelSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x ≤ α}

theorem sublevelSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    sublevelSet f α = {x | f x ≤ α} := rfl

@[simp, grind =] theorem mem_sublevelSet_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ sublevelSet f α ↔ f x ≤ α := Iff.rfl

theorem sublevelSet_mono (f : EuclideanSpace ℝ (Fin n) → ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    sublevelSet f α ⊆ sublevelSet f β := fun _ hx ↦ le_trans hx hαβ

/-- Compact-sublevel-set assumption: `sublevelSet f α` is compact for every `α : ℝ`. -/
def HasCompactSublevels (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ α : ℝ, IsCompact (sublevelSet f α)

theorem hasCompactSublevels_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSublevels f = ∀ α : ℝ, IsCompact (sublevelSet f α) := rfl

@[simp, grind =] theorem hasCompactSublevels_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSublevels f ↔ ∀ α : ℝ, IsCompact (sublevelSet f α) := Iff.rfl

/-- Coercive continuous objectives on $\mathbb{R}^n$ satisfy `HasCompactSublevels`. -/
theorem hasCompactSublevels_of_continuous_tendsto_cobounded
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    (hf_coerc : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop) :
    HasCompactSublevels f := fun α ↦ by
  have hcompl : (sublevelSet f α)ᶜ = {x : EuclideanSpace ℝ (Fin n) | α < f x} := by
    ext x; simp [sublevelSet_def]
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hf_cont)
    (Bornology.isBounded_def.mpr (hcompl ▸ hf_coerc.eventually (eventually_gt_atTop α)))

/-- Explicit-constant local smoothness and LICQ condition on `S`. -/
def HasLocalSmoothLICQOn (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) (Mf MF Lf LF : ℝ) : Prop :=
  0 < Mf ∧ 0 < MF ∧ 0 < Lf ∧ 0 < LF ∧
    (∀ x ∈ S, ‖gradient f x‖ ≤ Mf) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) ∧
    (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ MF) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ LF * ‖x - y‖) ∧
    (∀ x ∈ S, (toNonlinearProgram f F).HasLICQ x)

theorem hasLocalSmoothLICQOn_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) (Mf MF Lf LF : ℝ) :
    HasLocalSmoothLICQOn f F S Mf MF Lf LF =
      (0 < Mf ∧ 0 < MF ∧ 0 < Lf ∧ 0 < LF ∧
        (∀ x ∈ S, ‖gradient f x‖ ≤ Mf) ∧
        (∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) ∧
        (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ MF) ∧
        (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ LF * ‖x - y‖) ∧
        (∀ x ∈ S, (toNonlinearProgram f F).HasLICQ x)) := rfl

@[simp, grind =] theorem hasLocalSmoothLICQOn_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) (Mf MF Lf LF : ℝ) :
    HasLocalSmoothLICQOn f F S Mf MF Lf LF ↔
      0 < Mf ∧ 0 < MF ∧ 0 < Lf ∧ 0 < LF ∧
        (∀ x ∈ S, ‖gradient f x‖ ≤ Mf) ∧
        (∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) ∧
        (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ MF) ∧
        (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ LF * ‖x - y‖) ∧
        (∀ x ∈ S, (toNonlinearProgram f F).HasLICQ x) := Iff.rfl

theorem HasLocalSmoothLICQOn.mono {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S S' : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF : ℝ}
    (h : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hsub : S' ⊆ S) :
    HasLocalSmoothLICQOn f F S' Mf MF Lf LF :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun x hx ↦ h.2.2.2.2.1 x (hsub hx),
    fun x hx y hy ↦ h.2.2.2.2.2.1 x (hsub hx) y (hsub hy),
    fun x hx ↦ h.2.2.2.2.2.2.1 x (hsub hx),
    fun x hx y hy ↦ h.2.2.2.2.2.2.2.1 x (hsub hx) y (hsub hy),
    fun x hx ↦ h.2.2.2.2.2.2.2.2 x (hsub hx)⟩

/-- Existential local smoothness and LICQ condition on `S`. -/
def HasLocalSmoothLICQ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ Mf MF Lf LF, HasLocalSmoothLICQOn f F S Mf MF Lf LF

theorem hasLocalSmoothLICQ_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    HasLocalSmoothLICQ f F S = ∃ Mf MF Lf LF, HasLocalSmoothLICQOn f F S Mf MF Lf LF := rfl

@[simp, grind =] theorem hasLocalSmoothLICQ_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    HasLocalSmoothLICQ f F S ↔ ∃ Mf MF Lf LF, HasLocalSmoothLICQOn f F S Mf MF Lf LF := Iff.rfl

/-- **Uniform smallest-singular-value lower bound from LICQ on a compact set**: if `S` is compact,
`F` is $C^1$, and LICQ holds on `S`, then
`∃ σ > 0, ∀ x ∈ S, ∀ u, σ * ‖u‖ ≤ ‖(fderiv ℝ F x).adjoint u‖`. -/
theorem exists_pos_adjoint_lower_bound_of_hasLICQ {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hF : ContDiff ℝ 1 F)
    (hlicq : ∀ x ∈ S, (toNonlinearProgram f F).HasLICQ x) :
    ∃ σ > 0, ∀ x ∈ S, ∀ u : EuclideanSpace ℝ (Fin m), σ * ‖u‖ ≤ ‖(fderiv ℝ F x).adjoint u‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_lt_one, fun _ _ u ↦ ?_⟩
    rw [Subsingleton.elim u 0, norm_zero, map_zero, norm_zero, mul_zero]
  · by_cases hSne : S.Nonempty
    · let U : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
      let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := S ×ˢ U
      have hK_comp : IsCompact K := hS.prod (isCompact_sphere 0 1)
      have hK_ne : K.Nonempty := hSne.prod ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp [U]⟩
      let φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
        fun p ↦ ‖(fderiv ℝ F p.1).adjoint p.2‖
      have hφ_cont : Continuous φ := by
        have hadj : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
            (fderiv ℝ F p.1).adjoint) :=
          ContinuousLinearMap.adjoint.continuous.comp
            ((hF.continuous_fderiv one_ne_zero).comp continuous_fst)
        exact continuous_norm.comp
          (isBoundedBilinearMap_apply.continuous.comp (hadj.prodMk continuous_snd))
      obtain ⟨⟨x₀, u₀⟩, hx₀u₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hφ_cont.continuousOn
      have hu₀_norm : ‖u₀‖ = 1 := by simpa [U] using hx₀u₀.2
      have hinj₀ : Function.Injective (fderiv ℝ F x₀).adjoint :=
        (hasLICQ_toNonlinearProgram_iff_injective_adjoint f
          (hF.differentiable one_ne_zero x₀)).mp (hlicq x₀ hx₀u₀.1)
      have hσ_pos : 0 < φ (x₀, u₀) := norm_pos_iff.mpr fun h0 ↦ by
        have hu0 : u₀ = 0 := hinj₀ (h0.trans (map_zero _).symm)
        rw [hu0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
      refine ⟨φ (x₀, u₀), hσ_pos, fun x hx u ↦ ?_⟩
      by_cases hu : u = 0
      · subst hu; simp
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hle : φ (x₀, u₀) ≤ φ (x, ‖u‖⁻¹ • u) := hmin (show (x, ‖u‖⁻¹ • u) ∈ K from
          ⟨hx, by simp [U, norm_smul, inv_mul_cancel₀ hu_pos.ne']⟩)
        simp only [φ, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at hle
        linarith [(le_inv_mul_iff₀ hu_pos).mp hle]
    · rw [not_nonempty_iff_eq_empty] at hSne; subst hSne
      exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩

/-- **Converse uniform singular-value criterion for LICQ** on `S`. -/
theorem hasLICQ_of_pos_adjoint_lower_bound (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hdiff : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hbound : ∃ σ > 0, ∀ x ∈ S, ∀ u : EuclideanSpace ℝ (Fin m),
      σ * ‖u‖ ≤ ‖(fderiv ℝ F x).adjoint u‖) :
    ∀ x ∈ S, (toNonlinearProgram f F).HasLICQ x := by
  obtain ⟨σ, hσ, hle⟩ := hbound; intro x hx
  rw [hasLICQ_toNonlinearProgram_iff_injective_adjoint f (hdiff x hx)]
  intro u₁ u₂ heq
  have hle0 : σ * ‖u₁ - u₂‖ ≤ 0 := by simpa [map_sub, heq] using hle x hx (u₁ - u₂)
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle0 hσ) (norm_nonneg _)))

private lemma add_smul_sub_mem_segment {xBar x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : xBar + t • (x - xBar) ∈ segment ℝ xBar x := by
  rw [show xBar + t • (x - xBar) = (1 - t) • xBar + t • x by
    rw [sub_smul, one_smul, smul_sub]; abel, segment_eq_image]
  exact ⟨t, ht, rfl⟩

/-- Two-sided objective Taylor remainder `|f x - linObj f x xBar| ≤ (Lf / 2) * ‖x - xBar‖ ^ 2`. -/
theorem abs_sub_linObj_le_of_segment_subset
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    (hAssump : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hf : Differentiable ℝ f) (hseg : segment ℝ xBar x ⊆ S) :
    |f x - linObj f x xBar| ≤ (Lf / 2) * ‖x - xBar‖ ^ 2 := by
  have hbound := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    (f := f) (S := S) (x := xBar) (d := x - xBar) (α := 1) (L := Lf)
    zero_le_one (fun _ ht ↦ hseg (add_smul_sub_mem_segment ht))
    (fun z _ ↦ hf z) hAssump.2.2.2.2.2.1
  simpa only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one, linObj_apply,
    sub_add_eq_sub_sub] using hbound

/-- Upper objective descent bound `f x - linObj f x xBar ≤ (Lf / 2) * ‖x - xBar‖ ^ 2`. -/
theorem sub_linObj_le_of_segment_subset
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    (hAssump : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hf : Differentiable ℝ f) (hseg : segment ℝ xBar x ⊆ S) :
    f x - linObj f x xBar ≤ (Lf / 2) * ‖x - xBar‖ ^ 2 :=
  (le_abs_self _).trans (abs_sub_linObj_le_of_segment_subset hAssump hf hseg)

/-- Vector constraint Taylor remainder `‖F x - linCon F x xBar‖ ≤ (LF / 2) * ‖x - xBar‖ ^ 2`. -/
theorem norm_sub_linCon_le_of_segment_subset
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Mf MF Lf LF : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    (hAssump : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hF : Differentiable ℝ F) (hseg : segment ℝ xBar x ⊆ S) :
    ‖F x - linCon F x xBar‖ ≤ (LF / 2) * ‖x - xBar‖ ^ 2 := by
  have hbound := Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment
    (c := F) (S := S) (x := xBar) (d := x - xBar) (α := 1) (L := LF)
    zero_le_one (fun _ ht ↦ hseg (add_smul_sub_mem_segment ht))
    (fun z _ ↦ hF z) hAssump.2.2.2.2.2.2.2.1
  simpa only [one_smul, add_sub_cancel, one_pow, mul_one, linCon_apply,
    sub_add_eq_sub_sub] using hbound

/-- Explicit-bound unit-violation assumption: `f x ≤ αBar` whenever `‖F x‖ ≤ 1`. -/
def BoundedOnUnitViolation (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (αBar : ℝ) : Prop :=
  ∀ x, ‖F x‖ ≤ 1 → f x ≤ αBar

theorem boundedOnUnitViolation_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (αBar : ℝ) :
    BoundedOnUnitViolation f F αBar = (∀ x, ‖F x‖ ≤ 1 → f x ≤ αBar) := rfl

@[simp, grind =] theorem boundedOnUnitViolation_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (αBar : ℝ) :
    BoundedOnUnitViolation f F αBar ↔ ∀ x, ‖F x‖ ≤ 1 → f x ≤ αBar := Iff.rfl

/-- Existential unit-violation boundedness assumption. -/
def HasBoundedOnUnitViolation (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ αBar, BoundedOnUnitViolation f F αBar

theorem hasBoundedOnUnitViolation_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    HasBoundedOnUnitViolation f F = ∃ αBar, BoundedOnUnitViolation f F αBar := rfl

@[simp, grind =] theorem hasBoundedOnUnitViolation_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    HasBoundedOnUnitViolation f F ↔ ∃ αBar, BoundedOnUnitViolation f F αBar := Iff.rfl

theorem hasBoundedOnUnitViolation_of_isCompact
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hK : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖F x‖ ≤ 1}) :
    HasBoundedOnUnitViolation f F := by
  obtain ⟨αBar, hαBar⟩ := (hK.image hf).bddAbove
  exact ⟨αBar, fun x hx ↦ hαBar ⟨x, hx, rfl⟩⟩

/-! ### 4. $\ell_q$ Penalty Function, Infima, and Calculus -/

/-- The $\ell_q$ penalty function $\mathcal{P}^q_\rho(x) = f(x) + \frac{\rho}{q} \|F(x)\|_q^q$. -/
noncomputable def penaltyFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := f x + (ρ / q) * lqNormPow q (F x)

theorem penaltyFun_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ) :
    penaltyFun f F q ρ = fun x ↦ f x + (ρ / q) * lqNormPow q (F x) := rfl

@[simp, grind =] theorem penaltyFun_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    penaltyFun f F q ρ x = f x + (ρ / q) * lqNormPow q (F x) := rfl

theorem penaltyFun_eq_obj_of_mem_feasibleSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 < q) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet F) : penaltyFun f F q ρ x = f x := by
  rw [penaltyFun_apply, (mem_feasibleSet_iff F).mp hx, lqNormPow_zero hq, mul_zero, add_zero]

theorem le_penaltyFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {q ρ : ℝ} (hρ : 0 ≤ ρ) (hq : 0 < q) :
    f x ≤ penaltyFun f F q ρ x :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hρ hq.le) (lqNormPow_nonneg q (F x)))

theorem penaltyFun_mono_rho (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {q ρ₀ ρ : ℝ} (hρ : ρ₀ ≤ ρ) (hq : 0 < q) :
    penaltyFun f F q ρ₀ x ≤ penaltyFun f F q ρ x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ hq.le)
    (lqNormPow_nonneg q (F x)))

/-- Global objective infimum $\bar{f} = \inf_{x \in \mathbb{R}^n} f(x)$. -/
noncomputable def objInf (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := sInf (Set.range f)

theorem objInf_def (f : EuclideanSpace ℝ (Fin n) → ℝ) : objInf f = sInf (Set.range f) := rfl

/-- Global penalty infimum $\underline{P} = \inf_{x \in \mathbb{R}^n} \mathcal{P}^q_\rho(x)$. -/
noncomputable def penaltyInf (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ) : ℝ :=
  sInf (Set.range (penaltyFun f F q ρ))

theorem penaltyInf_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ) :
    penaltyInf f F q ρ = sInf (Set.range (penaltyFun f F q ρ)) := rfl

/-- **Global lower-boundedness from compact sublevel sets** (via Cantor's intersection theorem on
`k ↦ sublevelSet f (-k)`, without requiring continuity of `f`). -/
theorem bddBelow_range_of_hasCompactSublevels {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasCompactSublevels f) : BddBelow (Set.range f) := by
  by_contra hnot
  let t : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ sublevelSet f (-(k : ℝ))
  have htd : ∀ k : ℕ, t (k + 1) ⊆ t k := fun k x hx ↦ by
    have hle : f x ≤ -((k + 1 : ℕ) : ℝ) := hx
    push_cast at hle; change f x ≤ -(k : ℝ); linarith
  have htn : ∀ k : ℕ, (t k).Nonempty := fun k ↦ by
    have hnlb : -(k : ℝ) ∉ lowerBounds (Set.range f) := fun hlb ↦ hnot ⟨-(k : ℝ), hlb⟩
    rw [mem_lowerBounds] at hnlb; push Not at hnlb
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hnlb; exact ⟨x, hx.le⟩
  obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (hf (-(0 : ℕ))) fun k ↦ (hf (-(k : ℝ))).isClosed
  obtain ⟨N, hN⟩ := exists_nat_gt (-f x₀)
  have hxN : f x₀ ≤ -(N : ℝ) := mem_iInter.mp hx₀ N
  linarith

theorem bddBelow_penaltyFun_of_hasCompactSublevels
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ : ℝ} (hf : HasCompactSublevels f) (hρ : 0 ≤ ρ) (hq : 0 < q) :
    BddBelow (Set.range (penaltyFun f F q ρ)) := by
  obtain ⟨B, hB⟩ := bddBelow_range_of_hasCompactSublevels hf
  refine ⟨B, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (hB ⟨x, rfl⟩).trans (le_penaltyFun f F x hρ hq)

theorem objInf_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasCompactSublevels f)
    (x : EuclideanSpace ℝ (Fin n)) : objInf f ≤ f x :=
  csInf_le (bddBelow_range_of_hasCompactSublevels hf) ⟨x, rfl⟩

theorem penaltyInf_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ : ℝ}
    (hf : HasCompactSublevels f) (hρ : 0 ≤ ρ) (hq : 0 < q)
    (x : EuclideanSpace ℝ (Fin n)) : penaltyInf f F q ρ ≤ penaltyFun f F q ρ x :=
  csInf_le (bddBelow_penaltyFun_of_hasCompactSublevels hf hρ hq) ⟨x, rfl⟩

theorem objInf_le_penaltyInf {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ : ℝ}
    (hf : HasCompactSublevels f) (hρ : 0 ≤ ρ) (hq : 0 < q) :
    objInf f ≤ penaltyInf f F q ρ := by
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  exact (objInf_le hf x).trans (le_penaltyFun f F x hρ hq)

theorem penaltyInf_mono_rho {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ₀ ρ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ : ρ₀ ≤ ρ) (hq : 0 < q) (hf : HasCompactSublevels f) :
    penaltyInf f F q ρ₀ ≤ penaltyInf f F q ρ := by
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  exact (penaltyInf_le hf hρ₀ hq x).trans (penaltyFun_mono_rho f F x hρ hq)

end SetupAndAssumptions

/-- Scalar derivative rule `HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * signedPowScalar (q - 1) t) t`
for `1 < q`. -/
theorem hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * signedPowScalar (q - 1) t) t := by
  have hne : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * signedPowScalar (q - 1) x) x := fun x hx ↦ by
    rcases hx.lt_or_gt with hneg | hpos
    · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 x] fun s : ℝ ↦ (-s) ^ q :=
        (eventually_lt_nhds hneg).mono fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
      refine ((Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hx))).comp x
        (hasDerivAt_neg x)).congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [signedPowScalar_apply, Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 x] fun s : ℝ ↦ s ^ q :=
        (eventually_gt_nhds hpos).mono fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
      refine (Real.hasDerivAt_rpow_const (Or.inl hx)).congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [signedPowScalar_apply, Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
  rcases ne_or_eq t 0 with ht | rfl
  · exact hne t ht
  · have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hcont : ContinuousAt (fun s : ℝ ↦ |s| ^ q) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr (zero_le_one.trans hq.le))
    have hd_cont : ContinuousAt (fun s : ℝ ↦ q * signedPowScalar (q - 1) s) 0 := by
      rw [Metric.continuousAt_iff]; intro ε hε
      have hq_pos : 0 < q := zero_lt_one.trans hq
      refine ⟨(ε / q) ^ (1 / (q - 1)), Real.rpow_pos_of_pos (div_pos hε hq_pos) _, fun s hs ↦ ?_⟩
      rw [signedPowScalar_zero, mul_zero, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos hq_pos, abs_signedPowScalar hq1]
      rw [dist_zero_right, Real.norm_eq_abs] at hs
      have hpow : |s| ^ (q - 1) < ε / q :=
        (Real.rpow_lt_rpow (abs_nonneg s) hs hq1).trans_eq <| by
          rw [← Real.rpow_mul (div_nonneg hε.le hq_pos.le), one_div_mul_cancel hq1.ne',
            Real.rpow_one]
      exact (lt_div_iff₀' hq_pos).mp hpow
    exact hasDerivAt_of_hasDerivAt_of_ne hne hcont hd_cont

/-- For `1 < q`, `HasGradientAt (lqNormPow q) (q • signedPowVec (q - 1) y) y`. -/
theorem hasGradientAt_lqNormPow {q : ℝ} (hq : 1 < q) {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (lqNormPow q) (q • signedPowVec (q - 1) y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, lqNormPow_def]
  have hcoord : ∀ i : Fin m, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ |z.ofLp i| ^ q)
      ((q * signedPowScalar (q - 1) (y.ofLp i)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1)) y := by
    intro i
    have hproj : HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i)
        (EuclideanSpace.single i 1) y := by
      simpa [ContinuousLinearMap.adjoint_id] using
        hasGradientAt_coord_of_differentiableAt (differentiableAt_id (x := y)) i
    exact (hasDerivAt_abs_rpow hq (y.ofLp i)).comp_hasFDerivAt y
      (hasGradientAt_iff_hasFDerivAt.mp hproj)
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner, signedPowVec_ofLp_apply]
  change q * signedPowScalar (q - 1) (y.ofLp i) * v.ofLp i =
    q * (v.ofLp i * signedPowScalar (q - 1) (y.ofLp i))
  ring

section Optimality

variable {n m : ℕ}

/-- Gradient formula (`HasGradientAt`) for $\mathcal{P}^q_\rho$ when `1 < q`. -/
theorem hasGradientAt_penaltyFun {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    HasGradientAt (penaltyFun f F q ρ)
      (gradient f x + (fderiv ℝ F x).adjoint (ρ • signedPowVec (q - 1) (F x))) x := by
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [hasGradientAt_iff_hasFDerivAt, penaltyFun_def]
  have hpen : HasFDerivAt (fun y ↦ lqNormPow q (F y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (q • signedPowVec (q - 1) (F x))).comp (fderiv ℝ F x)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_lqNormPow hq (F x))).comp x hF.hasFDerivAt
  refine (hf.hasGradientAt.hasFDerivAt.add (hpen.const_mul (ρ / q))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [map_add, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real]
  congr 1; field_simp

/-- Formula for `gradient (penaltyFun f F q ρ) x` when `1 < q`. -/
theorem gradient_penaltyFun {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    gradient (penaltyFun f F q ρ) x =
      gradient f x + (fderiv ℝ F x).adjoint (ρ • signedPowVec (q - 1) (F x)) :=
  (hasGradientAt_penaltyFun hq ρ hf hF).gradient

/-! ### 5. Exact and Approximate First-Order Solutions -/

/-- Exact first-order (Karush–Kuhn–Tucker) solution of $\min \{f(x) \mid F(x) = 0\}$. -/
def IsFirstOrderSol (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lam : EuclideanSpace ℝ (Fin m), gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0

theorem isFirstOrderSol_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsFirstOrderSol f F x =
      ∃ lam : EuclideanSpace ℝ (Fin m),
        gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0 := rfl

@[simp, grind =] theorem isFirstOrderSol_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsFirstOrderSol f F x ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0 := Iff.rfl

theorem isFirstOrderSol_iff_jacobianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsFirstOrderSol f F x ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        gradient f x + (jacobianMatrix F x)ᵀ.toEuclideanLin lam = 0 ∧ F x = 0 := by
  simp [isFirstOrderSol_iff]

/-- Equivalence with `(toNonlinearProgram f F).IsKKTPoint x (fun i ↦ -lam.ofLp i) Empty.elim` when
`F` is differentiable at `x`. -/
theorem isKKTPoint_toNonlinearProgram_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (lam : EuclideanSpace ℝ (Fin m)) :
    (toNonlinearProgram f F).IsKKTPoint x (fun i ↦ -lam.ofLp i) Empty.elim ↔
      gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0 := by
  rw [(toNonlinearProgram f F).isKKTPoint_iff_gradient, isFeasible_toNonlinearProgram_iff]
  simp only [IsEmpty.forall_iff, true_and, Fintype.sum_empty, sub_zero, toNonlinearProgram_obj,
    toNonlinearProgram_eqCon]
  rw [sum_smul_gradient_coord_eq_adjoint hF (fun i ↦ -lam.ofLp i)]
  have hneg : WithLp.toLp 2 (fun i : Fin m ↦ -lam.ofLp i) = -lam := rfl
  rw [hneg, map_neg, sub_neg_eq_add, and_comm]

theorem isFirstOrderSol_iff_exists_isKKTPoint (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    IsFirstOrderSol f F x ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        (toNonlinearProgram f F).IsKKTPoint x (fun i ↦ -lam.ofLp i) Empty.elim := by
  rw [isFirstOrderSol_iff]
  exact exists_congr fun lam ↦ (isKKTPoint_toNonlinearProgram_iff f hF lam).symm

theorem gradient_lagrangian_toNonlinearProgram {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x)
    (lam : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y ↦ (toNonlinearProgram f F).lagrangian y (fun i ↦ -lam.ofLp i) Empty.elim) x =
      gradient f x + (fderiv ℝ F x).adjoint lam := by
  have hEqDiff : ∀ i : Fin m, DifferentiableAt ℝ ((toNonlinearProgram f F).eqCon i) x := fun i ↦ by
    rw [toNonlinearProgram_eqCon]
    exact (hasGradientAt_coord_of_differentiableAt hF i).differentiableAt
  rw [(toNonlinearProgram f F).gradient_lagrangian _ _ hf hEqDiff (fun j ↦ Empty.elim j)]
  simp only [Fintype.sum_empty, sub_zero, toNonlinearProgram_obj, toNonlinearProgram_eqCon]
  rw [sum_smul_gradient_coord_eq_adjoint hF (fun i ↦ -lam.ofLp i)]
  have hneg : WithLp.toLp 2 (fun i : Fin m ↦ -lam.ofLp i) = -lam := rfl
  rw [hneg, map_neg, sub_neg_eq_add]

/-- Approximate $(\epsilon_1, \epsilon_2)$-first-order solution with positive constants
$\kappa_1, \kappa_2 > 0$. -/
def IsApproxFirstOrderSolWith (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ₁ κ₂ ε₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < κ₁ ∧ 0 < κ₂ ∧
    ∃ lam : EuclideanSpace ℝ (Fin m),
      ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ κ₁ * ε₁ ∧ ‖F x‖ ≤ κ₂ * ε₂

theorem isApproxFirstOrderSolWith_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ₁ κ₂ ε₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsApproxFirstOrderSolWith f F κ₁ κ₂ ε₁ ε₂ x =
      (0 < κ₁ ∧ 0 < κ₂ ∧
        ∃ lam : EuclideanSpace ℝ (Fin m),
          ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ κ₁ * ε₁ ∧ ‖F x‖ ≤ κ₂ * ε₂) := rfl

@[simp, grind =] theorem isApproxFirstOrderSolWith_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ₁ κ₂ ε₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsApproxFirstOrderSolWith f F κ₁ κ₂ ε₁ ε₂ x ↔
      0 < κ₁ ∧ 0 < κ₂ ∧
        ∃ lam : EuclideanSpace ℝ (Fin m),
          ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ κ₁ * ε₁ ∧ ‖F x‖ ≤ κ₂ * ε₂ := Iff.rfl

theorem isApproxFirstOrderSolWith_zero_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (x : EuclideanSpace ℝ (Fin n)) :
    IsApproxFirstOrderSolWith f F κ₁ κ₂ 0 0 x ↔ IsFirstOrderSol f F x := by
  simp [isApproxFirstOrderSolWith_iff, isFirstOrderSol_iff, hκ₁, hκ₂]

theorem IsFirstOrderSol.isApproxFirstOrderSolWith {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsFirstOrderSol f F x) {κ₁ κ₂ ε₁ ε₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    IsApproxFirstOrderSolWith f F κ₁ κ₂ ε₁ ε₂ x := by
  obtain ⟨lam, hstat, hfeas⟩ := hx
  exact ⟨hκ₁, hκ₂, lam, by rw [hstat, norm_zero]; exact mul_nonneg hκ₁.le hε₁,
    by rw [hfeas, norm_zero]; exact mul_nonneg hκ₂.le hε₂⟩

/-- Equal-tolerance $\epsilon$-first-order solution with scaling constants $\kappa_1, \kappa_2 > 0$.
-/
def IsEpsFirstOrderSolWith (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ₁ κ₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsApproxFirstOrderSolWith f F κ₁ κ₂ ε ε x

theorem isEpsFirstOrderSolWith_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ₁ κ₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsFirstOrderSolWith f F κ₁ κ₂ ε x = IsApproxFirstOrderSolWith f F κ₁ κ₂ ε ε x := rfl

@[simp, grind =] theorem isEpsFirstOrderSolWith_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (κ₁ κ₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsFirstOrderSolWith f F κ₁ κ₂ ε x ↔ IsApproxFirstOrderSolWith f F κ₁ κ₂ ε ε x := Iff.rfl

end Optimality

/-! ### 6. Joint Intended-Domain Satisfiability Witness on $\mathbb{R}^2$ -/

/-- **Nonlinear circle-constrained witness in $\mathbb{R}^2$ ($n = 2$, $m = 1$)**: for
$f(x) = \frac{1}{2}\|x\|^2$ and $F(x) = (\frac{1}{2}(\|x\|^2 - 1))$ on the compact annulus
$S = \{x \in \mathbb{R}^2 \mid 1/2 \le \|x\| \le 2\}$ containing the nonlinear feasible manifold
$S^1$, the problem is well-posed, has compact sublevel sets, satisfies `HasLocalSmoothLICQOn` on
`S` and `BoundedOnUnitViolation` globally, and admits an exact KKT solution $x^* = (1, 0) \in S$.
-/
theorem exists_joint_assumptions_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 2))) (xStar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧
      IsCompact S ∧ feasibleSet F ⊆ S ∧ xStar ∈ S ∧
      IsWellPosedProblem f F ∧ HasCompactSublevels f ∧
      HasLocalSmoothLICQOn f F S 2 2 1 1 ∧
      BoundedOnUnitViolation f F (3 / 2) ∧ IsFirstOrderSol f F xStar := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single 0 ((1 / 2 : ℝ) * (‖x‖ ^ 2 - 1))
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  have hf_has : ∀ x, HasGradientAt f x x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply]
  have hf_grad : ∀ x, gradient f x = x := fun x ↦ (hf_has x).gradient
  have hF_has : ∀ x, HasFDerivAt F (e0.comp (InnerProductSpace.toDual ℝ _ x)) x := fun x ↦ by
    have hEq : F = fun y ↦ e0 (f y - 1 / 2) := by
      ext y i; fin_cases i; simp [F, f, e0]; ring
    exact hEq ▸ e0.hasFDerivAt.comp x
      ((hasGradientAt_iff_hasFDerivAt.mp (hf_has x)).sub_const (1 / 2 : ℝ))
  have hF_diff : Differentiable ℝ F := fun x ↦ (hF_has x).differentiableAt
  have hF_fderiv : ∀ x, fderiv ℝ F x = e0.comp (InnerProductSpace.toDual ℝ _ x) :=
    fun x ↦ (hF_has x).fderiv
  have hf_cd : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasGradientAt_iff_hasFDerivAt.mp (hf_has x)).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ f = fun x ↦ InnerProductSpace.toDual ℝ _ x :=
      funext fun x ↦ (hasGradientAt_iff_hasFDerivAt.mp (hf_has x)).fderiv
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ _).continuous
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv, funext hF_fderiv]
    exact ⟨hF_diff, (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
      (EuclideanSpace ℝ (Fin 1)) e0).continuous.comp (InnerProductSpace.toDual ℝ _).continuous⟩
  have hadj : ∀ x u, (fderiv ℝ F x).adjoint u = (u.ofLp 0) • x := fun x u ↦
    ext_inner_right ℝ fun v ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, hF_fderiv x]
      simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, inner_smul_left, mul_comm]
  have he0_norm :
      ∀ z : EuclideanSpace ℝ (Fin 2), ‖e0.comp (InnerProductSpace.toDual ℝ _ z)‖ ≤ ‖z‖ :=
    fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v ↦ by
      simp only [e0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, InnerProductSpace.toDual_apply_apply, norm_smul,
        Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      exact abs_real_inner_le_norm z v
  have hxStar_norm : ‖xStar‖ = 1 := by simp [xStar]
  have hxStar_feas : xStar ∈ feasibleSet F :=
    (mem_feasibleSet_iff F).mpr <| WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i; simp [F, hxStar_norm]
  have hfeas_sub : feasibleSet F ⊆ S := fun x hx ↦ by
    have h0 : (F x).ofLp 0 = 0 := by rw [(mem_feasibleSet_iff F).mp hx]; rfl
    simp only [F, PiLp.single_eq_same] at h0
    have hsq : ‖x‖ ^ 2 = 1 := by linarith
    have hn : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    exact ⟨by linarith, by linarith⟩
  have hS_comp : IsCompact S := by
    have hsub : S = closedBall 0 2 ∩ {x | (1 / 2 : ℝ) ≤ ‖x‖} := by ext x; simp [S, and_comm]
    exact hsub ▸ (isCompact_closedBall 0 2).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hf_sub : HasCompactSublevels f := fun α ↦ by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_Iic.preimage (continuous_const.mul (continuous_norm.pow 2))) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (2 * α) + 1, fun x hx ↦ ?_⟩
    have hle : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ α := hx
    have hle2 : ‖x‖ ^ 2 ≤ max 0 (2 * α) := le_max_of_le_right (by linarith)
    nlinarith [norm_nonneg x, le_max_left (0 : ℝ) (2 * α)]
  refine ⟨f, F, S, xStar, hf_cd, hF_cd, hS_comp, hfeas_sub, hfeas_sub hxStar_feas,
    ⟨⟨xStar, hxStar_feas⟩, ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩⟩, hf_sub, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, zero_lt_one, zero_lt_one,
      fun x hx ↦ by rw [hf_grad]; exact hx.2,
      fun x _ y _ ↦ by rw [hf_grad, hf_grad, one_mul],
      fun x hx ↦ (hF_fderiv x ▸ he0_norm x).trans hx.2,
      fun x _ y _ ↦ ?_, fun x hx ↦ ?_⟩
    · have hsub :
          fderiv ℝ F x - fderiv ℝ F y = e0.comp (InnerProductSpace.toDual ℝ _ (x - y)) := by
        ext1 v; simp [hF_fderiv, map_sub]
      rw [hsub, one_mul]; exact he0_norm (x - y)
    · rw [hasLICQ_toNonlinearProgram_iff_injective_adjoint f (hF_diff x)]
      intro u₁ u₂ heq
      have hsmul : (u₁.ofLp 0 - u₂.ofLp 0) • x = 0 := by
        rw [sub_smul, ← hadj x u₁, ← hadj x u₂, heq, sub_self]
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        have h1 : (1 / 2 : ℝ) ≤ ‖x‖ := hx.1; rw [h0, norm_zero] at h1; linarith
      have hc : u₁.ofLp 0 = u₂.ofLp 0 :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hx_ne)
      exact WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact hc)
  · intro x hx
    have h0 : |(1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)| ≤ 1 := by simpa [F] using hx
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ 3 / 2; linarith [(abs_le.mp h0).2]
  · refine ⟨EuclideanSpace.single 0 (-1), ?_, hxStar_feas⟩
    rw [hf_grad, hadj]; simp

end Papers.arxiv_2503_08522
