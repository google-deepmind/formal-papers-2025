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

public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Papers.arxiv_2503_08522.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Linearized $\ell_q$ Penalty Model, Criticality Measures, and Algorithm 1

Linearized Gauss–Newton $\ell_q$ penalty model, Hölder regularity of signed coordinatewise powers,
ball-constrained and quadratically regularized criticality measures, subproblem existence and
uniqueness, iterate sequences of the linearized $\ell_q$ penalty (qLP) method, and shared
Lyapunov/parameter definitions:

1. **Scalar and vector $(q - 1)$-Hölder bounds**: `abs_rpow_sub_abs_rpow_le`,
   `abs_signedPowScalar_sub_le`, `norm_signedPowVec_sub_le`, `hasHolderGradOn_lqNormPow_div`, and
   `lqNormPow_div_le_add_inner_add`.
2. **Linearized Gauss–Newton penalty model $\bar{\mathcal{P}}^q_\rho(x; \bar{x})$**:
   `linPenaltyModel`, `hasGradientAt_linPenaltyModel`, `gradient_linPenaltyModel`,
   `linPenaltyModel_ge_add_inner_gradient`, and `convexOn_linPenaltyModel`.
3. **Ball-constrained criticality measure $\Psi_r(x)$**: `critMeasure`,
   `exists_isMinOn_linPenaltyModel_closedBall`, `critMeasure_nonneg`, `critMeasure_eq_zero_iff`,
   and `continuous_critMeasure`.
4. **Quadratically regularized subproblem, pseudo-criticality measure $\bar{\Psi}(x, \beta)$, and
   qLP algorithm**: `subproblemObj`, `norm_gradient_subproblemObj_sub_le`,
   `subproblemObj_ge_add_inner_add_sq`, `existsUnique_isMinOn_subproblemObj`, `subproblemSol`,
   `linPenaltyModel_le_penaltyFun_sub_sq`, `pseudoCritMeasure`, `stepDiff`, `IsQLPSequence`, and
   `modelDecreaseRatio`.
5. **Lyapunov sequence, convergence parameters, and $\mathbb{R}^2$ witness**: `lyapunovSeq`,
   `InitViolationBound`, `barP`, `PenaltyLowerBound`, `barBeta`,
   `penaltyFun_le_barP_of_initViolationBound`, `penaltyInf_add_violation_le_barP`, and
   `exists_qlpSequence_witness_fin2`.

## Main declarations

- `Papers.arxiv_2503_08522.abs_rpow_sub_abs_rpow_le`,
  `Papers.arxiv_2503_08522.abs_signedPowScalar_sub_le`,
  `Papers.arxiv_2503_08522.norm_signedPowVec_sub_le`,
  `Papers.arxiv_2503_08522.hasHolderGradOn_lqNormPow_div`,
  `Papers.arxiv_2503_08522.lqNormPow_div_le_add_inner_add`.
- `Papers.arxiv_2503_08522.linPenaltyModel`,
  `Papers.arxiv_2503_08522.hasGradientAt_linPenaltyModel`,
  `Papers.arxiv_2503_08522.gradient_linPenaltyModel`,
  `Papers.arxiv_2503_08522.linPenaltyModel_ge_add_inner_gradient`,
  `Papers.arxiv_2503_08522.convexOn_linPenaltyModel`.
- `Papers.arxiv_2503_08522.critMeasure`,
  `Papers.arxiv_2503_08522.exists_isMinOn_linPenaltyModel_closedBall`,
  `Papers.arxiv_2503_08522.critMeasure_nonneg`,
  `Papers.arxiv_2503_08522.critMeasure_eq_zero_iff`,
  `Papers.arxiv_2503_08522.continuous_critMeasure`.
- `Papers.arxiv_2503_08522.subproblemObj`,
  `Papers.arxiv_2503_08522.norm_gradient_subproblemObj_sub_le`,
  `Papers.arxiv_2503_08522.subproblemObj_ge_add_inner_add_sq`,
  `Papers.arxiv_2503_08522.existsUnique_isMinOn_subproblemObj`,
  `Papers.arxiv_2503_08522.subproblemSol`,
  `Papers.arxiv_2503_08522.linPenaltyModel_le_penaltyFun_sub_sq`,
  `Papers.arxiv_2503_08522.pseudoCritMeasure`,
  `Papers.arxiv_2503_08522.pseudoCritMeasure_eq_zero_iff`,
  `Papers.arxiv_2503_08522.stepDiff`, `Papers.arxiv_2503_08522.IsQLPSequence`,
  `Papers.arxiv_2503_08522.modelDecreaseRatio`,
  `Papers.arxiv_2503_08522.IsQLPSequence.one_le_modelDecreaseRatio`.
- `Papers.arxiv_2503_08522.lyapunovSeq`, `Papers.arxiv_2503_08522.InitViolationBound`,
  `Papers.arxiv_2503_08522.barP`, `Papers.arxiv_2503_08522.PenaltyLowerBound`,
  `Papers.arxiv_2503_08522.barBeta`,
  `Papers.arxiv_2503_08522.exists_qlpSequence_witness_fin2`.

## Source correspondence

Anchored to `TemplBULL.tex` (`arXiv:2503.08522v2`, Section 3, lines
226–427; Section 4 shared definitions, lines 432–524; Appendix, lines 1083–1189 and 1292–1299):
- Lemma 3.1 (`\label{holder}`, lines 234–243, Appendix lines 1083–1158) and relations (7)–(8)
  (`\label{holder_inequality0}`–`\label{holder_inequality}`, lines 245–269):
  `abs_rpow_sub_abs_rpow_le`, `abs_signedPowScalar_sub_le`, `norm_signedPowVec_sub_le`,
  `hasHolderGradOn_lqNormPow_div`, `lqNormPow_div_le_add_inner_add`.
- Linearized Gauss–Newton penalty model $\bar{\mathcal{P}}^q_\rho(x; \bar{x})$ (lines 272–276):
  `linPenaltyModel`, `hasGradientAt_linPenaltyModel`, `gradient_linPenaltyModel`,
  `linPenaltyModel_ge_add_inner_gradient`, `convexOn_linPenaltyModel`.
- Criticality measure (9) (`\label{eq:Psi}`, lines 277–286) and Lemma 3.2 (`\label{yuan85}`,
  lines 288–293, Appendix lines 1162–1189): `critMeasure`,
  `exists_isMinOn_linPenaltyModel_closedBall`, `critMeasure_nonneg`, `critMeasure_eq_zero_iff`,
  `critMeasure_eq_zero_iff_of_mem_Ioc`, `continuous_critMeasure`.
- Pseudo-criticality measure (10) (`\label{eq:Psi_r}`, lines 295–303), Algorithm 1 (`\label{alg1}`,
  lines 366–397), subproblem regularity (lines 381–394), relation (18) (`\label{initial_decrease}`,
  line 1200), descent bound (11) (`\label{eq_descent}`, line 409), and Lemma 3.4
  (`\label{bounded_regularization}`, lines 417–426, Appendix lines 1292–1299): `subproblemObj`,
  `hasGradientAt_subproblemObj`, `gradient_subproblemObj`, `norm_gradient_subproblemObj_sub_le`,
  `subproblemObj_ge_add_inner_add_sq`, `existsUnique_isMinOn_subproblemObj`, `subproblemSol`,
  `linPenaltyModel_le_penaltyFun_sub_sq`, `pseudoCritMeasure`, `stepDiff`, `IsQLPSequence`,
  `IsQLPSequence.penaltyFun_succ_le`, `modelDecreaseRatio`,
  `IsQLPSequence.one_le_modelDecreaseRatio`.
- Section 4 Lyapunov sequence and parameter definitions (lines 435–465 and 514–524):
  `lyapunovSeq`, `InitViolationBound`, `barP`, `PenaltyLowerBound`, `barBeta`,
  `penaltyFun_le_barP_of_initViolationBound`, `penaltyInf_add_violation_le_barP`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2503_08522

/-! ### 1. Scalar and Vector Hölder Bounds for Signed Coordinatewise Powers -/

private lemma abs_rpow_sub_rpow_le_of_nonneg {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : |a ^ ν - b ^ ν| ≤ |a - b| ^ ν := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hba)
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
  have hle : a ^ ν ≤ b ^ ν + (a - b) ^ ν := by
    simpa only [add_sub_cancel] using Real.rpow_add_le_add_rpow hb hsub hν₀ hν₁
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hν₀)), abs_of_nonneg hsub]; linarith

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_neg, abs_one]
  · simp
  · rw [Real.sign_of_pos hx, abs_one]

private lemma abs_sign_sub_mul_abs_rpow_le {ν : ℝ} (hν : 0 < ν) (x y : ℝ) :
    |Real.sign x - Real.sign y| * |x| ^ ν ≤ 2 * |x - y| ^ ν := by
  have hpow_nn : 0 ≤ |x - y| ^ ν := Real.rpow_nonneg (abs_nonneg _) ν
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, sub_self, abs_zero, zero_mul]; linarith
    · rw [Real.sign_of_neg hx, Real.sign_zero, sub_zero, abs_neg, abs_one, one_mul, sub_zero]
      linarith [Real.rpow_nonneg (abs_nonneg x) ν]
    · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, show (-1 : ℝ) - 1 = -2 by ring,
        abs_neg, abs_of_nonneg zero_le_two]
      have hle : |x| ≤ |x - y| := by rw [abs_of_neg hx, abs_of_neg (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hle hν.le) zero_le_two
  · rw [abs_zero, Real.zero_rpow hν.ne', mul_zero]; linarith
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by ring,
        abs_of_nonneg zero_le_two]
      have hle : |x| ≤ |x - y| := by rw [abs_of_pos hx, abs_of_pos (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hle hν.le) zero_le_two
    · rw [Real.sign_of_pos hx, Real.sign_zero, sub_zero, abs_one, one_mul, sub_zero]
      linarith [Real.rpow_nonneg (abs_nonneg x) ν]
    · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, sub_self, abs_zero, zero_mul]; linarith

/-- Fractional-power difference inequality $\big||x|^\nu - |y|^\nu\big| \le |x - y|^\nu$ for all
$\nu \in (0, 1]$ and $x, y \in \mathbb{R}$. -/
theorem abs_rpow_sub_abs_rpow_le {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1) (x y : ℝ) :
    |(|x| ^ ν - |y| ^ ν)| ≤ |x - y| ^ ν := by
  have h1 := abs_rpow_sub_rpow_le_of_nonneg (abs_nonneg x) (abs_nonneg y) hν.1.le hν.2
  have h2 : |(|x| - |y|)| ≤ |x - y| := by
    simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  exact h1.trans (Real.rpow_le_rpow (abs_nonneg _) h2 hν.1.le)

/-- Scalar Hölder continuity $|\mathrm{sign}(x)|x|^\nu - \mathrm{sign}(y)|y|^\nu| \le 3 |x - y|^\nu$
for $\nu \in (0, 1]$. -/
theorem abs_signedPowScalar_sub_le {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1) (x y : ℝ) :
    |signedPowScalar ν x - signedPowScalar ν y| ≤ 3 * |x - y| ^ ν := by
  rw [signedPowScalar_apply, signedPowScalar_apply,
    show Real.sign x * |x| ^ ν - Real.sign y * |y| ^ ν =
      (Real.sign x - Real.sign y) * |x| ^ ν + Real.sign y * (|x| ^ ν - |y| ^ ν) by ring]
  calc |(Real.sign x - Real.sign y) * |x| ^ ν + Real.sign y * (|x| ^ ν - |y| ^ ν)|
      ≤ |(Real.sign x - Real.sign y) * |x| ^ ν| + |Real.sign y * (|x| ^ ν - |y| ^ ν)| :=
        abs_add_le _ _
    _ = |Real.sign x - Real.sign y| * |x| ^ ν + |Real.sign y| * |(|x| ^ ν - |y| ^ ν)| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) ν), abs_mul]
    _ ≤ 2 * |x - y| ^ ν + 1 * |x - y| ^ ν :=
        add_le_add (abs_sign_sub_mul_abs_rpow_le hν.1 x y)
          (mul_le_mul (abs_sign_le_one y) (abs_rpow_sub_abs_rpow_le hν x y)
            (abs_nonneg _) zero_le_one)
    _ = 3 * |x - y| ^ ν := by ring

/-- Euclidean $(q - 1)$-Hölder continuity of the coordinatewise signed power operator for
$q \in (1, 2]$. -/
theorem norm_signedPowVec_sub_le {q : ℝ} (hq : q ∈ Set.Ioc 1 2) {m : ℕ}
    (v w : EuclideanSpace ℝ (Fin m)) :
    ‖signedPowVec (q - 1) v - signedPowVec (q - 1) w‖ ≤
      3 * (m : ℝ) ^ ((2 - q) / 2) * ‖v - w‖ ^ (q - 1) := by
  have hν : q - 1 ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hq.1, by linarith [hq.2]⟩
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hdom : ‖signedPowVec (q - 1) v - signedPowVec (q - 1) w‖ ≤
      ‖(3 : ℝ) • signedPowVec (q - 1) (v - w)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, signedPowVec_ofLp_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h3,
      abs_signedPowScalar hν.1]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_signedPowScalar_sub_le hν (v.ofLp i) (w.ofLp i)) 2
  rw [norm_smul, Real.norm_of_nonneg h3] at hdom
  exact hdom.trans <| by
    linarith [mul_le_mul_of_nonneg_left (norm_signedPowVec_le_mul_norm_rpow hq (v - w)) h3]

/-- Global $(q - 1)$-Hölder gradient smoothness of $v \mapsto \frac{1}{q} \|v\|_q^q$ on
$\mathbb{R}^m$ with constant $3 m^{(2-q)/2}$ for $q \in (1, 2]$. -/
theorem hasHolderGradOn_lqNormPow_div {q : ℝ} (hq : q ∈ Set.Ioc 1 2) (m : ℕ) :
    Optimization.HasHolderGradOn (q - 1) (3 * (m : ℝ) ^ ((2 - q) / 2))
      (fun v : EuclideanSpace ℝ (Fin m) ↦ (1 / q) * lqNormPow q v)
      (signedPowVec (q - 1)) Set.univ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  refine ⟨sub_nonneg.mpr hq.1.le, by linarith [hq.2],
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _),
    fun x _ ↦ ?_, fun x _ y _ ↦ norm_signedPowVec_sub_le hq y x⟩
  refine ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_lqNormPow hq.1 x)).const_mul
    (1 / q)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  field_simp [hq_pos.ne']

/-- Fractional-power Taylor upper bound for $\frac{1}{q} \|\cdot\|_q^q$ on $\mathbb{R}^m$ when
$q \in (1, 2]$. -/
theorem lqNormPow_div_le_add_inner_add {q : ℝ} (hq : q ∈ Set.Ioc 1 2) {m : ℕ}
    (v w : EuclideanSpace ℝ (Fin m)) :
    (1 / q) * lqNormPow q v ≤ (1 / q) * lqNormPow q w + ⟪signedPowVec (q - 1) w, v - w⟫_ℝ +
      (3 * (m : ℝ) ^ ((2 - q) / 2) / q) * ‖v - w‖ ^ q := by
  have hcurv := ((hasHolderGradOn_lqNormPow_div hq m).hasHolderCurvatureOn convex_univ).apply_le
    (mem_univ w) (mem_univ v)
  rwa [show (1 : ℝ) + (q - 1) = q by ring, norm_sub_rev w v] at hcurv

theorem mul_div_lqNormPow_le_add_inner_add {q ρ : ℝ} (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ)
    {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) :
    (ρ / q) * lqNormPow q v ≤ (ρ / q) * lqNormPow q w + ⟪ρ • signedPowVec (q - 1) w, v - w⟫_ℝ +
      (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ / q) * ‖v - w‖ ^ q := by
  have hmul := mul_le_mul_of_nonneg_left (lqNormPow_div_le_add_inner_add hq v w) hρ
  rw [real_inner_smul_left]
  linarith [show ρ * ((1 / q) * lqNormPow q v) = (ρ / q) * lqNormPow q v by ring,
    show ρ * ((1 / q) * lqNormPow q w + ⟪signedPowVec (q - 1) w, v - w⟫_ℝ +
        (3 * (m : ℝ) ^ ((2 - q) / 2) / q) * ‖v - w‖ ^ q) =
      (ρ / q) * lqNormPow q w + ρ * ⟪signedPowVec (q - 1) w, v - w⟫_ℝ +
        (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ / q) * ‖v - w‖ ^ q by ring]

/-! ### 2. Linearized Gauss–Newton Penalty Model $\bar{\mathcal{P}}^q_\rho(x; \bar{x})$ -/

section LinearizedPenaltyModel

variable {n m : ℕ}

/-- Linearized Gauss–Newton $\ell_q$ penalty model
$\bar{\mathcal{P}}^q_\rho(x; \bar{x}) = l_f(x; \bar{x}) + \frac{\rho}{q} \|l_F(x; \bar{x})\|_q^q$.
-/
noncomputable def linPenaltyModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  linObj f x xBar + (ρ / q) * lqNormPow q (linCon F x xBar)

theorem linPenaltyModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ) :
    linPenaltyModel f F q ρ =
      fun x xBar ↦ linObj f x xBar + (ρ / q) * lqNormPow q (linCon F x xBar) := rfl

@[simp, grind =] theorem linPenaltyModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    linPenaltyModel f F q ρ x xBar = linObj f x xBar + (ρ / q) * lqNormPow q (linCon F x xBar) :=
  rfl

/-- At `x = xBar`, `linPenaltyModel` agrees with `penaltyFun`. -/
theorem linPenaltyModel_self (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linPenaltyModel f F q ρ x x = penaltyFun f F q ρ x := by
  rw [linPenaltyModel_apply, linObj_self, linCon_self, penaltyFun_apply]

theorem continuous_lqNormPow {q : ℝ} (hq : 0 ≤ q) :
    Continuous (lqNormPow q : EuclideanSpace ℝ (Fin m) → ℝ) := by
  rw [lqNormPow_def]
  have hsum : ∀ s : Finset (Fin m),
      Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, |y.ofLp i| ^ q) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have ha_cont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ |y.ofLp a| ^ q) :=
        (continuous_abs.comp ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))).rpow_const
          fun _ ↦ Or.inr hq
      rw [show (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ insert a s, |y.ofLp i| ^ q) =
          fun y ↦ |y.ofLp a| ^ q + ∑ i ∈ s, |y.ofLp i| ^ q from funext fun _ ↦ Finset.sum_insert ha]
      exact ha_cont.add ih
  exact hsum Finset.univ

theorem continuous_linPenaltyModel_left (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 ≤ q) (ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y ↦ linPenaltyModel f F q ρ y xBar) :=
  (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
    (continuous_const.mul ((continuous_lqNormPow hq).comp
      (continuous_const.add ((fderiv ℝ F xBar).continuous.comp
        (continuous_id.sub continuous_const)))))

/-- Gradient derivative (`HasGradientAt`) of $y \mapsto \bar{\mathcal{P}}^q_\rho(y; \bar{x})$ at
$x$ when $q > 1$. -/
theorem hasGradientAt_linPenaltyModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ linPenaltyModel f F q ρ y xBar)
      (gradient f xBar +
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F x xBar))) x := by
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  have hobj : HasFDerivAt (fun y ↦ linObj f y xBar)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f xBar)) x :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f xBar)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const xBar)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)).const_add (f xBar)
  have hcon : HasFDerivAt (fun y ↦ linCon F y xBar) (fderiv ℝ F xBar) x :=
    (((fderiv ℝ F xBar).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const xBar)).const_add
      (F xBar)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hpen : HasFDerivAt (fun y ↦ (ρ / q) * lqNormPow q (linCon F y xBar))
      ((ρ / q) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (q • signedPowVec (q - 1) (linCon F x xBar))).comp (fderiv ℝ F xBar))) x :=
    ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_lqNormPow hq (linCon F x xBar))).comp x
      hcon).const_mul (ρ / q)
  refine (hobj.add hpen).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [map_add, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real]
  congr 1; field_simp [hq_ne]

theorem gradient_linPenaltyModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ linPenaltyModel f F q ρ y xBar) x =
      gradient f xBar +
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F x xBar)) :=
  (hasGradientAt_linPenaltyModel f F hq ρ x xBar).gradient

theorem gradient_linPenaltyModel_self {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    gradient (fun y ↦ linPenaltyModel f F q ρ y x) x = gradient (penaltyFun f F q ρ) x := by
  rw [gradient_linPenaltyModel f F hq ρ x x, linCon_self, gradient_penaltyFun hq ρ hf hF]

private lemma scalar_rpow_div_ge_add_signedPowScalar {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    |b| ^ q / q + signedPowScalar (q - 1) b * (a - b) ≤ |a| ^ q / q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hyoung := Real.young_inequality_of_nonneg (abs_nonneg a)
    (Real.rpow_nonneg (abs_nonneg b) (q - 1))
    ⟨by rw [inv_div]; field_simp [hq_pos.ne']; ring, hq_pos, div_pos hq_pos hq1_pos⟩
  have hpow : (|b| ^ (q - 1)) ^ (q / (q - 1)) / (q / (q - 1)) = (1 - 1 / q) * |b| ^ q := by
    rw [← Real.rpow_mul (abs_nonneg b), mul_div_cancel₀ _ hq1_pos.ne']; field_simp [hq_pos.ne']
  rw [hpow] at hyoung
  have hprod : signedPowScalar (q - 1) b * a ≤ |a| * |b| ^ (q - 1) :=
    (le_abs_self _).trans (by rw [abs_mul, abs_signedPowScalar hq1_pos, mul_comm])
  have hself : signedPowScalar (q - 1) b * b = |b| ^ q := by
    rw [mul_comm, mul_signedPowScalar hq1_pos, sub_add_cancel]
  linarith [show signedPowScalar (q - 1) b * (a - b) =
      signedPowScalar (q - 1) b * a - signedPowScalar (q - 1) b * b by ring,
    show (1 - 1 / q) * |b| ^ q = |b| ^ q - |b| ^ q / q by ring]

theorem lqNormPow_div_ge_add_inner {q : ℝ} (hq : 1 < q) (v w : EuclideanSpace ℝ (Fin m)) :
    (1 / q) * lqNormPow q w + ⟪signedPowVec (q - 1) w, v - w⟫_ℝ ≤ (1 / q) * lqNormPow q v := by
  rw [lqNormPow_apply, lqNormPow_apply, Finset.mul_sum, Finset.mul_sum,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, signedPowVec_ofLp_apply]
  linarith [scalar_rpow_div_ge_add_signedPowScalar hq (v.ofLp i) (w.ofLp i),
    show (1 / q) * |w.ofLp i| ^ q + (v.ofLp i - w.ofLp i) * signedPowScalar (q - 1) (w.ofLp i) =
      |w.ofLp i| ^ q / q + signedPowScalar (q - 1) (w.ofLp i) * (v.ofLp i - w.ofLp i) by ring,
    show (1 / q) * |v.ofLp i| ^ q = |v.ofLp i| ^ q / q by ring]

/-- Supporting-hyperplane inequality for $z \mapsto \bar{\mathcal{P}}^q_\rho(z; \bar{x})$ when
$q > 1$ and $\rho \ge 0$. -/
theorem linPenaltyModel_ge_add_inner_gradient (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (x y xBar : EuclideanSpace ℝ (Fin n)) :
    linPenaltyModel f F q ρ x xBar +
      ⟪gradient (fun z ↦ linPenaltyModel f F q ρ z xBar) x, y - x⟫_ℝ ≤
      linPenaltyModel f F q ρ y xBar := by
  rw [gradient_linPenaltyModel f F hq ρ x xBar, linPenaltyModel_apply, linPenaltyModel_apply,
    linObj_apply, linObj_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_left]
  have hcon_diff : fderiv ℝ F xBar (y - x) = linCon F y xBar - linCon F x xBar := by
    simp only [linCon_apply, add_sub_add_left_eq_sub]; rw [← map_sub]; congr 1; abel
  have hobj_diff : ⟪gradient f xBar, x - xBar⟫_ℝ + ⟪gradient f xBar, y - x⟫_ℝ =
      ⟪gradient f xBar, y - xBar⟫_ℝ := by rw [← inner_add_right]; congr 1; abel
  rw [hcon_diff]
  have hmul := mul_le_mul_of_nonneg_left
    (lqNormPow_div_ge_add_inner hq (linCon F y xBar) (linCon F x xBar)) hρ
  linarith [show ρ * ((1 / q) * lqNormPow q (linCon F x xBar) +
      ⟪signedPowVec (q - 1) (linCon F x xBar), linCon F y xBar - linCon F x xBar⟫_ℝ) =
    (ρ / q) * lqNormPow q (linCon F x xBar) +
      ρ * ⟪signedPowVec (q - 1) (linCon F x xBar), linCon F y xBar - linCon F x xBar⟫_ℝ by ring,
    show ρ * ((1 / q) * lqNormPow q (linCon F y xBar)) =
      (ρ / q) * lqNormPow q (linCon F y xBar) by ring]

/-- Global convexity of $y \mapsto \bar{\mathcal{P}}^q_\rho(y; \bar{x})$ on $\mathbb{R}^n$ for
$q > 1$ and $\rho \ge 0$. -/
theorem convexOn_linPenaltyModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (xBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun y ↦ linPenaltyModel f F q ρ y xBar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  let g : EuclideanSpace ℝ (Fin n) := gradient (fun w ↦ linPenaltyModel f F q ρ w xBar) z
  have hx := mul_le_mul_of_nonneg_left (linPenaltyModel_ge_add_inner_gradient f F hq hρ z x xBar) ha
  have hy := mul_le_mul_of_nonneg_left (linPenaltyModel_ge_add_inner_gradient f F hq hρ z y xBar) hb
  have hzero : a * ⟪g, x - z⟫_ℝ + b * ⟪g, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      dsimp only [z]; rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul,
        sub_self]
    rw [hvec, inner_zero_right]
  change linPenaltyModel f F q ρ z xBar ≤
    a * linPenaltyModel f F q ρ x xBar + b * linPenaltyModel f F q ρ y xBar
  have hsum : (a + b) * linPenaltyModel f F q ρ z xBar = linPenaltyModel f F q ρ z xBar := by
    rw [hab, one_mul]
  change a * (linPenaltyModel f F q ρ z xBar + ⟪g, x - z⟫_ℝ) ≤ _ at hx
  change b * (linPenaltyModel f F q ρ z xBar + ⟪g, y - z⟫_ℝ) ≤ _ at hy
  linarith [show a * (linPenaltyModel f F q ρ z xBar + ⟪g, x - z⟫_ℝ) +
      b * (linPenaltyModel f F q ρ z xBar + ⟪g, y - z⟫_ℝ) =
    (a + b) * linPenaltyModel f F q ρ z xBar + (a * ⟪g, x - z⟫_ℝ + b * ⟪g, y - z⟫_ℝ) by ring]

end LinearizedPenaltyModel

/-! ### 3. Ball-Constrained Criticality Measure $\Psi_r(x)$ -/

section CriticalityMeasure

variable {n m : ℕ}

/-- Ball-constrained criticality measure
$\Psi_r(x) = \mathcal{P}^q_\rho(x) - \inf_{\|y - x\| \le r} \bar{\mathcal{P}}^q_\rho(y; x)$. -/
noncomputable def critMeasure (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  penaltyFun f F q ρ x - sInf ((fun y ↦ linPenaltyModel f F q ρ y x) '' Metric.closedBall x r)

theorem critMeasure_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    critMeasure f F q ρ r x =
      penaltyFun f F q ρ x -
        sInf ((fun y ↦ linPenaltyModel f F q ρ y x) '' Metric.closedBall x r) := rfl

/-- Attainment of the ball-constrained linearized penalty minimum on $\overline{B}(x, r)$ when
$r \ge 0$ and $q > 0$. -/
theorem exists_isMinOn_linPenaltyModel_closedBall (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 < q) (ρ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ yStar ∈ Metric.closedBall x r,
      IsMinOn (fun y ↦ linPenaltyModel f F q ρ y x) (Metric.closedBall x r) yStar ∧
        critMeasure f F q ρ r x = penaltyFun f F q ρ x - linPenaltyModel f F q ρ yStar x := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ linPenaltyModel f F q ρ y x
  have hne : (Metric.closedBall x r).Nonempty := ⟨x, mem_closedBall_self hr⟩
  obtain ⟨yStar, hyStar, hmin⟩ := (isCompact_closedBall x r).exists_isMinOn hne
    (continuous_linPenaltyModel_left f F hq.le ρ x).continuousOn
  have hlb : φ yStar ∈ lowerBounds (φ '' Metric.closedBall x r) := by
    rintro _ ⟨y, hy, rfl⟩; exact hmin hy
  have hsInf : sInf (φ '' Metric.closedBall x r) = φ yStar :=
    le_antisymm (csInf_le ⟨φ yStar, hlb⟩ ⟨yStar, hyStar, rfl⟩) (le_csInf (hne.image φ) hlb)
  exact ⟨yStar, hyStar, hmin, by rw [critMeasure_def, hsInf]⟩

theorem le_linPenaltyModel_sub_critMeasure (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 < q) (ρ : ℝ)
    {r : ℝ} (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.closedBall x r) :
    penaltyFun f F q ρ x - critMeasure f F q ρ r x ≤ linPenaltyModel f F q ρ y x := by
  obtain ⟨_, _, hmin, heq⟩ := exists_isMinOn_linPenaltyModel_closedBall f F hq ρ
    (dist_nonneg.trans (mem_closedBall.mp hy)) x
  linarith [(isMinOn_iff.mp hmin) y hy]

/-- Nonnegativity $\Psi_r(x) \ge 0$ for all $r \ge 0$ and $q > 0$. -/
theorem critMeasure_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 < q) (ρ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ critMeasure f F q ρ r x := by
  have hle := le_linPenaltyModel_sub_critMeasure f F hq ρ x (mem_closedBall_self hr)
  rw [linPenaltyModel_self] at hle; linarith

theorem critMeasure_mono_radius (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 < q) (ρ : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (x : EuclideanSpace ℝ (Fin n)) :
    critMeasure f F q ρ r₁ x ≤ critMeasure f F q ρ r₂ x := by
  obtain ⟨y₁, hy₁, _, heq₁⟩ := exists_isMinOn_linPenaltyModel_closedBall f F hq ρ hr₁ x
  linarith [le_linPenaltyModel_sub_critMeasure f F hq ρ x
    (Metric.closedBall_subset_closedBall hr hy₁)]

private lemma gradient_eq_zero_of_isLocalMin {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (hgrad : HasGradientAt φ g x) (hmin : IsLocalMin φ x) :
    g = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • g)
  have hat : x + (0 : ℝ) • g = x := by simp
  have htend : Tendsto (fun t : ℝ ↦ x + t • g) (𝓝 0) (𝓝 (x + (0 : ℝ) • g)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ))).tendsto
  have hnhds : Tendsto (fun t : ℝ ↦ x + t • g) (𝓝 0) (𝓝 x) := by rwa [hat] at htend
  have hloc : IsLocalMin ψ 0 := by
    filter_upwards [hnhds.eventually hmin] with t ht
    simpa only [ψ, hat] using ht
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
  have hgrad' : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)
      (x + (0 : ℝ) • g) := hat.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hderiv : HasDerivAt ψ ⟪g, g⟫_ℝ 0 := by
    simpa [ψ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad'.comp_hasDerivAt (0 : ℝ) hline
  exact inner_self_eq_zero.mp (hloc.hasDerivAt_eq_zero hderiv)

/-- First-order criticality characterization: for $q \in (1, 2]$, $r > 0$, $\rho \ge 0$, and
$f, F$ differentiable at $x$, $\Psi_r(x) = 0$ if and only if $\nabla \mathcal{P}^q_\rho(x) = 0$. -/
theorem critMeasure_eq_zero_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q r ρ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hr : 0 < r) (hρ : 0 ≤ ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    critMeasure f F q ρ r x = 0 ↔ IsCriticalPoint (penaltyFun f F q ρ) x := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  rw [isCriticalPoint_iff]
  refine ⟨fun hzero ↦ ?_, fun hgrad0 ↦ ?_⟩
  · have hloc : IsLocalMin (fun y ↦ linPenaltyModel f F q ρ y x) x := by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      have hle := le_linPenaltyModel_sub_critMeasure f F hq_pos ρ x
        (Metric.ball_subset_closedBall hy)
      rwa [hzero, sub_zero, ← linPenaltyModel_self f F q ρ x] at hle
    have hg0 := gradient_eq_zero_of_isLocalMin (hasGradientAt_linPenaltyModel f F hq.1 ρ x x) hloc
    rwa [← gradient_linPenaltyModel_self hq.1 ρ hf hF, gradient_linPenaltyModel f F hq.1 ρ x x]
  · obtain ⟨yStar, _, _, heq⟩ := exists_isMinOn_linPenaltyModel_closedBall f F hq_pos ρ hr.le x
    have hsupp := linPenaltyModel_ge_add_inner_gradient f F hq.1 hρ x yStar x
    rw [gradient_linPenaltyModel_self hq.1 ρ hf hF, hgrad0, inner_zero_left, add_zero,
      linPenaltyModel_self] at hsupp
    exact le_antisymm (by linarith) (critMeasure_nonneg f F hq_pos ρ hr.le x)

theorem critMeasure_eq_zero_iff_of_mem_Ioc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q r ρ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hr : r ∈ Set.Ioc 0 1) (hρ : 0 ≤ ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    critMeasure f F q ρ r x = 0 ↔ IsCriticalPoint (penaltyFun f F q ρ) x :=
  critMeasure_eq_zero_iff hq hr.1 hρ hf hF

/-- Global continuity of $x \mapsto \Psi_r(x)$ when $q \in (1, 2]$, $r \ge 0$, and $f, F$ are
$C^1$. -/
theorem continuous_critMeasure {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q : ℝ} (hq : q ∈ Set.Ioc 1 2)
    (ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F) :
    Continuous (critMeasure f F q ρ r) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hpen_cont : Continuous (penaltyFun f F q ρ) := by
    rw [penaltyFun_def]
    exact hf.continuous.add (continuous_const.mul ((continuous_lqNormPow hq_pos.le).comp
      hF.continuous))
  have hgrad_f_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ linPenaltyModel f F q ρ (p.1 + p.2) p.1
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        linObj f (p.1 + p.2) p.1) := by
      simp only [linObj_apply, add_sub_cancel_left]
      exact (hf.continuous.comp continuous_fst).add
        ((hgrad_f_cont.comp continuous_fst).inner continuous_snd)
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        linCon F (p.1 + p.2) p.1) := by
      simp only [linCon_apply, add_sub_cancel_left]
      exact (hF.continuous.comp continuous_fst).add
        (isBoundedBilinearMap_apply.continuous.comp
          (((hF.continuous_fderiv one_ne_zero).comp continuous_fst).prodMk continuous_snd))
    exact h1.add (continuous_const.mul ((continuous_lqNormPow hq_pos.le).comp h2))
  have hmin_cont : Continuous (fun x ↦
      sInf ((fun y ↦ linPenaltyModel f F q ρ y x) '' Metric.closedBall x r)) := by
    rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_closedBall x₀ 1).prod
        (isCompact_closedBall 0 r)).uniformContinuousOn_of_continuous hΦ_cont.continuousOn)
      (ε / 2) (half_pos hε)
    refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun {x} hx ↦ ?_⟩
    have hx1 : x ∈ Metric.closedBall x₀ 1 :=
      Metric.mem_closedBall.mpr (hx.trans_le (min_le_left 1 δ₀)).le
    have hpt : ∀ s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        |Φ (x, s) - Φ (x₀, s)| < ε / 2 := fun s hs ↦ by
      have hd : dist (x, s) (x₀, s) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx.trans_le (min_le_right 1 δ₀)
      simpa [Real.dist_eq] using hclose (x, s) ⟨hx1, hs⟩ (x₀, s) ⟨mem_closedBall_self zero_le_one,
        hs⟩ hd
    obtain ⟨y₁, hy₁, _, heq₁⟩ := exists_isMinOn_linPenaltyModel_closedBall f F hq_pos ρ hr x
    obtain ⟨y₀, hy₀, _, heq₀⟩ := exists_isMinOn_linPenaltyModel_closedBall f F hq_pos ρ hr x₀
    have hs₁ : y₁ - x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hy₁
    have hs₀ : y₀ - x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hy₀
    have hm_x : sInf ((fun y ↦ linPenaltyModel f F q ρ y x) '' Metric.closedBall x r) =
        Φ (x, y₁ - x) := by
      dsimp only [Φ]; rw [add_sub_cancel]; linarith [heq₁, critMeasure_def f F q ρ r x]
    have hm_x₀ : sInf ((fun y ↦ linPenaltyModel f F q ρ y x₀) '' Metric.closedBall x₀ r) =
        Φ (x₀, y₀ - x₀) := by
      dsimp only [Φ]; rw [add_sub_cancel]; linarith [heq₀, critMeasure_def f F q ρ r x₀]
    have hle₁ : Φ (x₀, y₀ - x₀) ≤ Φ (x₀, y₁ - x) := by
      have hmem : x₀ + (y₁ - x) ∈ Metric.closedBall x₀ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hs₁
      have h := le_linPenaltyModel_sub_critMeasure f F hq_pos ρ x₀ hmem
      dsimp only [Φ] at hm_x₀ ⊢; linarith [heq₀, critMeasure_def f F q ρ r x₀]
    have hle₀ : Φ (x, y₁ - x) ≤ Φ (x, y₀ - x₀) := by
      have hmem : x + (y₀ - x₀) ∈ Metric.closedBall x r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hs₀
      have h := le_linPenaltyModel_sub_critMeasure f F hq_pos ρ x hmem
      dsimp only [Φ] at hm_x ⊢; linarith [heq₁, critMeasure_def f F q ρ r x]
    rw [Real.dist_eq, hm_x, hm_x₀, abs_lt]
    exact ⟨by linarith [(abs_lt.mp (hpt (y₁ - x) hs₁)).1],
      by linarith [(abs_lt.mp (hpt (y₀ - x₀) hs₀)).2]⟩
  rw [funext (critMeasure_def f F q ρ r)]; exact hpen_cont.sub hmin_cont

end CriticalityMeasure

/-! ### 4. Regularized Subproblem, Pseudo-Criticality Measure, and Algorithm 1 -/

section SubproblemAndAlgorithm

variable {n m : ℕ}

/-- Quadratically regularized Gauss–Newton subproblem objective
$\bar{\mathcal{P}}^q_\rho(x; \bar{x}) + \frac{\beta}{2} \|x - \bar{x}\|^2$. -/
noncomputable def subproblemObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  linPenaltyModel f F q ρ x xBar + (β / 2) * ‖x - xBar‖ ^ 2

theorem subproblemObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    subproblemObj f F q ρ xBar β =
      fun x ↦ linPenaltyModel f F q ρ x xBar + (β / 2) * ‖x - xBar‖ ^ 2 := rfl

@[simp, grind =] theorem subproblemObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    subproblemObj f F q ρ xBar β x =
      linPenaltyModel f F q ρ x xBar + (β / 2) * ‖x - xBar‖ ^ 2 := rfl

/-- At `x = xBar`, `subproblemObj` agrees with `penaltyFun`. -/
theorem subproblemObj_self (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    subproblemObj f F q ρ x β x = penaltyFun f F q ρ x := by
  rw [subproblemObj_apply, linPenaltyModel_self, sub_self, norm_zero]; ring

theorem continuous_subproblemObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 0 ≤ q) (ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Continuous (subproblemObj f F q ρ xBar β) := by
  rw [subproblemObj_def]
  exact (continuous_linPenaltyModel_left f F hq ρ xBar).add
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))

/-- Gradient derivative (`HasGradientAt`) of `subproblemObj` at $x$ when $q > 1$. -/
theorem hasGradientAt_subproblemObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (subproblemObj f F q ρ xBar β)
      (gradient f xBar +
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F x xBar)) +
        β • (x - xBar)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, subproblemObj_def]
  have hlin := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_linPenaltyModel f F hq ρ x xBar)
  have hquad : HasFDerivAt (fun y ↦ (β / 2) * ‖y - xBar‖ ^ 2)
      ((β / 2) • ((2 : ℝ) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - xBar))) x :=
    (((hasStrictFDerivAt_norm_sq (x - xBar)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const xBar)).const_mul (β / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
  refine (hlin.add hquad).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [map_add, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]; ring

theorem gradient_subproblemObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q : ℝ} (hq : 1 < q) (ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (subproblemObj f F q ρ xBar β) x =
      gradient f xBar +
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F x xBar)) +
        β • (x - xBar) :=
  (hasGradientAt_subproblemObj f F hq ρ xBar β x).gradient

theorem gradient_subproblemObj_self {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q : ℝ} (hq : 1 < q) (ρ β : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    gradient (subproblemObj f F q ρ x β) x = gradient (penaltyFun f F q ρ) x := by
  rw [gradient_subproblemObj f F hq ρ x β x, sub_self, smul_zero, add_zero, linCon_self,
    gradient_penaltyFun hq ρ hf hF]

/-- Bounded-domain $(q - 1)$-Hölder continuity of the regularized subproblem gradient on any
bounded set $S \subseteq \mathbb{R}^n$ when $\|D F(\bar{x})\| \le M_F$. -/
theorem norm_gradient_subproblemObj_sub_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β MF : ℝ}
    {xBar x y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hMF_nonneg : 0 ≤ MF)
    (hMF : ‖fderiv ℝ F xBar‖ ≤ MF) (hS : Bornology.IsBounded S) (hx : x ∈ S) (hy : y ∈ S) :
    ‖gradient (subproblemObj f F q ρ xBar β) x -
        gradient (subproblemObj f F q ρ xBar β) y‖ ≤
      (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF ^ q +
        β * Metric.diam S ^ (2 - q)) * ‖x - y‖ ^ (q - 1) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_nn : 0 ≤ q - 1 := sub_nonneg.mpr hq.1.le
  rw [gradient_subproblemObj f F hq.1 ρ xBar β x, gradient_subproblemObj f F hq.1 ρ xBar β y]
  let dVec : EuclideanSpace ℝ (Fin m) :=
    signedPowVec (q - 1) (linCon F x xBar) - signedPowVec (q - 1) (linCon F y xBar)
  have hdiff : gradient f xBar +
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F x xBar)) +
        β • (x - xBar) -
      (gradient f xBar +
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F y xBar)) +
        β • (y - xBar)) =
      (fderiv ℝ F xBar).adjoint (ρ • dVec) + β • (x - y) := by
    have h1 : (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F x xBar)) -
        (fderiv ℝ F xBar).adjoint (ρ • signedPowVec (q - 1) (linCon F y xBar)) =
        (fderiv ℝ F xBar).adjoint (ρ • dVec) := by dsimp only [dVec]; rw [smul_sub, map_sub]
    have h2 : β • (x - xBar) - β • (y - xBar) = β • (x - y) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [← h1, ← h2]; abel
  rw [hdiff]
  have hterm1 : ‖(fderiv ℝ F xBar).adjoint (ρ • dVec)‖ ≤
      3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF ^ q * ‖x - y‖ ^ (q - 1) := by
    have hadj_norm : ‖(fderiv ℝ F xBar).adjoint‖ ≤ MF := by
      simpa only [ContinuousLinearMap.adjoint.norm_map] using hMF
    have hJxy : ‖linCon F x xBar - linCon F y xBar‖ ≤ MF * ‖x - y‖ := by
      have hlinCon_sub : linCon F x xBar - linCon F y xBar = fderiv ℝ F xBar (x - y) := by
        simp only [linCon_apply, add_sub_add_left_eq_sub]; rw [← map_sub]; congr 1; abel
      rw [hlinCon_sub]
      exact ((fderiv ℝ F xBar).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right hMF (norm_nonneg _))
    have hdVec : ‖dVec‖ ≤
        3 * (m : ℝ) ^ ((2 - q) / 2) * (MF ^ (q - 1) * ‖x - y‖ ^ (q - 1)) :=
      (norm_signedPowVec_sub_le hq _ _).trans <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hJxy hq1_nn)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))).trans_eq
          (by rw [Real.mul_rpow hMF_nonneg (norm_nonneg _)])
    have hMF_pow : MF * MF ^ (q - 1) = MF ^ q := by
      rcases hMF_nonneg.eq_or_lt with rfl | hMF_pos
      · rw [zero_mul, Real.zero_rpow hq_pos.ne']
      · calc MF * MF ^ (q - 1) = MF ^ (1 : ℝ) * MF ^ (q - 1) := by rw [Real.rpow_one]
          _ = MF ^ (1 + (q - 1)) := (Real.rpow_add hMF_pos 1 (q - 1)).symm
          _ = MF ^ q := by ring_nf
    calc ‖(fderiv ℝ F xBar).adjoint (ρ • dVec)‖
        ≤ ‖(fderiv ℝ F xBar).adjoint‖ * (ρ * ‖dVec‖) := by
            simpa only [norm_smul, Real.norm_of_nonneg hρ] using
              ContinuousLinearMap.le_opNorm (fderiv ℝ F xBar).adjoint (ρ • dVec)
      _ ≤ MF * (ρ * (3 * (m : ℝ) ^ ((2 - q) / 2) * (MF ^ (q - 1) * ‖x - y‖ ^ (q - 1)))) :=
          mul_le_mul hadj_norm (mul_le_mul_of_nonneg_left hdVec hρ)
            (mul_nonneg hρ (norm_nonneg _)) hMF_nonneg
      _ = 3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF ^ q * ‖x - y‖ ^ (q - 1) := by
          rw [← hMF_pow]; ring
  have hterm2 : ‖β • (x - y)‖ ≤ β * Metric.diam S ^ (2 - q) * ‖x - y‖ ^ (q - 1) := by
    rw [norm_smul, Real.norm_of_nonneg hβ]
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (sub_pos.mpr hq.1).ne', mul_zero]
    · have hdiam : ‖x - y‖ ≤ Metric.diam S := by
        simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hS hx hy
      have hrpow : ‖x - y‖ ^ (2 - q) ≤ Metric.diam S ^ (2 - q) :=
        Real.rpow_le_rpow (norm_nonneg _) hdiam (sub_nonneg.mpr hq.2)
      have hsplit : ‖x - y‖ = ‖x - y‖ ^ (2 - q) * ‖x - y‖ ^ (q - 1) := by
        rw [← Real.rpow_add hpos, show 2 - q + (q - 1) = 1 by ring, Real.rpow_one]
      calc β * ‖x - y‖ = β * (‖x - y‖ ^ (2 - q) * ‖x - y‖ ^ (q - 1)) := congrArg (β * ·) hsplit
        _ ≤ β * (Metric.diam S ^ (2 - q) * ‖x - y‖ ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (norm_nonneg _) _)) hβ
        _ = β * Metric.diam S ^ (2 - q) * ‖x - y‖ ^ (q - 1) := by ring
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

theorem hasHolderGradOn_subproblemObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β MF : ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hMF_nonneg : 0 ≤ MF)
    (hMF : ‖fderiv ℝ F xBar‖ ≤ MF) (hS : Bornology.IsBounded S) :
    Optimization.HasHolderGradOn (q - 1)
      (3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF ^ q + β * Metric.diam S ^ (2 - q))
      (subproblemObj f F q ρ xBar β) (gradient (subproblemObj f F q ρ xBar β)) S :=
  ⟨sub_nonneg.mpr hq.1.le, by linarith [hq.2],
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hρ) (Real.rpow_nonneg hMF_nonneg q))
      (mul_nonneg hβ (Real.rpow_nonneg Metric.diam_nonneg _)),
    fun x _ ↦ (hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_subproblemObj f F hq.1 ρ xBar β x).differentiableAt.hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl),
    fun _ hx _ hy ↦ norm_gradient_subproblemObj_sub_le f F hq hρ hβ hMF_nonneg hMF hS hy hx⟩

/-- First-order strong-convexity quadratic growth inequality for `subproblemObj` when $q > 1$ and
$\rho \ge 0$. -/
theorem subproblemObj_ge_add_inner_add_sq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    subproblemObj f F q ρ xBar β x + ⟪gradient (subproblemObj f F q ρ xBar β) x, y - x⟫_ℝ +
      (β / 2) * ‖y - x‖ ^ 2 ≤ subproblemObj f F q ρ xBar β y := by
  have hsupp := linPenaltyModel_ge_add_inner_gradient f F hq hρ x y xBar
  have hquad : (β / 2) * ‖y - xBar‖ ^ 2 =
      (β / 2) * ‖x - xBar‖ ^ 2 + ⟪β • (x - xBar), y - x⟫_ℝ + (β / 2) * ‖y - x‖ ^ 2 := by
    rw [show y - xBar = (x - xBar) + (y - x) by abel, norm_add_sq_real, real_inner_smul_left]; ring
  rw [subproblemObj_apply, subproblemObj_apply, gradient_subproblemObj f F hq ρ xBar β x,
    ← gradient_linPenaltyModel f F hq ρ x xBar, inner_add_left, hquad]
  linarith

/-- Global existence and uniqueness of the unconstrained minimizer of `subproblemObj` when $q > 1$,
$\rho \ge 0$, and $\beta > 0$. -/
theorem existsUnique_isMinOn_subproblemObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃! xStar, IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := subproblemObj f F q ρ xBar β
  let g₀ : EuclideanSpace ℝ (Fin n) := gradient φ xBar
  let R : ℝ := (2 / β) * ‖g₀‖ + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos
    (mul_nonneg (div_nonneg zero_le_two hβ.le) (norm_nonneg g₀)) zero_lt_one
  obtain ⟨xStar, _, hmin_ball⟩ :=
    (isCompact_closedBall xBar R).exists_isMinOn ⟨xBar, mem_closedBall_self hR_pos.le⟩
      (continuous_subproblemObj f F (zero_lt_one.trans hq).le ρ xBar β).continuousOn
  have hxStar_le_xBar : φ xStar ≤ φ xBar :=
    (isMinOn_iff.mp hmin_ball) xBar (mem_closedBall_self hR_pos.le)
  have hmin_univ : IsMinOn φ Set.univ xStar := by
    rw [isMinOn_iff]; intro y _
    by_cases hy : y ∈ Metric.closedBall xBar R
    · exact (isMinOn_iff.mp hmin_ball) y hy
    · have hgt : R < ‖y - xBar‖ :=
        not_le.mp (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
      have hgrowth := subproblemObj_ge_add_inner_add_sq f F hq hρ xBar β xBar y
      have hcs : -‖g₀‖ * ‖y - xBar‖ ≤ ⟪g₀, y - xBar⟫_ℝ := by
        rw [neg_mul]; exact (neg_le_neg (abs_real_inner_le_norm g₀ (y - xBar))).trans (neg_abs_le _)
      have hR_ineq : ‖g₀‖ < (β / 2) * ‖y - xBar‖ := by
        have hmul := mul_lt_mul_of_pos_left hgt (half_pos hβ)
        have hsimpl : (β / 2) * R = ‖g₀‖ + β / 2 := by dsimp only [R]; field_simp [hβ.ne']
        linarith
      have hpos_term : 0 < (-‖g₀‖ + (β / 2) * ‖y - xBar‖) * ‖y - xBar‖ :=
        mul_pos (by linarith) (hR_pos.trans hgt)
      dsimp only [φ] at hxStar_le_xBar ⊢; nlinarith
  refine ⟨xStar, hmin_univ, fun yStar hyStar ↦ ?_⟩
  have hg_zero : gradient φ xStar = 0 :=
    gradient_eq_zero_of_isLocalMin
      (hasGradientAt_subproblemObj f F hq ρ xBar β xStar).differentiableAt.hasGradientAt
      (hmin_univ.isLocalMin univ_mem)
  have hsq := subproblemObj_ge_add_inner_add_sq f F hq hρ xBar β xStar yStar
  change φ xStar + ⟪gradient φ xStar, yStar - xStar⟫_ℝ + (β / 2) * ‖yStar - xStar‖ ^ 2 ≤ φ yStar
    at hsq
  rw [hg_zero, inner_zero_left, add_zero] at hsq
  have hle : φ yStar ≤ φ xStar := (isMinOn_iff.mp hyStar) xStar (mem_univ xStar)
  by_contra hne
  linarith [mul_pos (half_pos hβ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]

/-- Canonical global minimizer of `subproblemObj f F q ρ xBar β` over $\mathbb{R}^n$. -/
noncomputable def subproblemSol (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon fun xStar ↦ IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar

theorem subproblemSol_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    subproblemSol f F q ρ xBar β =
      Classical.epsilon fun xStar ↦ IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar := rfl

theorem isMinOn_subproblemSol (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (subproblemObj f F q ρ xBar β) Set.univ (subproblemSol f F q ρ xBar β) :=
  Classical.epsilon_spec (existsUnique_isMinOn_subproblemObj f F hq hρ hβ xBar).exists

theorem isMinOn_subproblemObj_iff_eq_subproblemSol (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar ↔
      xStar = subproblemSol f F q ρ xBar β :=
  ⟨fun hmin ↦ (existsUnique_isMinOn_subproblemObj f F hq hρ hβ xBar).unique hmin
    (isMinOn_subproblemSol f F hq hρ hβ xBar), fun h ↦ h ▸ isMinOn_subproblemSol f F hq hρ hβ xBar⟩

theorem isMinOn_subproblemObj_iff_gradient_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (xBar xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar ↔
      gradient (subproblemObj f F q ρ xBar β) xStar = 0 := by
  refine ⟨fun hmin ↦ gradient_eq_zero_of_isLocalMin
    (hasGradientAt_subproblemObj f F hq ρ xBar β xStar).differentiableAt.hasGradientAt
    (hmin.isLocalMin univ_mem), fun hgrad ↦ ?_⟩
  rw [isMinOn_iff]; intro y _
  have hsq := subproblemObj_ge_add_inner_add_sq f F hq hρ xBar β xStar y
  rw [hgrad, inner_zero_left, add_zero] at hsq
  linarith [mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg ‖y - xStar‖)]

theorem gradient_subproblemObj_subproblemSol (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : EuclideanSpace ℝ (Fin n)) :
    gradient (subproblemObj f F q ρ xBar β) (subproblemSol f F q ρ xBar β) = 0 :=
  (isMinOn_subproblemObj_iff_gradient_eq_zero f F hq hρ hβ.le xBar _).mp
    (isMinOn_subproblemSol f F hq hρ hβ xBar)

/-- Strong-convexity model decrease $\bar{\mathcal{P}}^q_\rho(x^*; \bar{x}) \le
\mathcal{P}^q_\rho(\bar{x}) - \beta \|x^* - \bar{x}\|^2$ at any global subproblem minimizer. -/
theorem linPenaltyModel_le_penaltyFun_sub_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) {xBar xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (subproblemObj f F q ρ xBar β) Set.univ xStar) :
    linPenaltyModel f F q ρ xStar xBar ≤ penaltyFun f F q ρ xBar - β * ‖xStar - xBar‖ ^ 2 := by
  have hgrad0 : gradient (subproblemObj f F q ρ xBar β) xStar = 0 :=
    gradient_eq_zero_of_isLocalMin
      (hasGradientAt_subproblemObj f F hq ρ xBar β xStar).differentiableAt.hasGradientAt
      (hmin.isLocalMin univ_mem)
  have hsq := subproblemObj_ge_add_inner_add_sq f F hq hρ xBar β xStar xBar
  rw [hgrad0, inner_zero_left, add_zero, subproblemObj_self, subproblemObj_apply,
    norm_sub_rev xBar xStar] at hsq
  linarith

theorem linPenaltyModel_subproblemSol_le_penaltyFun_sub_sq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : EuclideanSpace ℝ (Fin n)) :
    linPenaltyModel f F q ρ (subproblemSol f F q ρ xBar β) xBar ≤
      penaltyFun f F q ρ xBar - β * ‖subproblemSol f F q ρ xBar β - xBar‖ ^ 2 :=
  linPenaltyModel_le_penaltyFun_sub_sq hq hρ (isMinOn_subproblemSol f F hq hρ hβ xBar)

/-- Quadratically regularized pseudo-criticality measure $\bar{\Psi}(x, \beta) =
\mathcal{P}^q_\rho(x) - \inf_{y \in \mathbb{R}^n} \left\{\bar{\mathcal{P}}^q_\rho(y; x) +
\frac{\beta}{2}\|y - x\|^2\right\}$. -/
noncomputable def pseudoCritMeasure (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  penaltyFun f F q ρ x - sInf (Set.range (subproblemObj f F q ρ x β))

theorem pseudoCritMeasure_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    pseudoCritMeasure f F q ρ x β =
      penaltyFun f F q ρ x - sInf (Set.range (subproblemObj f F q ρ x β)) := rfl

theorem pseudoCritMeasure_eq_sub_of_isMinOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ β : ℝ}
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (subproblemObj f F q ρ x β) Set.univ xStar) :
    pseudoCritMeasure f F q ρ x β = penaltyFun f F q ρ x - subproblemObj f F q ρ x β xStar := by
  let φ := subproblemObj f F q ρ x β
  have hlb : φ xStar ∈ lowerBounds (Set.range φ) := by
    rintro _ ⟨y, rfl⟩; exact (isMinOn_iff.mp hmin) y (mem_univ y)
  have hsInf : sInf (Set.range φ) = φ xStar :=
    le_antisymm (csInf_le ⟨φ xStar, hlb⟩ ⟨xStar, rfl⟩) (le_csInf (Set.range_nonempty φ) hlb)
  rw [pseudoCritMeasure_def, hsInf]

theorem pseudoCritMeasure_eq_sub_subproblemSol (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    pseudoCritMeasure f F q ρ x β =
      penaltyFun f F q ρ x - subproblemObj f F q ρ x β (subproblemSol f F q ρ x β) :=
  pseudoCritMeasure_eq_sub_of_isMinOn (isMinOn_subproblemSol f F hq hρ hβ x)

theorem pseudoCritMeasure_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ pseudoCritMeasure f F q ρ x β := by
  have hmin := isMinOn_subproblemSol f F hq hρ hβ x
  rw [pseudoCritMeasure_eq_sub_of_isMinOn hmin]
  have hle := (isMinOn_iff.mp hmin) x (mem_univ x)
  rw [subproblemObj_self] at hle; linarith

theorem half_beta_mul_norm_sub_sq_le_pseudoCritMeasure {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) {x xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (subproblemObj f F q ρ x β) Set.univ xStar) :
    (β / 2) * ‖xStar - x‖ ^ 2 ≤ pseudoCritMeasure f F q ρ x β := by
  rw [pseudoCritMeasure_eq_sub_of_isMinOn hmin, subproblemObj_apply]
  linarith [linPenaltyModel_le_penaltyFun_sub_sq hq hρ hmin]

/-- Stationary-point characterization for $\bar{\Psi}(x, \beta)$ when $q > 1$, $\rho \ge 0$,
$\beta > 0$, and $f, F$ are differentiable at $x$. -/
theorem pseudoCritMeasure_eq_zero_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ β : ℝ} (hq : 1 < q)
    (hρ : 0 ≤ ρ) (hβ : 0 < β) {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    pseudoCritMeasure f F q ρ x β = 0 ↔ IsCriticalPoint (penaltyFun f F q ρ) x := by
  rw [isCriticalPoint_iff]
  refine ⟨fun hzero ↦ ?_, fun hgrad0 ↦ ?_⟩
  · have hsq := half_beta_mul_norm_sub_sq_le_pseudoCritMeasure hq hρ
      (isMinOn_subproblemSol f F hq hρ hβ x)
    rw [hzero] at hsq
    have hx_eq : subproblemSol f F q ρ x β = x := by
      by_contra hne
      linarith [mul_pos (half_pos hβ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
    have hg0 := gradient_subproblemObj_subproblemSol f F hq hρ hβ x
    rwa [hx_eq, gradient_subproblemObj_self hq ρ β hf hF] at hg0
  · have hg_sub : gradient (subproblemObj f F q ρ x β) x = 0 := by
      rwa [gradient_subproblemObj_self hq ρ β hf hF]
    have hmin_x := (isMinOn_subproblemObj_iff_gradient_eq_zero f F hq hρ hβ.le x x).mpr hg_sub
    rw [pseudoCritMeasure_eq_sub_of_isMinOn hmin_x, subproblemObj_self, sub_self]

/-- Backward iterate difference $\Delta x_k = x_k - x_{k-1}$. -/
def stepDiff (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  x k - x (k - 1)

theorem stepDiff_def (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stepDiff x k = x k - x (k - 1) := rfl

@[simp, grind =] theorem stepDiff_succ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stepDiff x (k + 1) = x (k + 1) - x k := rfl

/-- Iterate and proximal-regularization sequence $(x_k, \beta_k)$ generated by the linearized
$\ell_q$ penalty (qLP) method with $\rho > 0$ and floor $\underline{\beta} \ge 1$. -/
def IsQLPSequence (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ βUnder : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) : Prop :=
  0 < ρ ∧ 1 ≤ βUnder ∧ ∀ k : ℕ,
    βUnder ≤ β (k + 1) ∧
      IsMinOn (subproblemObj f F q ρ (x k) (β (k + 1))) Set.univ (x (k + 1)) ∧
      penaltyFun f F q ρ (x (k + 1)) ≤
        linPenaltyModel f F q ρ (x (k + 1)) (x k) + (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2

theorem isQLPSequence_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ βUnder : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) :
    IsQLPSequence f F q ρ βUnder x β =
      (0 < ρ ∧ 1 ≤ βUnder ∧ ∀ k : ℕ, βUnder ≤ β (k + 1) ∧
        IsMinOn (subproblemObj f F q ρ (x k) (β (k + 1))) Set.univ (x (k + 1)) ∧
        penaltyFun f F q ρ (x (k + 1)) ≤
          linPenaltyModel f F q ρ (x (k + 1)) (x k) + (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2) :=
  rfl

@[simp, grind =] theorem isQLPSequence_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ βUnder : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) :
    IsQLPSequence f F q ρ βUnder x β ↔
      0 < ρ ∧ 1 ≤ βUnder ∧ ∀ k : ℕ, βUnder ≤ β (k + 1) ∧
        IsMinOn (subproblemObj f F q ρ (x k) (β (k + 1))) Set.univ (x (k + 1)) ∧
        penaltyFun f F q ρ (x (k + 1)) ≤
          linPenaltyModel f F q ρ (x (k + 1)) (x k) + (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 :=
  Iff.rfl

namespace IsQLPSequence

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}

theorem rho_pos (h : IsQLPSequence f F q ρ βUnder x β) : 0 < ρ := h.1
theorem one_le_betaUnder (h : IsQLPSequence f F q ρ βUnder x β) : 1 ≤ βUnder := h.2.1
theorem betaUnder_le (h : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) : βUnder ≤ β (k + 1) :=
  (h.2.2 k).1
theorem one_le_beta (h : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) : 1 ≤ β (k + 1) :=
  h.one_le_betaUnder.trans (h.betaUnder_le k)
theorem beta_pos (h : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) : 0 < β (k + 1) :=
  zero_lt_one.trans_le (h.one_le_beta k)
theorem isMinOn (h : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    IsMinOn (subproblemObj f F q ρ (x k) (β (k + 1))) Set.univ (x (k + 1)) := (h.2.2 k).2.1
theorem penaltyFun_le_linPenaltyModel_add_sq (h : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    penaltyFun f F q ρ (x (k + 1)) ≤
      linPenaltyModel f F q ρ (x (k + 1)) (x k) + (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 :=
  (h.2.2 k).2.2
theorem x_succ_eq_subproblemSol (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) (k : ℕ) :
    x (k + 1) = subproblemSol f F q ρ (x k) (β (k + 1)) :=
  (isMinOn_subproblemObj_iff_eq_subproblemSol f F hq h.rho_pos.le (h.beta_pos k)
    (x k) (x (k + 1))).mp (h.isMinOn k)
theorem gradient_eq_zero (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) (k : ℕ) :
    gradient f (x k) +
      (fderiv ℝ F (x k)).adjoint (ρ • signedPowVec (q - 1) (linCon F (x (k + 1)) (x k))) +
      β (k + 1) • (x (k + 1) - x k) = 0 := by
  rw [← gradient_subproblemObj f F hq ρ (x k) (β (k + 1)) (x (k + 1))]
  exact (isMinOn_subproblemObj_iff_gradient_eq_zero f F hq h.rho_pos.le (h.beta_pos k).le
    (x k) (x (k + 1))).mp (h.isMinOn k)

/-- Sufficient penalty decrease $\mathcal{P}^q_\rho(x_{k+1}) \le \mathcal{P}^q_\rho(x_k) -
\frac{\beta_{k+1}}{2}\|x_{k+1} - x_k\|^2$ when $q > 1$. -/
theorem penaltyFun_succ_le (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) (k : ℕ) :
    penaltyFun f F q ρ (x (k + 1)) ≤
      penaltyFun f F q ρ (x k) - (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  linarith [linPenaltyModel_le_penaltyFun_sub_sq hq h.rho_pos.le (h.isMinOn k),
    h.penaltyFun_le_linPenaltyModel_add_sq k]

theorem antitone_penaltyFun (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) :
    Antitone (fun k ↦ penaltyFun f F q ρ (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [h.penaltyFun_succ_le hq k,
      mul_nonneg (div_nonneg (h.beta_pos k).le zero_le_two) (sq_nonneg ‖x (k + 1) - x k‖)]

theorem pseudoCritMeasure_le_sub (h : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    pseudoCritMeasure f F q ρ (x k) (β (k + 1)) ≤
      penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1)) := by
  rw [pseudoCritMeasure_eq_sub_of_isMinOn (h.isMinOn k), subproblemObj_apply]
  linarith [h.penaltyFun_le_linPenaltyModel_add_sq k]

end IsQLPSequence

/-- Actual-to-predicted penalty decrease ratio
$r_k = \frac{\mathcal{P}^q_\rho(x_k) - \mathcal{P}^q_\rho(x_{k+1})}{\bar{\Psi}(x_k, \beta_{k+1})}$.
-/
noncomputable def modelDecreaseRatio (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) : ℝ :=
  (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) /
    pseudoCritMeasure f F q ρ (x k) (β (k + 1))

theorem modelDecreaseRatio_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    modelDecreaseRatio f F q ρ x β k =
      (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) /
        pseudoCritMeasure f F q ρ (x k) (β (k + 1)) := rfl

@[simp, grind =] theorem modelDecreaseRatio_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    modelDecreaseRatio f F q ρ x β k =
      (penaltyFun f F q ρ (x k) - penaltyFun f F q ρ (x (k + 1))) /
        pseudoCritMeasure f F q ρ (x k) (β (k + 1)) := rfl

theorem IsQLPSequence.one_le_modelDecreaseRatio_of_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β) {k : ℕ}
    (hpos : 0 < pseudoCritMeasure f F q ρ (x k) (β (k + 1))) :
    1 ≤ modelDecreaseRatio f F q ρ x β k := by
  rw [modelDecreaseRatio_apply, one_le_div hpos]; exact h.pseudoCritMeasure_le_sub k

/-- Acceptance bound $r_k \ge 1$ at any non-critical iterate $x_k$ when $q > 1$ and $f, F$ are
differentiable at $x_k$. -/
theorem IsQLPSequence.one_le_modelDecreaseRatio {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) {k : ℕ}
    (hf : DifferentiableAt ℝ f (x k)) (hF : DifferentiableAt ℝ F (x k))
    (hcrit : ¬ IsCriticalPoint (penaltyFun f F q ρ) (x k)) :
    1 ≤ modelDecreaseRatio f F q ρ x β k := by
  have hne : pseudoCritMeasure f F q ρ (x k) (β (k + 1)) ≠ 0 := fun h0 ↦
    hcrit ((pseudoCritMeasure_eq_zero_iff hq h.rho_pos.le (h.beta_pos k) hf hF).mp h0)
  exact h.one_le_modelDecreaseRatio_of_pos
    ((pseudoCritMeasure_nonneg f F hq h.rho_pos.le (h.beta_pos k) (x k)).lt_of_ne' hne)

end SubproblemAndAlgorithm

/-! ### 5. Lyapunov Sequence and Shared Convergence Parameters -/

section LyapunovAndParameters

variable {n m : ℕ}

/-- Lyapunov sequence $P_k = \mathcal{P}^q_\rho(x_k)$ along the iterates $x_k$. -/
noncomputable def lyapunovSeq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ := penaltyFun f F q ρ (x k)

theorem lyapunovSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    lyapunovSeq f F q ρ x k = penaltyFun f F q ρ (x k) := rfl

@[simp, grind =] theorem lyapunovSeq_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (q ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    lyapunovSeq f F q ρ x k = penaltyFun f F q ρ (x k) := rfl

theorem IsQLPSequence.lyapunovSeq_succ_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) (k : ℕ) :
    lyapunovSeq f F q ρ x (k + 1) ≤
      lyapunovSeq f F q ρ x k - (β (k + 1) / 2) * ‖stepDiff x (k + 1)‖ ^ 2 := by
  simpa only [lyapunovSeq_apply, stepDiff_succ] using h.penaltyFun_succ_le hq k

theorem IsQLPSequence.antitone_lyapunovSeq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β) (hq : 1 < q) :
    Antitone (lyapunovSeq f F q ρ x) := h.antitone_penaltyFun hq

/-- Initial constraint-violation bound $\|F(x_0)\|_q^q \le \min\{1, q c_0 / \rho\}$ with $c_0 > 0$.
-/
def InitViolationBound (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q ρ c₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < c₀ ∧ lqNormPow q (F x₀) ≤ min 1 (q * c₀ / ρ)

theorem initViolationBound_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q ρ c₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    InitViolationBound F q ρ c₀ x₀ = (0 < c₀ ∧ lqNormPow q (F x₀) ≤ min 1 (q * c₀ / ρ)) := rfl

@[simp, grind =] theorem initViolationBound_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q ρ c₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    InitViolationBound F q ρ c₀ x₀ ↔ 0 < c₀ ∧ lqNormPow q (F x₀) ≤ min 1 (q * c₀ / ρ) :=
  Iff.rfl

theorem InitViolationBound.c0_pos {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ c₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (h : InitViolationBound F q ρ c₀ x₀) :
    0 < c₀ := h.1
theorem InitViolationBound.lqNormPow_le_one
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ c₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : InitViolationBound F q ρ c₀ x₀) :
    lqNormPow q (F x₀) ≤ 1 := h.2.trans (min_le_left _ _)
theorem InitViolationBound.lqNormPow_le_div
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ c₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : InitViolationBound F q ρ c₀ x₀) :
    lqNormPow q (F x₀) ≤ q * c₀ / ρ := h.2.trans (min_le_right _ _)

theorem InitViolationBound.norm_le_one
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ c₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : InitViolationBound F q ρ c₀ x₀)
    (hq : q ∈ Set.Ioc 1 2) : ‖F x₀‖ ≤ 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hrpow : ‖F x₀‖ ^ q ≤ 1 := (norm_rpow_le_lqNormPow hq (F x₀)).trans h.lqNormPow_le_one
  calc ‖F x₀‖ = (‖F x₀‖ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ (1 : ℝ) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) hrpow (one_div_nonneg.mpr hq_pos.le)
    _ = 1 := Real.one_rpow _

/-- Upper penalty-level constant $\bar{P} = \bar{\alpha} + c_0$. -/
def barP (αBar c₀ : ℝ) : ℝ := αBar + c₀

theorem barP_def (αBar c₀ : ℝ) : barP αBar c₀ = αBar + c₀ := rfl
@[simp, grind =] theorem barP_apply (αBar c₀ : ℝ) : barP αBar c₀ = αBar + c₀ := rfl

/-- Initial penalty upper bound $\mathcal{P}^q_\rho(x_0) \le \bar{P}$ under
`BoundedOnUnitViolation` and `InitViolationBound` for $q \in (1, 2]$ and $\rho > 0$. -/
theorem penaltyFun_le_barP_of_initViolationBound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ αBar c₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Set.Ioc 1 2) (hρ : 0 < ρ)
    (hbnd : BoundedOnUnitViolation f F αBar) (hinit : InitViolationBound F q ρ c₀ x₀) :
    penaltyFun f F q ρ x₀ ≤ barP αBar c₀ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hfx : f x₀ ≤ αBar := (boundedOnUnitViolation_iff f F αBar).mp hbnd x₀
    (hinit.norm_le_one hq)
  have hpen : (ρ / q) * lqNormPow q (F x₀) ≤ c₀ := by
    have hmul := mul_le_mul_of_nonneg_left hinit.lqNormPow_le_div (div_pos hρ hq_pos).le
    have hsimpl : (ρ / q) * (q * c₀ / ρ) = c₀ := by field_simp [hq_pos.ne', hρ.ne']
    linarith
  rw [penaltyFun_apply, barP_apply]; linarith

/-- Penalty-parameter threshold $\rho \ge \max\{1, (q + 1) \rho_0\}$ with $\rho_0 \ge 0$. -/
def PenaltyLowerBound (q ρ₀ ρ : ℝ) : Prop := 0 ≤ ρ₀ ∧ max 1 ((q + 1) * ρ₀) ≤ ρ

theorem penaltyLowerBound_def (q ρ₀ ρ : ℝ) :
    PenaltyLowerBound q ρ₀ ρ = (0 ≤ ρ₀ ∧ max 1 ((q + 1) * ρ₀) ≤ ρ) := rfl
@[simp, grind =] theorem penaltyLowerBound_iff (q ρ₀ ρ : ℝ) :
    PenaltyLowerBound q ρ₀ ρ ↔ 0 ≤ ρ₀ ∧ max 1 ((q + 1) * ρ₀) ≤ ρ := Iff.rfl

theorem PenaltyLowerBound.rho0_nonneg {q ρ₀ ρ : ℝ} (h : PenaltyLowerBound q ρ₀ ρ) : 0 ≤ ρ₀ := h.1
theorem PenaltyLowerBound.one_le {q ρ₀ ρ : ℝ} (h : PenaltyLowerBound q ρ₀ ρ) : 1 ≤ ρ :=
  (le_max_left 1 ((q + 1) * ρ₀)).trans h.2
theorem PenaltyLowerBound.pos {q ρ₀ ρ : ℝ} (h : PenaltyLowerBound q ρ₀ ρ) : 0 < ρ :=
  zero_lt_one.trans_le h.one_le
theorem PenaltyLowerBound.mul_rho0_le {q ρ₀ ρ : ℝ} (h : PenaltyLowerBound q ρ₀ ρ) :
    (q + 1) * ρ₀ ≤ ρ := (le_max_right 1 ((q + 1) * ρ₀)).trans h.2
theorem PenaltyLowerBound.rho0_le {q ρ₀ ρ : ℝ} (h : PenaltyLowerBound q ρ₀ ρ) (hq : 0 ≤ q) :
    ρ₀ ≤ ρ := (by nlinarith [h.rho0_nonneg] : ρ₀ ≤ (q + 1) * ρ₀).trans h.mul_rho0_le

/-- Initial penalty-infimum gap estimate
$\underline{P}_{\rho_0} + \frac{\rho}{q + 1}\|F(x_0)\|_q^q \le \bar{P}$ for $q \in (1, 2]$. -/
theorem penaltyInf_add_violation_le_barP {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {q ρ₀ ρ αBar c₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Set.Ioc 1 2)
    (hsub : HasCompactSublevels f) (hbnd : BoundedOnUnitViolation f F αBar)
    (hinit : InitViolationBound F q ρ c₀ x₀) (hρ : PenaltyLowerBound q ρ₀ ρ) :
    penaltyInf f F q ρ₀ + (ρ / (q + 1)) * lqNormPow q (F x₀) ≤ barP αBar c₀ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_pos : 0 < q + 1 := by linarith
  have hinf : penaltyInf f F q ρ₀ ≤ penaltyFun f F q ρ₀ x₀ :=
    penaltyInf_le hsub hρ.rho0_nonneg hq_pos x₀
  have htop : penaltyFun f F q ρ x₀ ≤ barP αBar c₀ :=
    penaltyFun_le_barP_of_initViolationBound hq hρ.pos hbnd hinit
  have hcoef : ρ₀ / q + ρ / (q + 1) ≤ ρ / q := by
    have h1 := div_le_div_of_nonneg_right ((le_div_iff₀' hq1_pos).mpr hρ.mul_rho0_le) hq_pos.le
    have hid : (ρ / (q + 1)) / q + ρ / (q + 1) = ρ / q := by
      field_simp [hq_pos.ne', hq1_pos.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (lqNormPow_nonneg q (F x₀))
  rw [penaltyFun_apply] at hinf; rw [penaltyFun_apply] at htop
  linarith [show (ρ₀ / q + ρ / (q + 1)) * lqNormPow q (F x₀) =
    (ρ₀ / q) * lqNormPow q (F x₀) + (ρ / (q + 1)) * lqNormPow q (F x₀) by ring]

/-- Supremum $\bar{\beta} = \sup_{k \ge 0} \beta_{k+1}$ of the regularization sequence. -/
noncomputable def barBeta (β : ℕ → ℝ) : ℝ := sSup (Set.range fun k : ℕ ↦ β (k + 1))

theorem barBeta_def (β : ℕ → ℝ) : barBeta β = sSup (Set.range fun k : ℕ ↦ β (k + 1)) := rfl
theorem le_barBeta {β : ℕ → ℝ} (hBdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) (k : ℕ) :
    β (k + 1) ≤ barBeta β := le_csSup hBdd ⟨k, rfl⟩
theorem barBeta_le {β : ℕ → ℝ} {B : ℝ} (hB : ∀ k : ℕ, β (k + 1) ≤ B) : barBeta β ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hB k)
theorem one_le_barBeta {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (h : IsQLPSequence f F q ρ βUnder x β)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) : 1 ≤ barBeta β :=
  (h.one_le_beta 0).trans (le_barBeta hBdd 0)

end LyapunovAndParameters

/-! ### 6. Intended-Domain Non-Vacuity Witness in $\mathbb{R}^2$ -/

/-- Non-degenerate qLP trajectory witness in $\mathbb{R}^2$ ($n = 2$, $m = 2$,
$q = 3 / 2 \in (1, 2]$) with nonzero initial constraint violation, non-stationary initial iterate,
nontrivial first step $\Delta x_1 \ne 0$, and acceptance ratio $r_0 \ge 1$. -/
theorem exists_qlpSequence_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (β : ℕ → ℝ),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧
      IsWellPosedProblem f F ∧ HasCompactSublevels f ∧ BoundedOnUnitViolation f F 2 ∧
        PenaltyLowerBound (3 / 2) 0 2 ∧ InitViolationBound F (3 / 2) 2 1 (x 0) ∧
        F (x 0) ≠ 0 ∧ IsQLPSequence f F (3 / 2) 2 2 x β ∧
        ¬ IsCriticalPoint (penaltyFun f F (3 / 2) 2) (x 0) ∧
        stepDiff x 1 ≠ 0 ∧ 1 ≤ modelDecreaseRatio f F (3 / 2) 2 x β 0 ∧
        BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) ∧ barBeta β = 2 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 / 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z - e0
  let β : ℕ → ℝ := fun _ ↦ 2
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (e0 + e1) fun _ xk ↦ subproblemSol f F (3 / 2) 2 xk 2
  have hq : (3 / 2 : ℝ) ∈ Set.Ioc 1 2 := ⟨by norm_num, by norm_num⟩
  have hf_has : ∀ z, HasGradientAt f z z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
  have hf_grad : ∀ z, gradient f z = z := fun z ↦ (hf_has z).gradient
  have hF_has : ∀ z, HasFDerivAt F (ContinuousLinearMap.id ℝ _) z :=
    fun z ↦ (hasFDerivAt_id z).sub_const e0
  have hF_fderiv : ∀ z, fderiv ℝ F z = ContinuousLinearMap.id ℝ _ := fun z ↦ (hF_has z).fderiv
  have hf_cd : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hasGradientAt_iff_hasFDerivAt.mp (hf_has z)).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ f = fun z ↦ InnerProductSpace.toDual ℝ _ z :=
      funext fun z ↦ (hasGradientAt_iff_hasFDerivAt.mp (hf_has z)).fderiv
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ _).continuous
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv, funext hF_fderiv]
    exact ⟨fun z ↦ (hF_has z).differentiableAt, continuous_const⟩
  have hlinCon_eq : ∀ y z, linCon F y z = F y := fun y z ↦ by
    simp only [linCon_apply, hF_fderiv, ContinuousLinearMap.id_apply, F]; abel
  have hf_quad : ∀ y z, f y = linObj f y z + (1 / 2 : ℝ) * ‖y - z‖ ^ 2 := fun y z ↦ by
    simp only [linObj_apply, hf_grad, f]
    conv_lhs => rw [show y = z + (y - z) by abel, norm_add_sq_real z (y - z)]
    ring
  have hqlp : IsQLPSequence f F (3 / 2) 2 2 x β := by
    refine ⟨by norm_num, by norm_num, fun k ↦ ⟨le_rfl,
      isMinOn_subproblemSol f F hq.1 (by norm_num) (by norm_num) (x k), ?_⟩⟩
    rw [penaltyFun_apply, linPenaltyModel_apply, hlinCon_eq, hf_quad (x (k + 1)) (x k)]
    dsimp only [β]; linarith [sq_nonneg ‖x (k + 1) - x k‖]
  have hf_sub : HasCompactSublevels f := fun α ↦ by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_Iic.preimage (continuous_const.mul (continuous_norm.pow 2))) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (2 * α) + 1, fun z hz ↦ ?_⟩
    have hle : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ α := hz
    nlinarith [norm_nonneg z, le_max_left (0 : ℝ) (2 * α),
      (le_max_of_le_right (by linarith) : ‖z‖ ^ 2 ≤ max 0 (2 * α))]
  have hbnd : BoundedOnUnitViolation f F 2 := by
    rw [boundedOnUnitViolation_iff]; intro z hz
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hzn : ‖z‖ ≤ 2 := by
      calc ‖z‖ = ‖(z - e0) + e0‖ := by congr 1; abel
        _ ≤ ‖z - e0‖ + ‖e0‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add hz (le_of_eq he0)
        _ = 2 := by norm_num
    change (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ 2; nlinarith [norm_nonneg z]
  have hx0_F : F (x 0) = e1 := by change (e0 + e1) - e0 = e1; abel
  have he1_lq : lqNormPow (3 / 2) e1 = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [lqNormPow_apply, Fin.sum_univ_two]
    simp [e1, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hinit : InitViolationBound F (3 / 2) 2 1 (x 0) := by
    refine ⟨zero_lt_one, ?_⟩; rw [hx0_F, he1_lq]
    have hpow_le : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hpow_le
    exact le_min (by linarith) (by norm_num; linarith)
  have hFx0_ne : F (x 0) ≠ 0 := by
    rw [hx0_F]; intro h0; have hc : e1.ofLp 1 = 0 := by rw [h0]; rfl
    simp [e1] at hc
  have hnot_crit : ¬ IsCriticalPoint (penaltyFun f F (3 / 2) 2) (x 0) := by
    rw [isCriticalPoint_iff, gradient_penaltyFun hq.1 2 (hf_has (x 0)).differentiableAt
      (hF_has (x 0)).differentiableAt, hf_grad, hF_fderiv, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, hx0_F]
    intro h0
    have hc := congr_fun (congrArg WithLp.ofLp h0) 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      signedPowVec_ofLp_apply, signedPowScalar_apply, WithLp.ofLp_zero, Pi.zero_apply] at hc
    have hx0_1 : (x 0).ofLp 1 = 1 / 2 := by simp [x, e0, e1]
    have he1_1 : e1.ofLp 1 = 1 / 2 := by simp [e1]
    rw [hx0_1, he1_1, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_mul] at hc
    linarith [Real.rpow_pos_of_pos (abs_pos.mpr (by norm_num : (1 / 2 : ℝ) ≠ 0)) ((3 / 2 : ℝ) - 1)]
  have hstep_ne : stepDiff x 1 ≠ 0 := by
    rw [stepDiff_succ, sub_ne_zero]; intro heq
    have hpsi0 : pseudoCritMeasure f F (3 / 2) 2 (x 0) 2 = 0 := by
      rw [pseudoCritMeasure_eq_sub_of_isMinOn (heq ▸ hqlp.isMinOn 0), subproblemObj_self, sub_self]
    exact hnot_crit ((pseudoCritMeasure_eq_zero_iff hq.1 (by norm_num) (by norm_num)
      (hf_has (x 0)).differentiableAt (hF_has (x 0)).differentiableAt).mp hpsi0)
  have hBdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) := ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  refine ⟨f, F, x, β, hf_cd, hF_cd,
    ⟨⟨e0, by simp [feasibleSet_def, F]⟩, ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩⟩,
    hf_sub, hbnd, ⟨le_rfl, by norm_num⟩, hinit, hFx0_ne, hqlp, hnot_crit, hstep_ne,
    hqlp.one_le_modelDecreaseRatio hq.1 (hf_has (x 0)).differentiableAt
      (hF_has (x 0)).differentiableAt hnot_crit,
    hBdd, le_antisymm (barBeta_le fun _ ↦ le_rfl) (le_barBeta hBdd 0)⟩

end Papers.arxiv_2503_08522
