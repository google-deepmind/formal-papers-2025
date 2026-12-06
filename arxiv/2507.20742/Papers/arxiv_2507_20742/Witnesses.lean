module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yildiz, D. Kayki, E. Gudekli,
   "Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742,
   https://arxiv.org/abs/2507.20742v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Yıldız, D. Kaykı, and E. Güdekli,
"Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742 (v1),
https://arxiv.org/abs/2507.20742v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20742.DeterminantDynamics
public import Papers.arxiv_2507_20742.EvolutionODE
public import Papers.arxiv_2507_20742.Hamiltonians
public import Papers.arxiv_2507_20742.QuantumSystems

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuity Norm Framework: Non-Vacuity Witnesses and Statement Discrepancy Counterexamples

This module provides concrete, non-degenerate `GL(2, ℝ)` and `U(2)` witnesses and compiling
analytical counterexamples accompanying `arXiv:2507.20742v1`
(*Continuity Norm Framework for the Evolution of Nonsingular Matrices*,
L. Yıldız, D. Kaykı, and E. Güdekli):

1. **Intended-domain non-vacuity witnesses**:
   - `Papers.arxiv_2507_20742.witness_twoSidedPropagatorSol_nondegenerate`: constructs
     non-commuting `2 × 2` real generator paths `A(t), B(t)` and nonsingular initial matrix `M₀`
     (`det M₀ = 5`), instantiates `theorem_1_existence_and_uniqueness`, and evaluates
     `det M(t) = 5 * exp(2t)`.
   - `Papers.arxiv_2507_20742.witness_bernoulli_and_repulsive_feedback`: constructs a
     non-diagonal rotating `2 × 2` trajectory solving `M'(t) = A M(t) + radialFeedback (M t) γ`
     with `γ = -1 / 10`, instantiates `bernoulli_det_solution`,
     `repulsive_feedback_det_lower_bound`, and `near_singularity_det_linearization_bound`, and
     evaluates `det M(t) = (1 + t / 5)⁻¹`.
   - `Papers.arxiv_2507_20742.witness_levelCrossing_unitary_evolution`: constructs a two-level
     quantum system passing through an exact level crossing `E₁(1) * E₂(1) = Δ^2` (`det H(1) = 0`),
     verifies `U(1) ∈ U(2)`, computes `det U(t) = exp(-i (t^2 / 2 + t))` and
     `Re[det U(1)] = cos(3 / 2)`, and verifies strict positivity of `continuityFunctional` for the
     real level-crossing matrix at `t = 1`.
   - `Papers.arxiv_2507_20742.witness_regularizedFeedback_singular_and_limit`: verifies
     Tikhonov invertibility and `C^∞` smoothness on a rank-1 singular `2 × 2` matrix `S ≠ 0` with
     `det S = 0`, and `𝓝[>] 0` convergence to `singularFeedback` on a nonsingular matrix.
2. **Compiling counterexamples for `README.md#formalization-notes`**:
   - `Papers.arxiv_2507_20742.counterexample_scalarDetFeedback_det_ode`: exhibits an exact
     analytic solution `M(t) ∈ GL(2, ℝ)` on `(-1/2, 1/2)` to
     `M'(t) = A(t) M(t) + M(t) B(t) + scalarDetFeedback (M t) γ` (`A = B = 0, γ = 1`) whose
     determinant derivative at `t = 0` is `6 ≠ 8 = det M(0) * (Tr[A+B] + γ n det M(0))`.
   - `Papers.arxiv_2507_20742.counterexample_lyapunov_sub_unit_deriv`: exhibits a global smooth
     solution `M(t) ∈ GL(2, ℝ)` to `M'(t) = A(t) M(t) + M(t) B(t) + radialFeedback (M t) γ` with
     `Tr[A+B] = -1/2 < 0`, `γ = 1 > 0`, and `0 < det M(0) = 1/9 < 1` where
     `Tr[A+B] + γ n det M(0) = -5/18 < 0` yet `(d/dt)|log det M(t)|_{t=0} = +5/18 > 0`.
   - `Papers.arxiv_2507_20742.counterexample_lyapunov_super_unit_positive_deriv`: exhibits an
     open-interval smooth solution `M(t) ∈ GL(2, ℝ)` with `Tr[A+B] = -1/2 < 0`, `γ = 1 > 0`, and
     `det M(0) = 4 > 1` where `(d/dt)|log det M(t)|_{t=0} = +15/2 > 0`.
   - `Papers.arxiv_2507_20742.counterexample_lyapunov_not_differentiable_at_one`: exhibits an
     open-interval smooth solution `M(t) ∈ GL(2, ℝ)` with `Tr[A+B] = -1/2 < 0`, `γ = 1 > 0`, and
     `det M(0) = 1` crossing `det M = 1` transversely where `t ↦ |log det M(t)|` fails to be
     differentiable at `t = 0`.
   - `Papers.arxiv_2507_20742.witness_nonlinear_blowup_fin2`: exhibits finite-time blowup at
     `t_f = 1/2` for `M'(t) = radialFeedback (M t) 1` with `M(0) = I₂`.

## Main declarations

* `Papers.arxiv_2507_20742.witness_twoSidedPropagatorSol_nondegenerate`
* `Papers.arxiv_2507_20742.witness_bernoulli_and_repulsive_feedback`
* `Papers.arxiv_2507_20742.witness_levelCrossing_unitary_evolution`
* `Papers.arxiv_2507_20742.witness_regularizedFeedback_singular_and_limit`
* `Papers.arxiv_2507_20742.counterexample_scalarDetFeedback_det_ode`
* `Papers.arxiv_2507_20742.counterexample_lyapunov_sub_unit_deriv`
* `Papers.arxiv_2507_20742.counterexample_lyapunov_super_unit_positive_deriv`
* `Papers.arxiv_2507_20742.counterexample_lyapunov_not_differentiable_at_one`
* `Papers.arxiv_2507_20742.witness_nonlinear_blowup_fin2`
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2507_20742

section WitnessHelpers

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_fin2_of_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h : ∀ i j : Fin 2, HasDerivAt (fun s ↦ M s i j) (M' i j) t) :
    HasDerivAt M M' t := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := continuous_id.matrixOf }
  have hpi : HasDerivAt (fun s i j ↦ M s i j) (fun i j ↦ M' i j) t :=
    (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      (h i j).hasFDerivAt).hasDerivAt.congr_deriv (by ext i j; simp)
  exact ((L.hasFDerivAt (x := fun i j ↦ M t i j)).comp_hasDerivAt t hpi).congr_deriv rfl

end WitnessHelpers

private lemma continuousOn_fin2_of_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {S : Set ℝ}
    (h : ∀ i j : Fin 2, ContinuousOn (fun s ↦ M s i j) S) :
    ContinuousOn M S := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := continuous_id.matrixOf }
  exact L.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr (h i))

section IntendedDomainWitnesses

open scoped Matrix.Norms.Operator

/-- **Non-degenerate `GL(2, ℝ)` trajectory witness**: constructs non-commuting `2 × 2` real
generator paths `A(t), B(t)` and nonsingular initial matrix `M₀` (`M₀.det = 5`), verifies
all conclusions of `theorem_1_existence_and_uniqueness` on `[0, 1]`, and computes the exact
evolving determinant `(M t).det = 5 * Real.exp (2 * t)`. -/
theorem witness_twoSidedPropagatorSol_nondegenerate :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else (if i = 0 then t else 0)
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 0 else -1) else (if i = 0 then 1 else -1)
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 3) else 1
    let M := twoSidedPropagatorSol A B 0 1 zero_le_one M₀
    A 0 * B 0 ≠ B 0 * A 0 ∧
    M₀.det = 5 ∧
    M 0 = M₀ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (M t).det = 5 * Real.exp (2 * t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 5 ≤ (M t).det) ∧
    (∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, continuityFunctional M 1 t ≤ C) ∧
    (∃ C_op : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, continuityNormOp M t ≤ C_op) := by
  intro A B M₀ M
  have hnoncomm : A 0 * B 0 ≠ B 0 * A 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, A, B] at h01
    norm_num at h01
  have hdet0 : M₀.det = 5 := by
    rw [Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, M₀]
    norm_num
  have hM₀_pos : 0 < |M₀.det| := by rw [hdet0]; norm_num
  have hA : ContinuousOn A (Icc (0 : ℝ) 1) := by
    refine continuousOn_fin2_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Matrix.of_apply, A]
    · exact continuousOn_const
    · exact continuousOn_id
    · exact continuousOn_const
    · exact continuousOn_const
  have hB : ContinuousOn B (Icc (0 : ℝ) 1) := continuousOn_const
  have htr : (fun τ : ℝ ↦ (A τ + B τ).trace) = fun _ ↦ (2 : ℝ) := by
    ext τ
    simp [Matrix.trace, A, B]
  obtain ⟨h0, _, _, _, _, _, hCF, hCOp, _⟩ :=
    theorem_1_existence_and_uniqueness zero_lt_one hA hB hM₀_pos zero_lt_one
  refine ⟨hnoncomm, hdet0, h0, fun t ht ↦ ?_, fun t ht ↦ ?_, hCF, hCOp⟩
  · rw [det_twoSidedPropagatorSol zero_le_one hA hB M₀ ht, hdet0, htr,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t 2]
  · have hdet_eq : (M t).det = 5 * Real.exp (2 * t) := by
      rw [det_twoSidedPropagatorSol zero_le_one hA hB M₀ ht, hdet0, htr,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t 2]
    rw [hdet_eq]
    have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith [ht.1])
    linarith

/-- **Bernoulli, linearization, and repulsive-feedback witness**: for the non-diagonal
rotation-modulated trajectory `M(t) = (1 + t / 5) ^ (-1 / 2) • R(t)` with skew-symmetric generator
`A = [[0, -1], [1, 0]]`, `B = 0`, and repulsive feedback `γ = -1 / 10` on `[0, 1]`, verifies the
ODE, exact determinant `(M t).det = (1 + t / 5)⁻¹`, global positivity from
`repulsive_feedback_det_lower_bound`, and the `O((det M₀)^2)` linearization bound from
`near_singularity_det_linearization_bound` at `t = 1`. -/
theorem witness_bernoulli_and_repulsive_feedback :
    let m : ℝ → ℝ := fun t ↦ (1 + t / 5) ^ (-1 / 2 : ℝ)
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.cos t else -Real.sin t)
        else (if j = 0 then Real.sin t else Real.cos t)
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ m t • R t
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -1 else 1
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    A 0 ≠ 0 ∧
    (M 0).det = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) (-1 / 10))
        (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (M t).det = 1 / (1 + t / 5)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < |(M t).det|) ∧
    |(M 1).det - (M 0).det * traceFactor A B 0 1| ≤
      2 * |(-1 / 10 : ℝ)| * (Fintype.card (Fin 2) : ℝ) * ((M 0).det) ^ 2 *
        traceFactor A B 0 1 * ∫ τ in (0 : ℝ)..1, traceFactor A B 0 τ := by
  intro m R M A B
  have hAne : A 0 ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  have hu_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t / 5 := by
    intro t ht
    linarith [ht.1]
  have hRdet : ∀ t : ℝ, (R t).det = 1 := by
    intro t
    rw [Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero, R]
    calc
      Real.cos t * Real.cos t - -Real.sin t * Real.sin t
          = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq t
  have hdet_eq : ∀ t : ℝ, (M t).det = m t ^ 2 := by
    intro t
    rw [Matrix.det_smul, hRdet t, mul_one, Fintype.card_fin]
  have hdet0 : (M 0).det = 1 := by
    rw [hdet_eq 0]
    simp [m]
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (A t * R t) t := by
    intro t
    refine hasDerivAt_fin2_of_entries fun i j ↦ ?_
    have hrhs : (A t * R t) i j =
        if i = 0 then (if j = 0 then -Real.sin t else -Real.cos t)
        else (if j = 0 then Real.cos t else -Real.sin t) := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, A, R]
    rw [hrhs]
    fin_cases i <;> fin_cases j
    · exact Real.hasDerivAt_cos t
    · exact (Real.hasDerivAt_sin t).neg
    · exact Real.hasDerivAt_sin t
    · exact Real.hasDerivAt_cos t
  have hm_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt m (-1 / 10 * m t ^ 3) t := by
    intro t ht
    set u : ℝ := 1 + t / 5
    have hu : 0 < u := hu_pos t ht
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s / 5) (1 / 5 : ℝ) t :=
      (((hasDerivAt_id t).div_const (5 : ℝ)).const_add (1 : ℝ)).congr_deriv (by norm_num)
    have hrpow := hinner.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hu.ne')
    refine hrpow.congr_deriv ?_
    have hpow3 : (u ^ (-1 / 2 : ℝ)) ^ 3 = u ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
      norm_num
    have hexp_sub : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
    change (1 / 5 : ℝ) * (-1 / 2 : ℝ) * u ^ ((-1 / 2 : ℝ) - 1) = -1 / 10 * m t ^ 3
    rw [hexp_sub, show m t = u ^ (-1 / 2 : ℝ) from rfl, hpow3]
    ring
  have hode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) (-1 / 10))
        (Icc 0 1) t := by
    intro t ht
    have hmul := ((hm_deriv t ht).smul (hR_deriv t)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    refine hmul.congr_deriv ?_
    rw [radialFeedback_apply, hdet_eq t]
    simp only [A, B, M, Matrix.mul_zero, add_zero, Matrix.mul_smul, smul_smul]
    rw [show (-1 / 10 * m t ^ 2 * m t : ℝ) = -1 / 10 * m t ^ 3 by ring]
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1) := continuousOn_const
  have hB_cont : ContinuousOn B (Icc (0 : ℝ) 1) := continuousOn_const
  have htr0 : ∀ τ : ℝ, (A τ + B τ).trace = 0 := fun τ ↦ by simp [Matrix.trace, A, B]
  have htf_eq : ∀ τ : ℝ, traceFactor A B 0 τ = 1 := by
    intro τ
    simp [traceFactor_apply, htr0]
  have hbern := bernoulli_det_solution zero_le_one hA_cont hB_cont
    (by rw [hdet0]; exact one_ne_zero) hode
  have hrep := repulsive_feedback_det_lower_bound zero_le_one hA_cont hB_cont
    (by rw [hdet0]; exact one_ne_zero) (by rw [hdet0]; norm_num) hode
  have hsmall : |(-1 / 10 : ℝ) * (Fintype.card (Fin 2) : ℝ) * (M 0).det *
      ∫ τ in (0 : ℝ)..1, traceFactor A B 0 τ| ≤ 1 / 2 := by
    simp_rw [htf_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [hdet0, Fintype.card_fin]
    norm_num
  have hlin := near_singularity_det_linearization_bound zero_le_one hA_cont hB_cont
    (by rw [hdet0]; exact one_ne_zero) hode (right_mem_Icc.mpr zero_le_one) hsmall
  refine ⟨hAne, hdet0, hode, fun t ht ↦ ?_, fun t ht ↦ (hrep t ht).1, hlin⟩
  have hdiv := (hbern t ht).2.2
  simp_rw [htf_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hdiv
  rw [hdiv, hdet0, Fintype.card_fin]
  norm_num
  ring

/-- **Two-level quantum level-crossing and unitary evolution witness**: for `E₁(t) = t`,
`E₂(t) = 1`, `Δ = 1`, and `ħ = 1` on `[0, 2]`, the Hamiltonian becomes singular at `t = 1`
(`det H(1) = 0`), while the quantum evolution operator `U(t)` stays in `U(2)` with
`det U(t) = exp(-i (t^2 / 2 + t))`, `Re[det U(1)] = cos(3 / 2)`, and positive real continuity
functional `continuityFunctional (levelCrossingReal E₁ E₂ 1) 2 1 = 2`. -/
theorem witness_levelCrossing_unitary_evolution :
    let E₁ : ℝ → ℝ := fun s ↦ s
    let E₂ : ℝ → ℝ := fun _ ↦ 1
    let H := levelCrossingHam E₁ E₂ 1
    let U := quantumEvolutionOp H 0 2 (by norm_num) 1
    (H 1).det = 0 ∧
    ¬ IsUnit (H 1) ∧
    (∀ t : ℝ, U t ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      (U t).det = Complex.exp (-(Complex.I) * (((t ^ 2 / 2 + t : ℝ) : ℂ)))) ∧
    (U 1).det.re = Real.cos (3 / 2) ∧
    continuityFunctional (levelCrossingReal E₁ E₂ 1) 2 1 = 2 := by
  intro E₁ E₂ H U
  have hE₁ : ContinuousOn E₁ (Icc (0 : ℝ) 2) := continuousOn_id
  have hE₂ : ContinuousOn E₂ (Icc (0 : ℝ) 2) := continuousOn_const
  have hcross : E₁ 1 * E₂ 1 = (1 : ℝ) ^ 2 := by simp [E₁, E₂]
  obtain ⟨hdetH, hnunit, _, _, _, _⟩ :=
    quantumEvolutionOp_levelCrossingHam_unitary_at_crossing 1 (by norm_num) hE₁ hE₂ 1
      (by constructor <;> norm_num) hcross
  have hHcont : ContinuousOn H (Icc (0 : ℝ) 2) := by
    let L : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toLinearMap := (Matrix.ofLinearEquiv ℂ).toLinearMap.restrictScalars ℝ
        cont := continuous_id.matrixOf }
    refine L.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      continuousOn_pi.mpr fun j ↦ ?_)
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_ofReal.comp_continuousOn hE₁
    · exact continuousOn_const
    · exact continuousOn_const
    · exact Complex.continuous_ofReal.comp_continuousOn hE₂
  have hHherm : ∀ s ∈ Icc (0 : ℝ) 2, (H s).IsHermitian :=
    fun s _ ↦ isHermitian_levelCrossingHam E₁ E₂ 1 s
  have hint : ∀ t : ℝ, ∫ τ in (0 : ℝ)..t, (E₁ τ + E₂ τ) = t ^ 2 / 2 + t := by
    intro t
    have hi1 : IntervalIntegrable E₁ MeasureTheory.volume 0 t :=
      continuous_id.intervalIntegrable 0 t
    have hi2 : IntervalIntegrable E₂ MeasureTheory.volume 0 t :=
      continuous_const.intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hi1 hi2, integral_id, intervalIntegral.integral_const]
    dsimp [E₂]
    ring
  refine ⟨hdetH, hnunit,
    fun t ↦ quantumEvolutionOp_mem_unitaryGroup (by norm_num) hHcont hHherm 1 t,
    fun t ht ↦ ?_, ?_, ?_⟩
  · rw [det_quantumEvolutionOp_levelCrossingHam 1 (by norm_num) hE₁ hE₂ 1 ht, hint t]
    simp
  · rw [re_det_quantumEvolutionOp_eq_cos (by norm_num) hHcont hHherm 1
      (by constructor <;> norm_num)]
    have htr_re : (fun τ : ℝ ↦ (H τ).trace.re) = fun τ ↦ E₁ τ + E₂ τ := by
      ext τ
      simp [H]
    rw [htr_re, hint 1]
    norm_num
  · have hfun : (fun s ↦ (levelCrossingReal E₁ E₂ 1 s).det) = fun s ↦ s - 1 := by
      ext s
      rw [det_levelCrossingReal]
      simp [E₁, E₂]
    have hderiv : deriv (fun s ↦ (levelCrossingReal E₁ E₂ 1 s).det) 1 = 1 := by
      rw [hfun]
      exact ((hasDerivAt_id (1 : ℝ)).sub_const 1).deriv
    rw [continuityFunctional_real_eq, det_levelCrossingReal, hderiv]
    simp [E₁, E₂]

/-- **Tikhonov regularization witness on singular and nonsingular matrices**: for the nonzero
rank-1 singular matrix `S = diag(1, 0)`, `Sᵀ * S + ε • 1` is symmetric positive definite and
invertible for every `ε > 0`, and `M ↦ regularizedFeedback M γ ε` is `C^∞` smooth across `S`,
while for nonsingular `M₀ = diag(2, 1)`, `regularizedFeedback M₀ γ ε` converges to
`singularFeedback M₀ γ` as `ε → 0⁺`. -/
theorem witness_regularizedFeedback_singular_and_limit :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0
    S ≠ 0 ∧
    S.det = 0 ∧
    ¬ IsUnit S ∧
    (∀ ε : ℝ, 0 < ε → (Sᵀ * S + ε • 1).PosDef ∧ IsUnit (Sᵀ * S + ε • 1)) ∧
    (∀ γ ε : ℝ, 0 < ε →
      ContDiff ℝ ⊤ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ regularizedFeedback M γ ε)) ∧
    IsUnit M₀.det ∧
    (∀ γ : ℝ, Tendsto (fun ε : ℝ ↦ regularizedFeedback M₀ γ ε)
      (𝓝[>] 0) (𝓝 (singularFeedback M₀ γ))) := by
  intro S M₀
  have hSne : S ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [S] at h00
  have hSdet : S.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [S]
  have hSnunit : ¬ IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, hSdet, isUnit_iff_ne_zero]
    exact not_not.mpr rfl
  have hM₀unit : IsUnit M₀.det := by
    have hdet : M₀.det = 2 := by
      rw [Matrix.det_fin_two]
      simp [M₀]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨hSne, hSdet, hSnunit, fun ε hε ↦
    ⟨posDef_transpose_mul_add_smul_one S hε, isUnit_transpose_mul_add_smul_one S hε⟩,
    fun γ ε hε ↦ contDiff_regularizedFeedback (m := ⊤) γ hε,
    hM₀unit, fun γ ↦ tendsto_regularizedFeedback_nhdsWithin_zero hM₀unit γ⟩

end IntendedDomainWitnesses

section DiscrepancyCounterexamples

open scoped Matrix.Norms.Operator

/-- **Counterexample to the scalar-identity feedback determinant ODE**:
on `Ioo (-1 / 2) (1 / 2)`, the smooth invertible trajectory
`M(t) = diag(2 / (2 - exp t), exp t / (2 - exp t)) ∈ GL(2, ℝ)` satisfies
`M'(t) = A(t) M(t) + M(t) B(t) + scalarDetFeedback (M t) γ` with `A = B = 0` and `γ = 1`, yet at
`t = 0` (`det M(0) = 2`), the actual derivative is `(d/dt) det M(t)|_{t=0} = 6` whereas
`det M(0) * (Tr[A(0) + B(0)] + γ n det M(0)) = 8 ≠ 6` (matching instead
`det_evolution_of_scalarDetFeedback`). -/
theorem counterexample_scalarDetFeedback_det_ode :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j ↦
        if i = j then (if i = 0 then 2 / (2 - Real.exp t) else Real.exp t / (2 - Real.exp t))
        else 0
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), IsUnit (M t)) ∧
    (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt M (A t * M t + M t * B t + scalarDetFeedback (M t) 1) t) ∧
    (M 0).det = 2 ∧
    deriv (fun s ↦ (M s).det) 0 = 6 ∧
    (M 0).det * ((A 0 + B 0).trace + (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * (M 0).det) = 8 ∧
    deriv (fun s ↦ (M s).det) 0 ≠
      (M 0).det * ((A 0 + B 0).trace + (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * (M 0).det) := by
  intro M A B
  have hdenom_pos : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < 2 - Real.exp t := by
    intro t ht
    have hexp_lt : Real.exp t < Real.exp (1 / 2) := Real.exp_lt_exp.mpr ht.2
    have hbound : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
      have h1 : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) := Real.add_one_lt_exp (by norm_num)
      rw [Real.exp_neg] at h1
      linarith
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hbound
      simpa using hinv
    linarith
  have hdet_eq : ∀ t : ℝ, (M t).det = 2 * Real.exp t / (2 - Real.exp t) ^ 2 := by
    intro t
    rw [Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, ite_true, one_ne_zero, ite_false, zero_ne_one, M]
    field_simp
    ring
  have hunit : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), IsUnit (M t) := by
    intro t ht
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet_eq]
    have hd : 0 < 2 - Real.exp t := hdenom_pos t ht
    positivity
  have hode : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt M (A t * M t + M t * B t + scalarDetFeedback (M t) 1) t := by
    intro t ht
    have hd_ne : 2 - Real.exp t ≠ 0 := (hdenom_pos t ht).ne'
    have hdenom_deriv : HasDerivAt (fun s : ℝ ↦ 2 - Real.exp s) (-Real.exp t) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub (Real.hasDerivAt_exp t)).congr_deriv (zero_sub _)
    refine hasDerivAt_fin2_of_entries fun i j ↦ ?_
    have hrhs : (A t * M t + M t * B t + scalarDetFeedback (M t) 1) i j =
        if i = j then 2 * Real.exp t / (2 - Real.exp t) ^ 2 else 0 := by
      simp only [A, B, Matrix.zero_mul, Matrix.mul_zero, zero_add, scalarDetFeedback_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_mul, hdet_eq]
      split_ifs <;> ring
    rw [hrhs]
    fin_cases i <;> fin_cases j
    · refine ((hasDerivAt_const t (2 : ℝ)).div hdenom_deriv hd_ne).congr_deriv ?_
      simp only [ite_true]
      ring
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · refine ((Real.hasDerivAt_exp t).div hdenom_deriv hd_ne).congr_deriv ?_
      simp only [ite_true]
      ring
  have hdet0 : (M 0).det = 2 := by
    rw [hdet_eq 0]
    norm_num
  have hderiv0 : deriv (fun s ↦ (M s).det) 0 = 6 := by
    have hu0 : IsUnit (M 0) := hunit 0 (by constructor <;> norm_num)
    have hode0 := hode 0 (by constructor <;> norm_num)
    have hj := (det_evolution_of_scalarDetFeedback hu0 hode0).deriv
    have hinv0 : (M 0)⁻¹ = Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (1 / 2 : ℝ) else 1) else 0 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.of_apply, M] <;> norm_num
    have hinv_tr : (M 0)⁻¹.trace = 3 / 2 := by
      rw [hinv0]
      simp [Matrix.trace]
      norm_num
    rw [hj, hdet0, hinv_tr]
    simp [A, B]
    norm_num
  have hwrong : (M 0).det * ((A 0 + B 0).trace +
      (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * (M 0).det) = 8 := by
    rw [hdet0]
    simp [A, B]
    norm_num
  refine ⟨hunit, hode, hdet0, hderiv0, hwrong, ?_⟩
  rw [hderiv0, hwrong]
  norm_num

private lemma hasDerivAt_invSqrt_four_add_exp_half (a : ℝ) {t : ℝ}
    (hu : 0 < 4 + a * Real.exp (t / 2)) :
    HasDerivAt (fun s : ℝ ↦ (4 + a * Real.exp (s / 2)) ^ (-1 / 2 : ℝ))
      (-1 / 4 * (4 + a * Real.exp (t / 2)) ^ (-1 / 2 : ℝ) +
        ((4 + a * Real.exp (t / 2)) ^ (-1 / 2 : ℝ)) ^ 3) t := by
  set u : ℝ := 4 + a * Real.exp (t / 2)
  have hinner : HasDerivAt (fun s : ℝ ↦ 4 + a * Real.exp (s / 2))
      ((a / 2) * Real.exp (t / 2)) t := by
    have hexp := ((hasDerivAt_id t).div_const (2 : ℝ)).exp
    refine ((hasDerivAt_const t (4 : ℝ)).add (hexp.const_mul a)).congr_deriv ?_
    dsimp
    ring
  have hrpow := hinner.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hu.ne')
  refine hrpow.congr_deriv ?_
  have hpow1 : u ^ (-1 / 2 : ℝ) = u ^ (-3 / 2 : ℝ) * u := by
    rw [← Real.rpow_add_one hu.ne']
    norm_num
  have hpow3 : (u ^ (-1 / 2 : ℝ)) ^ 3 = u ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  have hexp_sub : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
  change ((a / 2) * Real.exp (t / 2)) * (-1 / 2 : ℝ) * u ^ ((-1 / 2 : ℝ) - 1) =
    -1 / 4 * u ^ (-1 / 2 : ℝ) + (u ^ (-1 / 2 : ℝ)) ^ 3
  rw [hexp_sub, hpow3, hpow1]
  ring

private lemma hasDerivAt_invSqrt_four_sub_exp_half (a : ℝ) {t : ℝ}
    (hu : 0 < 4 - a * Real.exp (t / 2)) :
    HasDerivAt (fun s : ℝ ↦ (4 - a * Real.exp (s / 2)) ^ (-1 / 2 : ℝ))
      (-1 / 4 * (4 - a * Real.exp (t / 2)) ^ (-1 / 2 : ℝ) +
        ((4 - a * Real.exp (t / 2)) ^ (-1 / 2 : ℝ)) ^ 3) t := by
  have heq : (fun s : ℝ ↦ (4 - a * Real.exp (s / 2)) ^ (-1 / 2 : ℝ)) =
      fun s : ℝ ↦ (4 + (-a) * Real.exp (s / 2)) ^ (-1 / 2 : ℝ) := by
    ext s
    ring_nf
  rw [heq]
  have hu' : 0 < 4 + (-a) * Real.exp (t / 2) := by linarith
  simpa only [neg_mul, ← sub_eq_add_neg] using hasDerivAt_invSqrt_four_add_exp_half (-a) hu'

/-- **Counterexample to the logarithmic Lyapunov formula and negative-definiteness in the
sub-unit regime `0 < det M(t) < 1`**: `M(t) = (4 + 5 exp(t / 2))^(-1/2) • I₂ ∈ GL(2, ℝ)` is a
global smooth solution to `M'(t) = A(t) M(t) + M(t) B(t) + radialFeedback (M t) γ` with
`A(t) = (-1 / 4) • I₂` (`Tr[A+B] = -1 / 2 < 0`), `B(t) = 0`, and `γ = 1 > 0`. At `t = 0`,
`0 < det M(0) = 1 / 9 < 1` and `Tr[A(0)+B(0)] + γ n det M(0) = -5 / 18 < 0`, yet
`deriv (lyapunovDetCandidate M) 0 = +5 / 18 > 0`. -/
theorem counterexample_lyapunov_sub_unit_deriv :
    let m : ℝ → ℝ := fun t ↦ (4 + 5 * Real.exp (t / 2)) ^ (-1 / 2 : ℝ)
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ m t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    (∀ t : ℝ, IsUnit (M t)) ∧
    (∀ t : ℝ, HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) 1) t) ∧
    0 < (M 0).det ∧ (M 0).det < 1 ∧
    (A 0 + B 0).trace < 0 ∧
    (A 0 + B 0).trace + (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * (M 0).det = -5 / 18 ∧
    deriv (lyapunovDetCandidate M) 0 = 5 / 18 ∧
    0 < deriv (lyapunovDetCandidate M) 0 := by
  intro m M A B
  have hu_pos : ∀ t : ℝ, 0 < 4 + 5 * Real.exp (t / 2) := by
    intro t
    positivity
  have hm_pos : ∀ t : ℝ, 0 < m t := fun t ↦ Real.rpow_pos_of_pos (hu_pos t) _
  have hdet_eq : ∀ t : ℝ, (M t).det = m t ^ 2 := by
    intro t
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hunit : ∀ t : ℝ, IsUnit (M t) := by
    intro t
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet_eq]
    exact pow_ne_zero 2 (hm_pos t).ne'
  have hm_deriv : ∀ t : ℝ, HasDerivAt m (-1 / 4 * m t + m t ^ 3) t :=
    fun t ↦ hasDerivAt_invSqrt_four_add_exp_half 5 (hu_pos t)
  have hode : ∀ t : ℝ, HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) 1) t := by
    intro t
    have h1 := (hm_deriv t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    refine h1.congr_deriv ?_
    rw [radialFeedback_apply, hdet_eq]
    simp only [A, B, M, Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← add_smul]
    congr 1
    ring
  have hm0 : m 0 = 1 / 3 := by
    simp only [m, zero_div, Real.exp_zero, mul_one]
    have h9 : (4 + 5 : ℝ) = 3 ^ 2 := by norm_num
    rw [h9, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdet0 : (M 0).det = 1 / 9 := by
    rw [hdet_eq 0, hm0]
    norm_num
  have htr0 : (A 0 + B 0).trace = -1 / 2 := by
    simp only [A, B, add_zero, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hderivV : deriv (lyapunovDetCandidate M) 0 = 5 / 18 := by
    have hd := (hasDerivAt_lyapunovDetCandidate_of_det_lt_one (by rw [hdet0]; norm_num)
      (by rw [hdet0]; norm_num) (hode 0)).deriv
    rw [hd, htr0, hdet0]
    simp
    norm_num
  refine ⟨hunit, hode, by rw [hdet0]; norm_num, by rw [hdet0]; norm_num,
    by rw [htr0]; norm_num, ?_, hderivV, by rw [hderivV]; norm_num⟩
  rw [htr0, hdet0]
  simp
  norm_num

/-- **Counterexample to negative-definiteness of the logarithmic Lyapunov candidate in the
super-unit regime `det M(t) > 1`**: on `Ioo (-1) (1 / 10)`,
`M(t) = (4 - (15 / 4) exp(t / 2))^(-1/2) • I₂ ∈ GL(2, ℝ)` is a smooth solution to
`M'(t) = A(t) M(t) + M(t) B(t) + radialFeedback (M t) γ` with `A(t) = (-1 / 4) • I₂`
(`Tr[A+B] = -1 / 2 < 0`), `B(t) = 0`, and `γ = 1 > 0`. At `t = 0`, `det M(0) = 4 > 1` and
`deriv (lyapunovDetCandidate M) 0 = +15 / 2 > 0`. -/
theorem counterexample_lyapunov_super_unit_positive_deriv :
    let m : ℝ → ℝ := fun t ↦ (4 - (15 / 4) * Real.exp (t / 2)) ^ (-1 / 2 : ℝ)
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ m t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    (∀ t ∈ Ioo (-1 : ℝ) (1 / 10), IsUnit (M t)) ∧
    (∀ t ∈ Ioo (-1 : ℝ) (1 / 10),
      HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) 1) t) ∧
    1 < (M 0).det ∧
    (A 0 + B 0).trace < 0 ∧
    deriv (lyapunovDetCandidate M) 0 = 15 / 2 ∧
    0 < deriv (lyapunovDetCandidate M) 0 := by
  intro m M A B
  have hu_pos : ∀ t ∈ Ioo (-1 : ℝ) (1 / 10), 0 < 4 - (15 / 4) * Real.exp (t / 2) := by
    intro t ht
    have hexp_lt : Real.exp (t / 2) < Real.exp (1 / 20) := Real.exp_lt_exp.mpr (by linarith [ht.2])
    have hbound : (19 / 20 : ℝ) < (Real.exp (1 / 20))⁻¹ := by
      have h1 : -(1 / 20 : ℝ) + 1 < Real.exp (-(1 / 20 : ℝ)) := Real.add_one_lt_exp (by norm_num)
      rw [Real.exp_neg] at h1
      linarith
    have hexp_20 : Real.exp (1 / 20) < 20 / 19 := by
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 19 / 20) hbound
      simpa using hinv
    linarith
  have hm_pos : ∀ t ∈ Ioo (-1 : ℝ) (1 / 10), 0 < m t :=
    fun t ht ↦ Real.rpow_pos_of_pos (hu_pos t ht) _
  have hdet_eq : ∀ t : ℝ, (M t).det = m t ^ 2 := by
    intro t
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hunit : ∀ t ∈ Ioo (-1 : ℝ) (1 / 10), IsUnit (M t) := by
    intro t ht
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet_eq]
    exact pow_ne_zero 2 (hm_pos t ht).ne'
  have hm_deriv : ∀ t ∈ Ioo (-1 : ℝ) (1 / 10), HasDerivAt m (-1 / 4 * m t + m t ^ 3) t :=
    fun t ht ↦ hasDerivAt_invSqrt_four_sub_exp_half (15 / 4) (hu_pos t ht)
  have hode : ∀ t ∈ Ioo (-1 : ℝ) (1 / 10),
      HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) 1) t := by
    intro t ht
    have h1 := (hm_deriv t ht).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    refine h1.congr_deriv ?_
    rw [radialFeedback_apply, hdet_eq]
    simp only [A, B, M, Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← add_smul]
    congr 1
    ring
  have hm0 : m 0 = 2 := by
    simp only [m, zero_div, Real.exp_zero, mul_one]
    have h4 : (4 - 15 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdet0 : (M 0).det = 4 := by
    rw [hdet_eq 0, hm0]
    norm_num
  have htr0 : (A 0 + B 0).trace = -1 / 2 := by
    simp only [A, B, add_zero, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hderivV : deriv (lyapunovDetCandidate M) 0 = 15 / 2 := by
    have hd := (hasDerivAt_lyapunovDetCandidate_of_det_gt_one (by rw [hdet0]; norm_num)
      (hode 0 (by constructor <;> norm_num))).deriv
    rw [hd, htr0, hdet0]
    simp
    norm_num
  exact ⟨hunit, hode, by rw [hdet0]; norm_num, by rw [htr0]; norm_num, hderivV,
    by rw [hderivV]; norm_num⟩

/-- **Counterexample to differentiability of the logarithmic Lyapunov candidate on the
unit-determinant locus `det M(t) = 1`**: on `Ioo (-1) (1 / 4)`,
`M(t) = (4 - 3 * Real.exp (t / 2)) ^ (-1 / 2) • I₂ ∈ GL(2, ℝ)` is a smooth solution to
`M'(t) = A(t) M(t) + M(t) B(t) + radialFeedback (M t) 1` with `A = (-1 / 4) • I₂`
(`Tr[A+B] = -1 / 2 < 0`), `B = 0`, and `γ = 1 > 0`, crosses `(M 0).det = 1` transversely, and
`lyapunovDetCandidate M` fails to be differentiable at `t = 0`. -/
theorem counterexample_lyapunov_not_differentiable_at_one :
    let m : ℝ → ℝ := fun t ↦ (4 - 3 * Real.exp (t / 2)) ^ (-1 / 2 : ℝ)
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ m t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    (∀ t ∈ Ioo (-1 : ℝ) (1 / 4), IsUnit (M t)) ∧
    (∀ t ∈ Ioo (-1 : ℝ) (1 / 4),
      HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) 1) t) ∧
    (A 0 + B 0).trace < 0 ∧
    (M 0).det = 1 ∧
    ¬ DifferentiableAt ℝ (lyapunovDetCandidate M) 0 := by
  intro m M A B
  have hu_pos : ∀ t ∈ Ioo (-1 : ℝ) (1 / 4), 0 < 4 - 3 * Real.exp (t / 2) := by
    intro t ht
    have hexp_lt : Real.exp (t / 2) < Real.exp (1 / 8) := Real.exp_lt_exp.mpr (by linarith [ht.2])
    have hbound : (7 / 8 : ℝ) < (Real.exp (1 / 8))⁻¹ := by
      have h1 : -(1 / 8 : ℝ) + 1 < Real.exp (-(1 / 8 : ℝ)) := Real.add_one_lt_exp (by norm_num)
      rw [Real.exp_neg] at h1
      linarith
    have hexp_8 : Real.exp (1 / 8) < 8 / 7 := by
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 7 / 8) hbound
      simpa using hinv
    linarith
  have hm_pos : ∀ t ∈ Ioo (-1 : ℝ) (1 / 4), 0 < m t :=
    fun t ht ↦ Real.rpow_pos_of_pos (hu_pos t ht) _
  have hdet_eq : ∀ t : ℝ, (M t).det = m t ^ 2 := by
    intro t
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hunit : ∀ t ∈ Ioo (-1 : ℝ) (1 / 4), IsUnit (M t) := by
    intro t ht
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet_eq]
    exact pow_ne_zero 2 (hm_pos t ht).ne'
  have hm_deriv : ∀ t ∈ Ioo (-1 : ℝ) (1 / 4), HasDerivAt m (-1 / 4 * m t + m t ^ 3) t :=
    fun t ht ↦ hasDerivAt_invSqrt_four_sub_exp_half 3 (hu_pos t ht)
  have hode : ∀ t ∈ Ioo (-1 : ℝ) (1 / 4),
      HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) 1) t := by
    intro t ht
    have h1 := (hm_deriv t ht).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    refine h1.congr_deriv ?_
    rw [radialFeedback_apply, hdet_eq]
    simp only [A, B, M, Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← add_smul]
    congr 1
    ring
  have hm0 : m 0 = 1 := by
    simp [m]
    norm_num
  have hdet0 : (M 0).det = 1 := by
    rw [hdet_eq 0, hm0]
    norm_num
  have htr0 : (A 0 + B 0).trace = -1 / 2 := by
    simp only [A, B, add_zero, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hderiv0 : deriv (fun s ↦ (M s).det) 0 ≠ 0 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) (1 / 4) := by constructor <;> norm_num
    have hd := (det_evolution_of_radialFeedback (hode 0 h0mem)).deriv
    rw [hd, hdet0, htr0, Fintype.card_fin]
    norm_num
  exact ⟨hunit, hode, by rw [htr0]; norm_num, hdet0,
    not_differentiableAt_lyapunovDetCandidate_of_det_eq_one
      (hode 0 (by constructor <;> norm_num)).differentiableAt hdet0 hderiv0⟩

/-- **Concrete `2 × 2` finite-time blowup witness**: for `A = B = 0`, `γ = 1 > 0`, and
`M₀ = 1` (`M₀.det = 1 > 0`), no differentiable matrix trajectory `M : ℝ → Matrix (Fin 2) (Fin 2) ℝ`
with `M 0 = 1` can satisfy `M'(t) = radialFeedback (M t) 1` on `[0, 1 / 2]`. -/
theorem witness_nonlinear_blowup_fin2 :
    ¬ ∃ M : ℝ → Matrix (Fin 2) (Fin 2) ℝ, M 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt M (radialFeedback (M t) 1) (Icc 0 (1 / 2)) t := by
  have h := nonlinear_feedback_finite_time_blowup (n := Fin 2) zero_lt_one
    (by rw [Matrix.det_one]; exact zero_lt_one) (0 : ℝ)
  have htf : (0 : ℝ) + 1 / ((1 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det) = 1 / 2 := by
    simp
  rwa [htf] at h

end DiscrepancyCounterexamples

end Papers.arxiv_2507_20742

end
